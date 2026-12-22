import Layered.Stateful.Native.StringElseBody
import Layered.Check.NameScoping
import Layered.Check.SubstMeta
import Layered.Check.VerifierOpFrameP

/-! Opening the character fallback at the fresh natural-number placeholder. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Layered.Check Layered.Terms
open Model.Native

namespace Layered.Stateful.Native

variable {v w : native.Verifier} {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {p i other : U32} {r : RawTerm}

private theorem readOpenedOperand {a : Expr L.ζ 0 1}
    (ext : VExt v w) (fresh : p.val < w.next.val)
    (clean : StringKnownClean (maskedNatFree v S) S)
    (foot : ∀ c, CTermNames (fun j => termCell v.en.t.scope j.val) other c →
      CFootprint (maskedNatFree v S) g K c ∧ S c = false)
    (den : ExprDenotes L.E .all L.B (termCell v.en.t.scope) L.srcLevels List.nil List.nodup_nil
      (localTeleOfCtx (tele1 P.nat)) (liftFree (fun _ => none)) other a)
    (tele : ExprProjTeleOK L.E L.B (termCell v.en.t.scope) other a)
    (raw : RawTermDenotes (termCell v.en.t.scope) other r)
    (opened : RawTermDenotes (termCell w.en.t.scope) i (r.substOne (.free p) 0)) :
    VReading .close L w S g K ([p]) (tele1 P.nat) i a := by
  have bound := exprDenotes_maxBound_le den raw
  have closed := rawTerm_substOne_zero_maxBound (v := .free p) rfl bound
  obtain ⟨reading, guard⟩ := exprDenotes_substOne_free (φ := fun _ => none) (xi := p) rfl
    (ExprDenotes.mono_nodes ext.cells den) (ExprProjTeleOK.mono_nodes ext.cells tele)
    (raw.mono ext.cells) bound opened
  have mapEq : extendFree (fun _ => none) p = placeholderMap [p] := by
    funext j
    by_cases h : j = p <;> simp [extendFree, liftFree, placeholderMap, h]
  rw [mapEq] at reading
  refine ⟨by simp, by simpa using fresh,
    fun j => avoids_of_maxBound (fun _ => rfl) opened closed.le (Nat.zero_le j),
    ?_, fun {kind} _ => LiteralKnownClean.of_known_eq (W := maskedNatFree v S)
      ext.knownEq (clean.literal kind), reading, guard, trivial⟩
  intro c occurs
  have inside := constIn_of_cTermNames (nodes := termCell w.en.t.scope) (fun _ => rfl) occurs opened
  rcases constIn_substBlock (args := [.free p]) (t := r) (d := 0) inside with h | ⟨x, hx, bad⟩
  · obtain ⟨dep, kept⟩ := foot c (cTermNames_of_constIn (fun _ => rfl) raw h)
    exact ⟨cfootprint_of_vext dep ext, kept⟩
  · simp only [List.mem_singleton] at hx
    subst x
    exact False.elim bad

/-- Opening the selected branch substitutes the verifier hole for the only
possible loose variable. The operand can be closed in this telescope. -/
theorem v_open_elseP {G : Ghost} {Δ : Layered.Nbe.Ctx} {D : CharTerms L.E P}
    {Bl : Option (Bools L.E)} {n value dite arg : U32} {d : env.Decl}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (st : VState G Δ v) (world : VWorld v S g K L P Bl)
    (clean : StringKnownClean (maskedNatFree v S) S)
    (slot : LiteralSlot v S g K L (some n) List.nil D.ofNat)
    (lookup : lookupDeclInMap v.en.env.decls n = .ok (some d))
    (kind : ∃ hints, d.kind = .Definition value hints)
    (cell : termCell v.en.t.scope arg.val = some (.Free p)) (fresh : p.val < v.next.val)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : let body := Twin.Body.Kernel.native.literals.Verifier.open_else v value dite arg
            body.eval body.entry q = .ok ((some i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      ∃ a : Expr L.ζ 0 1, VReading .close L w S g K ([p]) (tele1 P.nat) i a := by
  have openedCase := VFP.open_else_read st.storeOK legal call
  clear call
  rcases openedCase with ⟨bad, _⟩ |
    ⟨_, _, _, operand, i', t, _, _, lam, app, live, good, sub, eq, rfl⟩
  · cases bad
  have result := Option.some.inj eq
  subst i'
  have selected := slot
  obtain ⟨n₀, same, root, kept, occ, _, resolve, _, _⟩ := selected
  have idn := Option.some.inj same
  subst n₀
  obtain ⟨rows, state⟩ := st.vs
  have hit := Result.ok_injective ((state.envOK.table.map n).symm.trans lookup)
  have physical : (natFreeWorld v.en.t v.en.env v.en.known).decl n = some (declInfo d) := by
    rw [natFreeWorld_eq_natFree_engineWorld state.envOK.table]
    change (engineWorld v.en).decl n = _
    rw [engineWorld_decl_rows state.envOK.table, hit]
    rfl
  have row : (maskedNatFree v S).decl n = some (declInfo d) := by
    simpa [maskedNatFree, maskWorld, kept] using physical
  obtain ⟨a, den, tele⟩ := charElseOperand (D := D) world slot row kind lam app
  obtain ⟨raw, decoded⟩ := st.storeOK.terms.decodes operand live
  have hole : RawTermDenotes (termCell v.en.t.scope) arg (.free p) := .free cell
  have src := (Leap.Host.Transfer.term.Terms.subst_src st.storeOK.terms.store good sub).1
  have growth := terms_subst_priv_ext st.privBase decoded hole src
  have opened := (terms_subst_ok st.storeOK decoded hole src).2.2.2
  have ext : VExt v { v with en := { v.en with t } } :=
    ⟨growth.1.nodesExt.cells, growth.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  refine ⟨st.of_privExt (Eq.refl _) growth.1 growth.2.1, ext, rfl, a,
    readOpenedOperand (P := P) ext fresh clean ?_ den tele decoded opened⟩
  obtain ⟨_, extend, closed, _, agree⟩ := world.world
  obtain ⟨actual, found, safe⟩ := agree.resolveSafe _ occ resolve
  have idd := Option.some.inj (row.symm.trans found)
  subst actual
  obtain ⟨hints, defn⟩ := kind
  intro c occurs
  have edge : CRowEdge (maskedNatFree v S) n c :=
    .defVal row safe defn (.lamBody lam (.appR app occurs))
  exact ⟨.step root edge, (worldSubClosed_of_knownExtends extend closed).row_closed n (declInfo d) c row edge⟩

end Layered.Stateful.Native
