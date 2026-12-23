import Layered.Check.Utf8Reading
import Layered.Check.LiteralProjection

/-! The character and list terms shared by the string verifier and the
literal reading at the consumer. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory Metalean.Checker.Value
open Leap.EndStatement Layered.Nbe Model.Native

namespace Layered.Check

structure CharTerms {ζ : Sigs} (E : Env ζ) (P : Peano E) where
  str : Expr ζ 0 0
  ofList : Expr ζ 0 0
  char : Expr ζ 0 0
  ofNat : Expr ζ 0 0
  list : Expr ζ 0 0
  nil : Expr ζ 0 0
  cons : Expr ζ 0 0
  charTy : E[.nil] ⊢ char : .sort Level.zero.succ
  ofNatTy : E[.nil] ⊢ ofNat : arrow P.nat char
  listTy : E[.nil] ⊢ .app list char : .sort Level.zero.succ
  nilTy : E[.nil] ⊢ .app nil char : .app list char
  consTy : E[.nil] ⊢ .app cons char : arrow char (arrow (.app list char) (.app list char))
  ofListTy : E[.nil] ⊢ ofList : arrow (.app list char) str

structure CharHeads {ζ : Sigs} {E : Env ζ} {P : Peano E} {pre : punitEnv.as ⟶ E.as}
    (T : BindingTable E pre) (D : CharTerms E P) : Prop where
  str : litC E T `String List.nil = some D.str
  ofList : litC E T `String.ofList List.nil = some D.ofList
  char : litC E T `Char List.nil = some D.char
  ofNat : litC E T `Char.ofNat List.nil = some D.ofNat
  list : litC E T `List ([.zero]) = some D.list
  nil : litC E T `List.nil ([.zero]) = some D.nil
  cons : litC E T `List.cons ([.zero]) = some D.cons

/-- The selected string and its first field in the binding table. The
constructor permutation determines the corresponding ordinary field. -/
theorem charTerms_of_schema {W : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {e n : U32} {occ : Occurrence}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {so : Fin ι.nsorts} {c : Fin (ι.nctors so)}
    {hi : IsEmpty (Fin (ι.nindices so))} {dec : IndBlockDecor L.E η}
    (agree : WorldAgreesC W g K L) (nat : litC L.E L.B `Nat List.nil = some P.nat)
    (str : W.known.string = some n) (schema : W.StringTypeSchema e)
    (res : L.B.resolve n = some occ) (coord : L.B.coord occ = some (.ind η so))
    (unique : ∀ c', c' = c) (ls : Fin ι.nlevels → Level 0)
    (lt : 0 < ι.allCtorArity (.inl so) c) :
    ∃ (D : CharTerms L.E P) (u : Level 0), CharHeads L.B D ∧
      denoteCoord L.E L.B (.ind η so) List.nil = some D.str ∧
      GenericProjOK L.E η (Head.here.map L.pre.sigs) so c hi ls u
        (splitFields ((dec.ctorPerm (.inl so) c).toMeta ⟨0, lt⟩)) := by
  obtain ⟨_, st, na, ch, ofn, li, ni, co, ol, o, rc, _, ro, cr, den, natRead, _,
    char, ofNat, list, nil, cons, ofList, cty, oty, lty, nty, coty, olty⟩ :=
    Layered.Nbe.Sound.stringTypeRows (agree.withPs [] List.nodup_nil false false) str schema
  change L.B.resolve n = some o at ro
  obtain rfl := Option.some.inj (ro.symm.trans res)
  change L.B.coord o = some rc at cr
  obtain rfl := Option.some.inj (cr.symm.trans coord)
  change litC L.E L.B `Nat List.nil = some na at natRead
  obtain rfl := Option.some.inj (natRead.symm.trans nat)
  obtain ⟨_, _, m, _, _, _, _, _, _, _, d, _, _, _, _, slot, row, safe, shape, _⟩ := schema
  obtain rfl := Option.some.inj (slot.symm.trans str)
  obtain ⟨o', res', support⟩ := Layered.Nbe.Sound.resolve_known_safe agree (sp := `String)
    (by decide) agree.knownMatch.string slot row safe
  obtain rfl := Option.some.inj (res'.symm.trans ro)
  have stRead : litC (ℓ := 0) L.E L.B `String List.nil = some st := by
    simp [litC, support, cr]
    exact den
  obtain ⟨u, proj⟩ := literalProjectionLevel (dec := dec) (hi := hi) agree row shape ro cr unique ls lt
  refine ⟨⟨st, ol, ch, ofn, li, ni, co, cty, oty, lty, nty, ?_, olty⟩, u,
    ⟨stRead, ofList, char, ofNat, list, nil, cons⟩, den, proj⟩
  change Expr L.ζ 0 0 at ch li co
  change L.E[.nil] ⊢ .app co ch :
    .forallE ch ((Expr.forallE (.app li ch) (Expr.app li ch).wk).wkFrom 0)
  rw [Expr.wkFrom_forallE (Nat.le_refl 0), Expr.wk_wkFrom (Nat.le_refl 0)]
  exact coty

end Layered.Check
