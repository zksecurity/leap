import Layered.Stateful.Native.StringRun
import Layered.Nbe.WorldMono

/-! Interpretation of recorded string projections at a consumer literal. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check Model.Native

namespace Layered.Stateful.Native

variable {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {k : nbe.Known}
  {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}

private theorem natReading (w : LiteralWorld t ev ctx k k S g K L P Bl)
    (schema : (maskWorld (natFreeWorld t ev k) S).ByteArrayTypeSchema) :
    litC L.E L.B `Nat List.nil = some P.nat := by
  obtain ⟨na, ze, su, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hn, dn, sn, hz, _, _, hs, _⟩ := schema
  obtain ⟨_, _, _, ⟨o, rc, resolved, coord, read⟩, _⟩ := w.peano na ze su hn hz hs
  obtain ⟨o', res, support⟩ := Layered.Nbe.Sound.resolve_known_safe w.agree (sp := `Nat)
    (by decide) w.agree.knownMatch.nat hn dn sn
  change L.B.resolve na = some o' at res
  change L.B.support `Nat = some o' at support
  obtain rfl := Option.some.inj (resolved.symm.trans res)
  simp [litC, support, coord]
  exact read

private theorem ofListHead {e ol : U32} {D : CharTerms L.E P}
    (w : LiteralWorld t ev ctx k k S g K L P Bl)
    (schema : (maskWorld (natFreeWorld t ev k) S).StringTypeSchema e)
    (slot : k.string_of_list = some ol) (heads : CharHeads L.B D) :
    DenotesHead L ol 0 D.ofList := by
  obtain ⟨_, _, _, _, i, _, _, _, _, _, _, _, _, _, _, _, _, _, _, found, row, safe, _⟩ := schema
  obtain rfl := Option.some.inj (found.symm.trans slot)
  obtain ⟨o, res, support⟩ := Layered.Nbe.Sound.resolve_known_safe w.agree (sp := `String.ofList)
    (by decide) w.agree.knownMatch.string_of_list found row safe
  change L.B.support `String.ofList = some o at support
  have read := heads.ofList
  cases coord : L.B.coord o with
  | none => simp [litC, support, coord] at read
  | some rc =>
    simp [litC, support, coord] at read
    exact ⟨o, rc, res, coord, read⟩

/-- At each authorized projection, the consumer supplies the literal's
schema and the selected entry supplies the verifier run. Both use the same
installed constructor, field permutation and projection level. -/
theorem LiteralWorld.stringSound {W : Layered.Nbe.World}
    (w : LiteralWorld t ev ctx k k S g K L P Bl)
    (inj : ∀ sp ∈ Layered.Check.strLitNames, ∀ m₁ m₂,
      NameKeyDenotes (arenaCell ev.name_keys) m₁ sp → g.resolve sp = some m₂ → m₁ = m₂)
    (extendsW : WorldExtends W { natFreeWorld t ev k with authorized := W.authorized })
    (select : ∀ ol, k.string_of_list = some ol → W.authorized ol →
      NativeMatch t ev ctx ol ∧ native.spelling ev ol = .ok "String.ofList" ∧
      CFootprint (maskWorld (natFreeWorld t ev k) S) g K ol ∧
      StringKnownClean (maskWorld (natFreeWorld t ev k) S) S) :
    StrProjSound W L := by
  intro e s nStr ol occ ι η so ctor hi dec level0 params lt _ str schema ofList auth res coord decor unique
  have known : k = W.known := extendsW.known
  rw [← known] at str ofList
  obtain ⟨receipt, spelling, foot, clean⟩ := select ol ofList auth
  have visible := clean.2.1 ol ofList
  have full : (natFreeWorld t ev k).StringTypeSchema e := schema.mono_world extendsW
  have reduced := w.sub.stringTypeSchema_of ⟨w.clean.1, w.clean.2.1, w.clean.2.2.1⟩ clean full
  obtain ⟨D, u, heads, read, proj⟩ := charTerms_of_schema (L := withTerms L t) (P := P)
    (hi := hi) (dec := dec) w.agree (natReading (L := L) w reduced.2.1) str reduced res coord unique
    (fun i => Fin.elim0 (i.cast level0)) lt
  have head := ofListHead (L := L) w reduced ofList heads
  apply nativeMatch_literal_origin receipt w inj visible spelling foot head
  intro t₀ ev₀ ctx₀ k₀ g₀ K₀ safeAt kept vs out after owner used L₀
    origin arith closed prior run spell _ _
  have clean₀ : StringKnownClean (maskWorld (natFreeWorld t₀ ev₀ k) S) S :=
    StringKnownClean.of_known_eq (W := maskWorld (natFreeWorld t ev k) S) (Eq.refl k) clean
  have check := LiteralWorld.stringRun (L := L) (D := D) (hi := hi) (dec := dec)
    (safeAt := safeAt) (kept := kept) origin clean₀ arith closed prior run spell heads
    level0 params str res coord decor unique lt read proj
  obtain ⟨s0, b0, T, sr, br, eq⟩ := StringVerified.project (L := L) (D := D)
    (η := η) (so := so) (c := ctor) (hi := hi) (u := u)
    (ls := fun i => Fin.elim0 (i.cast level0))
    (field := splitFields ((dec.ctorPerm (.inl so) ctor).toMeta ⟨0, lt⟩))
    params heads check s
  exact ⟨s0, b0, T, u, sr, br, proj, eq⟩

end Layered.Stateful.Native
