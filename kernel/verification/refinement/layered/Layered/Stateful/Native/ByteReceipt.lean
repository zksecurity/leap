import Layered.Stateful.Native.ByteRun
import Layered.Stateful.Native.Spelling

/-! Interpretation of recorded byte operations in the consumer's binding table. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check
open Model.Native

namespace Layered.Stateful.Native

variable {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}

/-- A successful reading in a restriction used the original table's support. -/
theorem litC_of_restriction {safeAt : U32 → Prop} {kept : Lean.Name → Prop}
    {sp : Lean.Name} {us : List (Level 0)} {f : Expr L.ζ 0 0}
    (read : litC L.E (restrictTable L.B safeAt kept) sp us = some f) :
    litC L.E L.B sp us = some f := by
  by_cases hk : kept sp
  · simpa [litC, restrictTable, hk, denoteCoord] using read
  · simp [litC, restrictTable, hk] at read

private theorem litN_of_restriction {safeAt : U32 → Prop} {kept : Lean.Name → Prop}
    {i : Nat} {f : Expr L.ζ 0 0}
    (read : litN L.E (restrictTable L.B safeAt kept) i = some f) :
    litN L.E L.B i = some f := by
  induction i generalizing f with
  | zero => exact litC_of_restriction (L := L) read
  | succ i ih =>
    rw [litN] at read ⊢
    cases hs : litC (ℓ := 0) L.E (restrictTable L.B safeAt kept) `Nat.succ List.nil with
    | none => simp [hs] at read
    | some s =>
      cases hi : litN (ℓ := 0) L.E (restrictTable L.B safeAt kept) i with
      | none => simp [hs, hi] at read
      | some x =>
        simpa [hs, hi, litC_of_restriction (L := L) hs, ih hi] using read

theorem byteHeads_of_restriction {safeAt : U32 → Prop} {kept : Lean.Name → Prop}
    {B : ByteTerms L.E} (heads : ByteHeads (restrictTable L.B safeAt kept) B) :
    ByteHeads L.B B := by
  obtain ⟨nat, ui, ofn, ⟨ni, nilRead, nilEq⟩, ⟨co, consRead, consEq⟩, mk, ar, arRead, arEq⟩ := heads
  exact ⟨fun i => litN_of_restriction (L := L) (nat i), litC_of_restriction (L := L) ui,
    litC_of_restriction (L := L) ofn, ⟨ni, litC_of_restriction (L := L) nilRead, nilEq⟩,
    ⟨co, litC_of_restriction (L := L) consRead, consEq⟩, litC_of_restriction (L := L) mk,
    ar, litC_of_restriction (L := L) arRead, arEq⟩

variable {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {k : nbe.Known}
  {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}

theorem LiteralWorld.byteReceipt {n : U32} {size : Bool} {f : Expr L.ζ 0 0}
    (w : LiteralWorld t ev ctx k k S g K L P Bl)
    (inj : ∀ sp ∈ strLitNames, ∀ m₁ m₂,
      NameKeyDenotes (arenaCell ev.name_keys) m₁ sp → g.resolve sp = some m₂ → m₁ = m₂)
    (bytes : ByteArrayKnownClean (maskWorld (natFreeWorld t ev k) S) S)
    (receipt : NativeMatch t ev ctx n) (spelling : native.spelling ev n = .ok (byteSelector size))
    (foot : CFootprint (maskWorld (natFreeWorld t ev k) S) g K n)
    (visible : S n = false) (head : DenotesHead L n 0 f) : ByteVerified L P size f := by
  apply nativeMatch_literal_origin receipt w inj visible spelling foot head
  intro t₀ ev₀ ctx₀ k₀ g₀ K₀ safeAt kept vs out after owner used L₀
    origin arith closed prior run spell foot₀ head₀
  have clean : ByteArrayKnownClean (maskWorld (natFreeWorld t₀ ev₀ k) S) S :=
    LiteralKnownClean.of_known_eq (kind := .byteArray) (W := maskWorld (natFreeWorld t ev k) S)
      (W' := maskWorld (natFreeWorld t₀ ev₀ k) S) (S := S) (Eq.refl k) bytes
  have proof := origin.byteRun (size := size) clean arith closed prior run spell foot₀ visible head₀
  exact Exists.imp (fun _ facts =>
    ⟨facts.1, byteHeads_of_restriction (L := L) facts.2.1, facts.2.2⟩) proof

/-- The selected handle's row provides the head and the recorded receipt
provides the equations for that very head. -/
theorem LiteralWorld.byteSound {W : Layered.Nbe.World}
    (w : LiteralWorld t ev ctx k k S g K L P Bl)
    (inj : ∀ sp ∈ strLitNames, ∀ m₁ m₂,
      NameKeyDenotes (arenaCell ev.name_keys) m₁ sp → g.resolve sp = some m₂ → m₁ = m₂)
    (select : ∀ n (size : Bool) occ, W.ClassIs n .Definition →
      W.byteOp n = some (if size then .size else .getAsNat) → W.authorized n →
      L.B.resolve n = some occ →
      NativeMatch t ev ctx n ∧ native.spelling ev n = .ok (byteSelector size) ∧ S n = false ∧
      CFootprint (maskWorld (natFreeWorld t ev k) S) g K n ∧
      ByteArrayKnownClean (maskWorld (natFreeWorld t ev k) S) S) :
    ByteOpSound W L := by
  have verify : ∀ n (size : Bool) occ rc, W.ClassIs n .Definition →
      W.byteOp n = some (if size then .size else .getAsNat) → W.authorized n →
      L.B.resolve n = some occ → L.B.coord occ = some rc →
      ∃ f : Expr L.ζ 0 0, denoteCoord L.E L.B rc List.nil = some f ∧ ByteVerified L P size f := by
    intro n size occ rc cls op auth res co
    obtain ⟨receipt, spelling, visible, foot, bytes⟩ := select n size occ cls op auth res
    obtain ⟨d, row, arity, _⟩ := receipt.queryRow
    obtain ⟨_, envOK⟩ := w.phys.envOK
    have read := (w.sub.decl_clean n visible).trans (natFreeWorld_decl_of_lookup envOK row)
    obtain ⟨coord, _, _, _, atCoord, _, _, _, head, _⟩ := w.agree.declSound n _ occ read res
    obtain rfl := Option.some.inj (atCoord.symm.trans co)
    obtain ⟨f, den, _⟩ := head (ℓ := 0) List.nil (by simp [declInfoOf, arity])
    exact ⟨f, den, w.byteReceipt inj bytes receipt spelling foot visible ⟨occ, coord, res, co, den⟩⟩
  constructor
  · intro n bs occ rc cls op auth res co
    obtain ⟨f, read, B, _, heads, checks⟩ := verify n true occ rc cls op auth res co
    exact heads.size L.hE read checks bs
  · intro n bs i occ rc cls op auth res co
    obtain ⟨f, read, B, _, heads, checks⟩ := verify n false occ rc cls op auth res co
    obtain ⟨m, check, modEq⟩ := checks
    exact heads.get L.hE read check modEq bs i

end Layered.Stateful.Native
