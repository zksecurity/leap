import Layered.Stateful.Native.StringLe
import Layered.Stateful.Native.StringStart

/-! The decision schema and the later branch checks use the same logic
handles. The two remaining head readings come from the branch verifier. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Model.Native

namespace Layered.Stateful.Native

theorem stringDecisionP {start out : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {B : Bools L.E}
    {l : native.Logic} {c : native.Closure} {n d op : U32} {o : Option InputId}
    (st : VState G Δ start) (world : VWorld start drop g K L P (some B))
    (closure : ClosureInFootprint start drop g K c)
    (logic : native.Verifier.logic start c = .ok (some l))
    (le : c.get (toStr "Nat.le") = .ok (some n))
    (dec : c.get (toStr "Nat.decLe") = .ok (some d))
    (ble : c.get (toStr "Nat.ble") = .ok (some op))
    (arith : StringArithmetic L P B c)
    (bound : start.next.val + 6 < 2 ^ 32)
    (call : SchemaSuccess o (Twin.Body.Kernel.native.Verifier.decides start l (.Le n) d op) out) :
    ∃ G' leH dH bleH, VState G' Δ out ∧ VExt start out ∧ out.next.val = start.next.val + 6 ∧
      DenotesHead L n 0 leH ∧ DenotesHead L d 0 dH ∧
      BoolEq P B bleH (fun a b => decide (a ≤ b)) ∧
      ∀ diteH falseH, DenotesHead L l.dite 1 diteH → DenotesHead L l.false_ 0 falseH →
      ∃ lh, LogicMatch start drop g K L l lh ∧
        DecSchC P lh (fun a b => ap₂ (w leH) a b) dH bleH := by
  obtain ⟨_, _, legal, run⟩ := call
  obtain ⟨fl, kl⟩ := closure _ _ le
  obtain ⟨fd, kd⟩ := closure _ _ dec
  obtain ⟨fb, kb⟩ := closure _ _ ble
  obtain ⟨⟨ft, kt⟩, ⟨fc, kc⟩, ⟨fi, ki⟩, ⟨ff, kf⟩, ⟨fr, kr⟩, ⟨fa, ka⟩⟩ :=
    v_logic_closure closure logic
  obtain ⟨leH, hle⟩ := stringLeHeadP st world fl kl bound legal run
  obtain ⟨_, dH, bleH, decH, introH, rdH, reflH, final, ext, count, hd, hb, hc, hi, ha, hr⟩ :=
    decides_headsP st world fd kd fb kb fc kc fi ki fa ka fr kr bound legal run
  obtain ⟨_, _, selected, head, equation⟩ := arith.ble
  obtain rfl := Option.some.inj (Result.ok_injective (ble.symm.trans selected))
  obtain rfl := hb.unique head
  refine ⟨_, leH, dH, bleH, final, ext, count, hle, hd, equation, ?_⟩
  intro diteH falseH ht hf
  let lh : LogicHeads L.E := ⟨diteH, decH, introH, falseH, reflH, rdH⟩
  have lm : LogicMatch start drop g K L l lh :=
    ⟨ft, kt, fc, kc, fi, ki, ff, kf, fr, kr, fa, ka, ht, hc, hi, hf, hr, ha⟩
  obtain ⟨_, _, _, _, check⟩ := verifier_decides_soundP st world lm (rel := .Le n)
    (relE := fun a b => ap₂ (w leH) a b)
    (fun ext' st' x y q r => by
      rw [Twin.Body.Kernel.native.Verifier.relation.eq_body] at r
      exact v_app2P st' (cfootprint_of_vext fl ext') kl hle x y q r)
    fd kd fb kb hd hb bound legal run
  exact ⟨lh, lm, check⟩

end Layered.Stateful.Native
