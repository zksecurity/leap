import Layered.Stateful.Native.Bytes

/-! The list verifier uses constants with explicit universe arguments.
The arity comes from a checked occurrence, the instantiation from its row. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Model.Native

namespace Layered.Stateful.Native

variable {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
  {o : Option InputId} {q rest : Cursor pureSignature}

/-- A successful arity check fixes the length of the row's parameter list.
The same coordinate can then be read at the levels used by the list builder. -/
theorem DenotesHead.atLevels {n : U32} {k : Nat} {h : Expr L.ζ 0 0}
    (head : DenotesHead L n k h) (world : VWorld v S g K L P Bl)
    (foot : CFootprint (maskedNatFree v S) g K n) (kept : S n = false)
    (us : List (Metalean.Level 0)) (len : us.length = k) :
    ∃ f, LiteralSlot v S g K L (some n) us f := by
  obtain ⟨occ, rc, resolve, coord, one⟩ := head
  obtain ⟨_, _, _, _, agree⟩ := world.world
  obtain ⟨d, row, _⟩ := agree.resolveSafe n occ resolve
  obtain ⟨rc', _, _, _, found, _, _, _, read, _⟩ := agree.declSound n d occ row resolve
  change L.B.coord occ = some rc' at found
  obtain rfl := Option.some.inj (coord.symm.trans found)
  obtain ⟨_, zeros, _⟩ := read (ℓ := 0) (List.replicate d.params.length .zero) (by simp)
  have size := denoteCoord_length_unique one zeros
  rw [List.length_replicate, List.length_replicate] at size
  obtain ⟨f, den, _⟩ := read us (len.trans size)
  exact ⟨f, n, rfl, foot, kept, occ, _, resolve, coord, den⟩

theorem v_constant_rawP {n i : U32} {us : Slice U32} {t : term.Terms}
    (st : VState G Δ v) (legal : AllReplies (LegalReply pureClosures o) q)
    (call : let body := Twin.Body.Kernel.term.Terms.constant v.en.t n us
            body.eval body.entry q = .ok ((i, t), rest)) :
    let w := { v with en := { v.en with t } }
    VState G Δ w ∧ VExt v w ∧ i.val < termLen t.scope ∧
      SchemaConstArity (fun x => termCell t.scope x.val) n us.val.length i := by
  intro w
  have src := Leap.Host.Transfer.term.Terms.constant_src st.storeOK.terms.store st.levelsWF.mem legal call
  have built := Layered.Check.built_constant st.privBase src
  refine ⟨st.of_privExt rfl built.growth built.u,
    ⟨built.growth.nodesExt.cells, built.u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩,
    built.bound, ?_⟩
  have reads := built.reads
  generalize args : us.val = ls at reads ⊢
  generalize eq : RawTerm.const n ls = r at reads
  cases reads with
  | const cell => cases eq; exact .const cell rfl
  | _ => cases eq

theorem v_proj_zero_raw {n major i : U32} {t : term.Terms}
    (st : VState G Δ v) (bound : major.val < termLen v.en.t.scope)
    (call : term.Terms.node v.en.t (.Proj n 0#u32 major) = .ok (i, t)) :
    let w := { v with en := { v.en with t } }
    VState G Δ w ∧ VExt v w ∧ i.val < termLen t.scope := by
  intro w
  obtain ⟨r, hr⟩ := st.storeOK.terms.decodes major bound
  have built := Layered.Check.built_node (raw := .proj n 0#u32 r) st.privBase call ⟨r, rfl, hr⟩
  exact ⟨st.of_privExt rfl built.growth built.u,
    ⟨built.growth.nodesExt.cells, built.u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩,
    built.bound⟩

theorem v_pack_bytes_rawP {b : native.literals.Bytes} {xs i : U32}
    (st : VState G Δ v)
    (array : b.array.val < termLen v.en.t.scope) (mk : b.mk.val < termLen v.en.t.scope)
    (items : xs.val < termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : let body := Twin.Body.Kernel.native.literals.Verifier.pack_bytes v b xs
            body.eval body.entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < termLen w.en.t.scope := by
  dsimp only at call
  rw [Twin.Body.Kernel.native.literals.Verifier.pack_bytes.eq_body] at call
  obtain ⟨_, hs, call⟩ := body_bind_lift_ok call
  simp only [lift] at hs
  cases Result.ok_injective hs
  obtain ⟨⟨data, v₁⟩, _, app, legal₁, call⟩ := body_bind_legal legal call
  obtain ⟨st₁, e₁, n₁, dataBound, _⟩ :=
    v_app_rawP (args := Array.to_slice (Array.make 1#usize ([xs]) rfl)) st array
      (by simpa [Array.to_slice, Array.make] using items) legal app
  obtain ⟨_, hs, call⟩ := body_bind_lift_ok call
  simp only [lift] at hs
  cases Result.ok_injective hs
  obtain ⟨st₂, e₂, n₂, packed, _⟩ :=
    v_app_rawP (args := Array.to_slice (Array.make 1#usize ([data]) rfl)) st₁
      (termLen_mono_of_vext st st₁ e₁ mk)
      (by simpa [Array.to_slice, Array.make] using dataBound) legal₁ call
  exact ⟨st₂, e₁.trans e₂, n₂.trans n₁, packed⟩

end Layered.Stateful.Native
