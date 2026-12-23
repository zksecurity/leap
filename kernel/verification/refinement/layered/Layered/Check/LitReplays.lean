import Layered.Check.Replays
import Layered.Nbe.KnownTransportLit

/-!
# Replays under a different `known` table

`Derives.lit_transport` lifted to `Replays`: every replay frame's locals are the table's at the frame's context,
so a literal-free table gives the frame condition of each frame.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The table `k'` agrees with `known` on every slot the derivation rules read, except where the gate excludes
the literals that read them. -/
def KnownAgrees (known k' : nbe.Known) (g : LitGate) : Prop :=
  (g.nat = true → g.byteArray = true) ∧ (g.byteArray = true → g.str = true) ∧
  (g.nat = false → k'.nat = known.nat) ∧
  (g.byteArray = false → k'.byte_array = known.byte_array ∧ k'.byte_array_mk = known.byte_array_mk ∧
    k'.array = known.array ∧ k'.array_mk = known.array_mk ∧
    k'.uint8 = known.uint8 ∧ k'.uint8_of_nat = known.uint8_of_nat ∧
    k'.list = known.list ∧ k'.list_nil = known.list_nil ∧ k'.list_cons = known.list_cons) ∧
  (g.str = false → k'.string = known.string ∧ k'.string_of_list = known.string_of_list ∧
    k'.char_ = known.char_ ∧ k'.char_of_nat = known.char_of_nat) ∧
  k'.nat_zero = known.nat_zero ∧ k'.nat_succ = known.nat_succ ∧
  k'.bool_true = known.bool_true ∧ k'.bool_false = known.bool_false ∧
  (g.nat = true → known.nat_zero = none ∧ known.nat_succ = none)

/-- The locals of table `T` at context `c` whose indices are in `F` hold no literal of a gated kind. -/
def LitTable (W : World) (g : LitGate) (F : Nat → Prop) (T : LocalTable) (c : Nat) : Prop :=
  ∀ lid l, T c lid = some l → F l.index → LitVal W g F l.ty ∧ ∀ e, l.value = some e → LitTerm W g F e

theorem LitTable.ctx {W : World} {g : LitGate} {F : Nat → Prop} {T : LocalTable} {Δ Δ' : Ctx}
    (hT : LitTable W g F T Δ.context) (hf : OFrame T Δ (.dependent Δ.context) Δ') : LitCtx W g F Δ' := by
  intro lid l hl hF
  have hc : Δ'.context = Δ.context := hf.2.2.2.2.2
  rw [hf.1 lid, hc] at hl
  exact hT lid l hl hF

theorem Derives.lit_transport_of {W : World} {g : LitGate} {F : Nat → Prop} {k' : nbe.Known}
    (hk : KnownAgrees W.known k' g) (hWorld : LitWorld W g F) {Δ : Ctx} {f : Form} (h : Derives W Δ f)
    (hΔ : LitCtx W g F Δ) (hin : LitInputs W g F f) :
    LitOutputs W g F f ∧ Derives { W with known := k' } Δ f := by
  obtain ⟨hGateNat, hGateBA, hNat, hBA, hStr, hZ, hS, hT, hF, hNC⟩ := hk
  exact Derives.lit_transport hWorld hGateNat hGateBA hNat hBA hStr hZ hS hT hF hNC h hΔ hin

theorem Replays.lit_transport {W : World} {g : LitGate} {F : Nat → Prop} {k' : nbe.Known}
    (hk : KnownAgrees W.known k' g) (hWorld : LitWorld W g F) {T : LocalTable} {Δ : Ctx} {f : Form}
    (hT : LitTable W g F T Δ.context) (h : Replays W T Δ f) (hin : LitInputs W g F f) :
    Replays { W with known := k' } T Δ f := fun Δ' hf =>
  (Derives.lit_transport_of hk hWorld (h Δ' hf) (hT.ctx hf) hin).2

theorem Replays.lit_outputs {W : World} {g : LitGate} {F : Nat → Prop} {k' : nbe.Known}
    (hk : KnownAgrees W.known k' g) (hWorld : LitWorld W g F) {T : LocalTable} {Δ Δ' : Ctx} {f : Form}
    (hT : LitTable W g F T Δ.context) (h : Replays W T Δ f) (hin : LitInputs W g F f)
    (hcur : OFrame T Δ (.dependent Δ.context) Δ') : LitOutputs W g F f :=
  (Derives.lit_transport_of hk hWorld (h Δ' hcur) (hT.ctx hcur) hin).1

end Layered.Check
