import Layered.Check.LiteralSound
import Layered.Nbe.Sound.BuiltinAndConvRules

/-! Interpret the canonical byte rows in a logical world. -/

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement (litC litN fixedSpellings)
open Layered.Nbe Layered.Nbe.Sound Model.Native

namespace Layered.Check

/-- The canonical rows supply the heads and typings used by the verifier at level zero. -/
theorem byteTerms_of_schema {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E}
    (agree : WorldAgreesC W g K L) (hsch : W.ByteArrayTypeSchema)
    (natHead : litC L.E L.B `Nat List.nil = some P.nat)
    (succHead : litC L.E L.B `Nat.succ List.nil = some P.succ)
    (literals : ∀ i, litN L.E L.B i = some (P.lit i)) :
    ∃ B : ByteTerms L.E, B.P = P ∧ ByteHeads L.B B ∧
      ∃ f, litC L.E L.B `List ([.zero]) = some f ∧ Expr.app f B.u8 = B.listU8 := by
  have hL := agree.withPs [] List.nodup_nil false false
  have hkm := agree.knownMatch
  obtain ⟨nNat, nZero, nSucc, nList, nNil, nCons, nByte, nU8OfNat, nArray, nArrayMk, nBytes, nBaMk,
    dNat, dZero, dSucc, dList, dNil, dCons, dByte, dU8OfNat, dArray, dArrayMk, dBytes, dBaMk,
    hkNat, hdNat, hsNat, _hkZero, _hdZero, _hsZero, hkSucc, hdSucc, hsSucc,
    hkList, hdList, hsList, hkNil, hdNil, hsNil, hkCons, hdCons, hsCons,
    hkByte, hdByte, hsByte, hkU8OfNat, hdU8OfNat, hsU8OfNat,
    _, _, _, hkArrayMk, hdArrayMk, hsArrayMk,
    _, _, _, hkBaMk, hstBA,
    hSchNat, _, hSchSucc, hSchByte, hSchU8OfNat, _, _,
    _, hSchArrayMk, hSchList, hSchNil, hSchCons⟩ := hsch
  obtain ⟨_, hdBaMk, hsBaMk, hBaMkParams, _⟩ := hstBA
  have hmNat : (`Nat : Lean.Name) ∈ fixedSpellings := by decide
  have hmList : (`List : Lean.Name) ∈ fixedSpellings := by decide
  have hmNil : (`List.nil : Lean.Name) ∈ fixedSpellings := by decide
  have hmCons : (`List.cons : Lean.Name) ∈ fixedSpellings := by decide
  have hmByte : (`UInt8 : Lean.Name) ∈ fixedSpellings := by decide
  have hmU8OfNat : (`UInt8.ofNat : Lean.Name) ∈ fixedSpellings := by decide
  have hmArrayMk : (`Array.mk : Lean.Name) ∈ fixedSpellings := by decide
  have hmBaMk : (`ByteArray.mk : Lean.Name) ∈ fixedSpellings := by decide
  obtain ⟨_, _, ndNat, _, _, hresNat, _, hcoNat, natTyRead, _, instNat⟩ :=
    known_row_litC hL hmNat hkm.nat hkNat hdNat hsNat
  obtain ⟨_, _, ndSucc, _, _, _, _, _, succTyRead, _, instSucc⟩ :=
    known_row_litC hL (sp := `Nat.succ) (by decide) hkm.nat_succ hkSucc hdSucc hsSucc
  obtain ⟨natT, hn, hdenNat, natTy⟩ := instNat [] (by simp [hSchNat.1])
  obtain rfl : natT = P.nat := Option.some.inj (hn.symm.trans natHead)
  rw [decode_schemaTypeOne hL hSchNat ndNat natTyRead] at natTy
  obtain ⟨hs, a, b, hab, ⟨ua, ha, la⟩, ⟨ub, hb, lb⟩⟩ := hSchSucc
  obtain ⟨succT, hsc, _, succTy⟩ := instSucc [] (by simp [hs])
  obtain rfl : succT = P.succ := Option.some.inj (hsc.symm.trans succHead)
  have succTyped := decode_ofNat hL hresNat hcoNat hdenNat hresNat hcoNat hdenNat ndSucc hs _
    succTyRead succTy ⟨a, b, ua, ub, hab, ha, la, hb, lb⟩
  obtain ⟨_, _, hndBaMkP, tyBaMk, _, _, _, _, hdenBaMkTy, _, hinstBaMk⟩ :=
    known_row_litC hL hmBaMk hkm.byte_array_mk hkBaMk hdBaMk hsBaMk
  obtain ⟨occByte, rcByte, hndByteP, tyByte, _, hresByte, _, hcoByte, hdenByteTy, _, hinstByte⟩ :=
    known_row_litC hL hmByte hkm.uint8 hkByte hdByte hsByte
  obtain ⟨_, _, hndU8OfNatP, tyU8OfNat, _, _, _, _, hdenU8OfNatTy, _, hinstU8OfNat⟩ :=
    known_row_litC hL hmU8OfNat hkm.uint8_of_nat hkU8OfNat hdU8OfNat hsU8OfNat
  obtain ⟨_, _, hndArrayMkP, tyArrayMk, _, _, _, _, hdenArrayMkTy, _, hinstArrayMk⟩ :=
    known_row_litC hL hmArrayMk hkm.array_mk hkArrayMk hdArrayMk hsArrayMk
  obtain ⟨occList, rcList, _, _, _, hresList, _, hcoList, _, _, hinstList⟩ :=
    known_row_litC hL hmList hkm.list hkList hdList hsList
  obtain ⟨_, _, hndNilP, tyNil, _, _, _, _, hdenNilTy, _, hinstNil⟩ :=
    known_row_litC hL hmNil hkm.list_nil hkNil hdNil hsNil
  obtain ⟨_, _, hndConsP, tyCons, _, _, _, _, hdenConsTy, _, hinstCons⟩ :=
    known_row_litC hL hmCons hkm.list_cons hkCons hdCons hsCons
  have htyByteEq := decode_schemaTypeOne hL hSchByte hndByteP hdenByteTy
  have hByteLen : ([] : List (Level 0)).length = dByte.params.length := by simp [hSchByte.1]
  obtain ⟨byteT, hlitByte, hdenByte, hbyteTy⟩ := hinstByte [] hByteLen
  rw [htyByteEq] at hbyteTy
  change Expr L.ζ 0 0 at byteT
  change L.E[(.nil : Metalean.Ctx L.ζ 0 0 0)] ⊢ byteT : .sort (.succ .zero) at hbyteTy
  obtain ⟨_, hListParams, _, _, _, _, _⟩ := hSchList
  obtain ⟨listT0, hlitList, hdenList0, _⟩ := hinstList [Level.zero] (by simp [hListParams])
  change Expr L.ζ 0 0 at listT0
  obtain ⟨hU8Params, aU8, bU8, hndU8, ⟨usN, hnaU8, haaU8⟩, ⟨usB, hnbU8, habU8⟩⟩ := hSchU8OfNat
  obtain ⟨u8OfNatT, hlitU8OfNat, _, hu8OfNatTy⟩ := hinstU8OfNat [] (by simp [hU8Params])
  change Expr L.ζ 0 0 at u8OfNatT
  have hu8OfNatTy' : L.E[.nil] ⊢ u8OfNatT : .forallE P.nat byteT.wk :=
    decode_ofNat hL hresNat hcoNat hdenNat hresByte hcoByte hdenByte hndU8OfNatP hU8Params _
      hdenU8OfNatTy hu8OfNatTy ⟨aU8, bU8, usN, usB, hndU8, hnaU8, haaU8, hnbU8, habU8⟩
  obtain ⟨uN, hNilParams, hNilBody⟩ := hSchNil
  obtain ⟨nilT0, hlitNil0, _, hnilTy⟩ := hinstNil [Level.zero] (by simp [hNilParams])
  change Expr L.ζ 0 0 at nilT0
  have hnilTy' : L.E[.nil] ⊢ nilT0 : .forallE (.sort Level.zero.succ) (.app listT0.wk (.var ⟨0, by omega⟩)) :=
    decode_nil hL hresList hcoList hdenList0 hndNilP hNilParams _ rfl hdenNilTy hnilTy hNilBody
  obtain ⟨uC, hConsParams, hConsBody⟩ := hSchCons
  obtain ⟨consT0, hlitCons0, _, hconsTy⟩ := hinstCons [Level.zero] (by simp [hConsParams])
  change Expr L.ζ 0 0 at consT0
  have hconsTy' : L.E[.nil] ⊢ consT0 :
      .forallE (.sort Level.zero.succ)
        (.forallE (.var ⟨0, by omega⟩)
          (.forallE (.app listT0.wk.wk (.var ⟨0, by omega⟩))
            (.app listT0.wk.wk.wk (.var ⟨0, by omega⟩)))) :=
    decode_cons hL hresList hcoList hdenList0 hndConsP hConsParams _ rfl hdenConsTy hconsTy hConsBody
  obtain ⟨_, hArrayMkParams, _⟩ := hSchArrayMk
  obtain ⟨arrayMkT0, hlitArrayMk, _, _⟩ := hinstArrayMk [Level.zero] (by simp [hArrayMkParams])
  obtain ⟨baMkT, hlitBaMk, _, _⟩ := hinstBaMk [] (by simp [hBaMkParams])
  have wk1_s : ∀ {m : Nat} (x : Expr L.ζ 0 0) (σ : Subst L.ζ 0 1 m),
      x.wk.subst σ = x.wkClosed := fun x σ => Expr.wkClosed_subst x σ
  have wk2_s : ∀ {m : Nat} (x : Expr L.ζ 0 0) (σ : Subst L.ζ 0 2 m),
      x.wk.wk.subst σ = x.wkClosed := fun x σ => Expr.wkClosed_subst x σ
  have wk3_s : ∀ {m : Nat} (x : Expr L.ζ 0 0) (σ : Subst L.ζ 0 3 m),
      x.wk.wk.wk.subst σ = x.wkClosed := fun x σ => Expr.wkClosed_subst x σ
  have hconsByte : L.E[.nil] ⊢ .app consT0 byteT :
      .forallE byteT (.forallE (.app listT0.wk byteT.wk) (.app listT0.wk.wk byteT.wk.wk)) := by
    have h1 := Defeq.app_typed hconsTy' hbyteTy
    have hinst :
        (Expr.forallE (.var ⟨0, by omega⟩)
          (.forallE (.app listT0.wk.wk (.var ⟨0, by omega⟩))
            (.app listT0.wk.wk.wk (.var ⟨0, by omega⟩)))).inst byteT =
        .forallE byteT (.forallE (.app listT0.wk byteT.wk) (.app listT0.wk.wk byteT.wk.wk)) := by
      simp only [Expr.inst, Expr.subst_forallE, Expr.subst_app, Expr.subst_var, wk2_s, wk3_s, Expr.wkClosed, Subst.extend, Subst.lift]
      rfl
    rwa [hinst] at h1
  have nilTyped : L.E[.nil] ⊢ .app nilT0 byteT : .app listT0 byteT := by
    have h1 := Defeq.app_typed hnilTy' hbyteTy
    simp only [Expr.inst, Expr.subst_app, Expr.subst_var, wk1_s, Expr.wkClosed, Subst.extend] at h1
    have hsn : Fin.snoc (α := fun _ => Expr L.ζ 0 0)
        (Subst.id (ζ := L.ζ) (ℓ := 0) (n := 0)) byteT ⟨0, by omega⟩ = byteT := by
      simp [Fin.snoc]
    rwa [hsn] at h1
  refine ⟨⟨P, byteT, u8OfNatT, .app listT0 byteT, .app nilT0 byteT, .app consT0 byteT,
    .app arrayMkT0 byteT, baMkT, ?_, nilTyped, ?_, ?_⟩, rfl,
    ⟨literals, hlitByte, hlitU8OfNat, ⟨_, hlitNil0, rfl⟩, ⟨_, hlitCons0, rfl⟩,
      hlitBaMk, ⟨_, hlitArrayMk, rfl⟩⟩, ⟨_, hlitList, rfl⟩⟩
  · intro k
    simpa only [Expr.inst_wk] using Defeq.app_typed hu8OfNatTy' (P.litTy k)
  · intro x xs hx hxs
    have hstep : L.E[.nil] ⊢ .app (.app consT0 byteT) x :
        .forallE (.app listT0 byteT) (.app listT0.wk byteT.wk) := by
      simpa only [Expr.inst, Expr.subst_forallE, Expr.subst_app, wk1_s, wk2_s, Expr.wkClosed] using
        Defeq.app_typed hconsByte hx
    simpa only [ap₂, Expr.inst, Expr.subst_app, wk1_s, Expr.wkClosed] using Defeq.app_typed hstep hxs
  · intro x y heq
    have hN : L.E[(.nil : Metalean.Ctx L.ζ 0 0 0)] ⊢ P.nat : .sort (.succ .zero) := natTy
    have hw := hN.wk P.nat
    simpa [Expr.inst_wk] using Defeq.appDF hN hw succTyped heq (hw.inst_congr heq)

end Layered.Check
