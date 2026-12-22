import Layered.Stateful.Native.Core

/-! A constructor selected by the literal verifier lies in the same footprint
as the inductive declaration whose constructor array it reads. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Models
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.Host.Accessors
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check Model.Native

namespace Layered.Stateful.Native

theorem literalConstructor {v : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {o : Option InputId} {q rest : Cursor pureSignature} {n ctor : U32} {i : Usize}
    (st : VState G Δ v) (world : VWorld v drop g K L P Bl)
    (foot : CFootprint (maskedNatFree v drop) g K n) (kept : drop n = false)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.constructor v.en.env n i
           body.eval body.entry q = .ok (some ctor, rest)) :
    CFootprint (maskedNatFree v drop) g K ctor ∧ drop ctor = false := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.literals.constructor.eq_body] at run
  obtain ⟨_, decls, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective decls
  obtain ⟨found, _, readDecl, run⟩ := body_bind_ok run
  obtain ⟨rows, state⟩ := st.vs
  have lookup := mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl state.envOK.declsFlat legal readDecl
  cases found
  case none => cases Result.ok_injective (body_lift_ok run).1
  rename_i decl
  have result := (body_lift_ok run).1
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at result
  have hit := Result.ok_injective ((state.envOK.table.map n).symm.trans lookup)
  have physical : (natFreeWorld v.en.t v.en.env v.en.known).decl n = some (declInfo decl) := by
    rw [natFreeWorld_eq_natFree_engineWorld state.envOK.table]
    change (engineWorld v.en).decl n = _
    rw [engineWorld_decl_rows state.envOK.table, hit]
    rfl
  obtain ⟨_, known, sub, _⟩ := world.world
  have closed := worldSubClosed_of_knownExtends known sub
  have row := (closed.decl_clean n kept).trans physical
  cases kind : decl.kind <;> rw [kind] at result
  all_goals try cases Result.ok_injective result
  rename_i np ni ctors recFlag nst all res idx imp k proj eta large
  simp only [slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val, bind_ok,
    core.option.OptionShared0T.copied] at result
  have member : ctors.val[i.val]? = some ctor := Result.ok_injective result
  have edge : CRowEdge (maskedNatFree v drop) n ctor :=
    .indCtor row kind (List.mem_of_getElem? member)
  exact ⟨.step foot edge, closed.row_closed _ _ _ row edge⟩

end Layered.Stateful.Native
