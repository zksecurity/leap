import Layered.Stateful.Native.StringList
import Layered.Stateful.Native.StringArithmetic
import Layered.Check.VerifierOpFrameP

/-! The string verifier's byte and character inputs and its successful schema calls. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check Model.Native

namespace Layered.Stateful.Native

variable {L : LogicalWorld} {P : Peano L.E} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {o : Option InputId} {q rest : Cursor pureSignature}
  {start out : native.Verifier} {ev : env.Environment} {k : nbe.Known} {c : native.Closure}

/-- The verifier checks the predicate on the constructor's second field
before the list and encoding equations. The byte projection needs only
the state extension and the single placeholder spent by this check. -/
theorem predicateStepP {pred pb value bytes pr opened : U32} {mid : native.Verifier}
    {t : term.Terms} {a b : Cursor pureSignature}
    (st : VState G Δ start) (bound : start.next.val + 1 < 2 ^ 32)
    (live : pred.val < termLen start.en.t.scope)
    (propBound : pr.val < termLen start.en.t.scope) (byteBound : bytes.val < termLen start.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hole : let body := Twin.Body.Kernel.native.Verifier.hole start
            body.eval body.entry q = .ok (((pb, value), mid), a))
    (la : AllReplies (LegalReply pureClosures o) a)
    (subst : let body := Twin.Body.Kernel.term.Terms.subst mid.en.t pred value
             body.eval body.entry a = .ok ((opened, t), b))
    (lb : AllReplies (LegalReply pureClosures o) b)
    (typed : let body := Twin.Body.Kernel.native.Verifier.typed { mid with en := { mid.en with t } }
               (Array.to_slice (Array.make 1#usize ([(pb, bytes)]) rfl)) pr opened
             body.eval body.entry b = .ok ((some (), out), rest)) :
    ∃ G', VState G' Δ out ∧ VExt start out ∧ out.next.val = start.next.val + 1 := by
  obtain ⟨st1, e1, n1, hv⟩ := v_hole_rawP st bound legal hole
  obtain ⟨_, den⟩ := st1.storeOK.terms.decodes pred (termLen_mono_of_vext st st1 e1 live)
  obtain ⟨_, arg⟩ := st1.storeOK.terms.decodes value hv
  have src := (Leap.Host.Transfer.term.Terms.subst_src st1.storeOK.terms.store la subst).1
  have growth := terms_subst_priv_ext st1.privBase den arg src
  have read := (terms_subst_ok st1.storeOK den arg src).2.2.2
  let next := { mid with en := { mid.en with t } }
  have e2 : VExt mid next :=
    ⟨growth.1.nodesExt.cells, growth.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  have st2 : VState G Δ next := st1.of_privExt rfl growth.1 growth.2.1
  have ext := e1.trans e2
  have hb := termLen_mono_of_vext st st2 ext byteBound
  obtain ⟨_, final, e3, n3⟩ := v_typed_rawP
    (ctx := Array.to_slice (Array.make 1#usize ([(pb, bytes)]) rfl))
    st2 (termLen_mono_of_vext st st2 ext propBound) (rawTermDenotes_lt st2.storeOK.terms.store read)
    (by simpa [Array.make, Array.to_slice] using hb) lb typed
  exact ⟨_, final, ext.trans e3, by rw [n3]; exact n1⟩

def SchemaSuccess (o : Option InputId) (body : Body pureSignature (Option Unit × native.Verifier))
    (w : native.Verifier) : Prop :=
  ∃ q rest, AllReplies (LegalReply pureClosures o) q ∧ body.eval body.entry q = .ok ((some (), w), rest)

def StringCalls (o : Option InputId) (start out : native.Verifier) (ev : env.Environment)
    (k : nbe.Known) (c : native.Closure) (b : native.literals.Bytes) (bytes ch : U32) : Prop :=
  ∃ l le d ble v7 v8 v9 v10 v11,
    native.Verifier.logic start c = .ok (some l) ∧ c.get (toStr "Nat.le") = .ok (some le) ∧
    c.get (toStr "Nat.decLe") = .ok (some d) ∧ c.get (toStr "Nat.ble") = .ok (some ble) ∧
    SchemaSuccess o (Twin.Body.Kernel.native.Verifier.decides start l (.Le le) d ble) v7 ∧
    SchemaSuccess o (Twin.Body.Kernel.native.literals.Verifier.string_list_schemas v7 k c b bytes ch) v8 ∧
    SchemaSuccess o (Twin.Body.Kernel.native.literals.Verifier.branch_schemas v8 l c b.list ch) v9 ∧
    SchemaSuccess o (Twin.Body.Kernel.native.literals.Verifier.connective_schemas v9 ev l c false) v10 ∧
    SchemaSuccess o (Twin.Body.Kernel.native.literals.Verifier.connective_schemas v10 ev l c true) v11 ∧
    SchemaSuccess o (Twin.Body.Kernel.native.literals.Verifier.char_schemas v11 ev k c b ch) out

open scoped Model.ProofParts

start_proof stringStartParts {L : LogicalWorld} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {o : Option InputId} {q rest : Cursor pureSignature}
  {start out : native.Verifier} {ev : env.Environment} {k : nbe.Known} {c : native.Closure}
    {B : ByteTerms L.E} {Bl : Option (Bools L.E)} {byteTy charTy : Expr L.ζ 0 0}
    (st0 : VState G Δ start) (world : VWorld start drop g K L B.P Bl)
    (slots : ByteSlots start drop g K L B k)
    (byteSlot : LiteralSlot start drop g K L k.byte_array List.nil byteTy)
    (charSlot : LiteralSlot start drop g K L k.char_ List.nil charTy)
    (_bound : start.next.val + 1 < 2 ^ 32) (l0 : AllReplies (LegalReply pureClosures o) q)
    (_run : let body := Twin.Body.Kernel.native.literals.Verifier.string_schemas start ev k c
           body.eval body.entry q = .ok ((some (), out), rest)) :
    ∃ G' mid b bytes ch, VState G' Δ mid ∧ VExt start mid ∧ mid.next.val = start.next.val + 1 ∧
      BytesRead mid drop g K L B List.nil .nil b ∧
      VRead L mid drop g K List.nil .nil bytes byteTy ∧ VRead L mid drop g K List.nil .nil ch charTy ∧
      StringCalls o mid out ev k c b bytes ch := by
  dsimp only at _run
  rw [Twin.Body.Kernel.native.literals.Verifier.string_schemas.eq_body] at _run
  obtain ⟨⟨opt, v1⟩, _, call1, l1, _run⟩ := body_bind_legal l0 _run
  cases opt
  case none => cases Result.ok_injective (body_lift_ok _run).1
  rename_i b
  obtain ⟨st1, e1, _n1, _br⟩ := v_bytesP (ps := []) (Γ := .nil) st0 slots ⟨by simp, by simp⟩
    (by rw [world.srcLevels]; exact st0.levelZero) l0 call1
  obtain ⟨nb, foundB, fb, kb, hb⟩ := byteSlot
  obtain ⟨nc, foundC, fc, kc, hc⟩ := charSlot
  dsimp only at _run
  rw [foundB, foundC] at _run
  obtain ⟨⟨bytes, v2⟩, _, call2, l2, _run⟩ := body_bind_legal l1 _run
  obtain ⟨st2, e2, _n2, _rb⟩ := v_cP (ps := []) (Γ := .nil) st1 ⟨by simp, by simp⟩
    (cfootprint_of_vext fb e1) kb hb l1 call2
  obtain ⟨⟨ch, v3⟩, _, call3, l3, _run⟩ := body_bind_legal l2 _run
  obtain ⟨st3, e3, _n3, _rc⟩ := v_cP (ps := []) (Γ := .nil) st2 ⟨by simp, by simp⟩
    (cfootprint_of_vext fc (e1.trans e2)) kc hc l2 call3
  have x3 := (e1.trans e2).trans e3
  obtain ⟨⟨pr, v4⟩, _, call4, _l4, _run⟩ := body_bind_legal l3 _run
  obtain ⟨_st4, _e4, _n4, _rp⟩ := v_propP (ps := []) (Γ := .nil) st3 (st0.vworld_mono world x3)
    ⟨by simp, by simp⟩ l3 call4

finish_proof stringStartParts := by
  cases string : k.string <;> rw [string] at _run
  case none => cases Result.ok_injective (body_lift_ok _run).1
  obtain ⟨ctor, _, _, l4a, _run⟩ := body_bind_legal _l4 _run
  cases ctor
  case none => cases Result.ok_injective (body_lift_ok _run).1
  obtain ⟨_, scope, _run⟩ := body_bind_lift_ok _run
  cases terms_deref_eq scope
  obtain ⟨_, _, _run⟩ := body_bind_lift_ok _run
  obtain ⟨found, _, _, l4b, _run⟩ := body_bind_legal l4a _run
  cases found
  case none => cases Result.ok_injective (body_lift_ok _run).1
  obtain ⟨_, _, _run⟩ := body_bind_lift_ok _run
  obtain ⟨view, _, _, l4c, _run⟩ := body_bind_legal l4b _run
  cases view <;> try cases Result.ok_injective (body_lift_ok _run).1
  obtain ⟨_, scope, _run⟩ := body_bind_lift_ok _run
  cases terms_deref_eq scope
  obtain ⟨view, _, seen, _l4d, _run⟩ := body_bind_legal l4c _run
  cases view <;> try cases Result.ok_injective (body_lift_ok _run).1

  have live := (VFP.view_operands (v := v4) _st4.storeOK l4c seen).2 _ _ rfl
  obtain ⟨⟨⟨pb, x⟩, v5⟩, _, hole, l5, _run⟩ := body_bind_legal _l4d _run
  obtain ⟨⟨opened, t⟩, _, sub, l5a, _run⟩ := body_bind_legal l5 _run
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v6⟩, _, typed, _l6, _run⟩ := body_bind_legal l5a _run
  cases accepted
  case none => cases Result.ok_injective (body_lift_ok _run).1
  have rb4 := _rb.mono (e3.trans _e4)
  obtain ⟨_, st6, e6, n6⟩ := predicateStepP _st4 (by rw [_n4, _n3, _n2, _n1]; exact _bound)
    live (VRead.lt _st4 _rp) (VRead.lt _st4 rb4) _l4d hole l5 sub l5a typed
  have x6 := (x3.trans _e4).trans e6
  refine ⟨_, v6, b, bytes, ch, st6, x6, by rw [n6, _n4, _n3, _n2, _n1],
    _br.mono (((e2.trans e3).trans _e4).trans e6), ?_, ?_, ?_⟩
  · simpa only [w_zero] using rb4.mono e6
  · simpa only [w_zero] using _rc.mono (_e4.trans e6)
  obtain ⟨found, logic, _run⟩ := body_bind_lift_ok _run
  cases found
  case none => cases Result.ok_injective (body_lift_ok _run).1
  rename_i l
  obtain ⟨found, gle, _run⟩ := body_bind_lift_ok _run
  cases found
  case none => cases Result.ok_injective (body_lift_ok _run).1
  rename_i le
  obtain ⟨found, gdec, _run⟩ := body_bind_lift_ok _run
  cases found
  case none => cases Result.ok_injective (body_lift_ok _run).1
  rename_i d
  obtain ⟨found, gble, _run⟩ := body_bind_lift_ok _run
  cases found
  case none => cases Result.ok_injective (body_lift_ok _run).1
  rename_i ble
  obtain ⟨⟨accepted, v7⟩, _, call7, l7, _run⟩ := body_bind_legal _l6 _run
  cases accepted
  case none => cases Result.ok_injective (body_lift_ok _run).1
  obtain ⟨⟨accepted, v8⟩, _, call8, l8, _run⟩ := body_bind_legal l7 _run
  cases accepted
  case none => cases Result.ok_injective (body_lift_ok _run).1
  obtain ⟨⟨accepted, v9⟩, _, call9, l9, _run⟩ := body_bind_legal l8 _run
  cases accepted
  case none => cases Result.ok_injective (body_lift_ok _run).1
  obtain ⟨⟨accepted, v10⟩, _, call10, l10, _run⟩ := body_bind_legal l9 _run
  cases accepted
  case none => cases Result.ok_injective (body_lift_ok _run).1
  obtain ⟨⟨accepted, v11⟩, _, call11, l11, _run⟩ := body_bind_legal l10 _run
  cases accepted
  case none => cases Result.ok_injective (body_lift_ok _run).1
  exact ⟨l, le, d, ble, v7, v8, v9, v10, v11, logic, gle, gdec, gble,
    ⟨_, _, _l6, call7⟩, ⟨_, _, l7, call8⟩, ⟨_, _, l8, call9⟩, ⟨_, _, l9, call10⟩,
    ⟨_, _, l10, call11⟩, ⟨_, _, l11, _run⟩⟩

theorem stringStartP {L : LogicalWorld} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {o : Option InputId} {q rest : Cursor pureSignature}
  {start out : native.Verifier} {ev : env.Environment} {k : nbe.Known} {c : native.Closure}
    {B : ByteTerms L.E} {Bl : Option (Bools L.E)} {byteTy charTy : Expr L.ζ 0 0}
    (st0 : VState G Δ start) (world : VWorld start drop g K L B.P Bl)
    (slots : ByteSlots start drop g K L B k)
    (byteSlot : LiteralSlot start drop g K L k.byte_array List.nil byteTy)
    (charSlot : LiteralSlot start drop g K L k.char_ List.nil charTy)
    (bound : start.next.val + 1 < 2 ^ 32) (l0 : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.string_schemas start ev k c
           body.eval body.entry q = .ok ((some (), out), rest)) :
    ∃ G' mid b bytes ch, VState G' Δ mid ∧ VExt start mid ∧ mid.next.val = start.next.val + 1 ∧
      BytesRead mid drop g K L B List.nil .nil b ∧
      VRead L mid drop g K List.nil .nil bytes byteTy ∧ VRead L mid drop g K List.nil .nil ch charTy ∧
      StringCalls o mid out ev k c b bytes ch :=
  stringStartParts st0 world slots byteSlot charSlot bound l0 run

end Layered.Stateful.Native
