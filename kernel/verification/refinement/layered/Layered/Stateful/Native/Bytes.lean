import Layered.Stateful.Native.DecideFuel

/-! Interpretation of the native verifier's shared byte and list builders. -/

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical
open Model.Native

namespace Layered.Stateful.Native

variable {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
  {L : LogicalWorld} {B : Layered.Check.ByteTerms L.E}
  {o : Option InputId} {q rest : Cursor pureSignature}

/-- A known name and its checked universe instantiation in the masked world. -/
def LiteralSlot (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC)
    (K₀ : U32 → Prop) (L : LogicalWorld) (slot : Option U32) (us : List (Metalean.Level 0))
    (h : Expr L.ζ 0 0) : Prop :=
  ∃ n, slot = some n ∧ CFootprint (maskedNatFree v S_drop) g K₀ n ∧ S_drop n = false ∧
    ∃ occ rc, L.B.resolve n = some occ ∧ L.B.coord occ = some rc ∧
      denoteCoord (ℓ := 0) L.E L.B rc us = some h

/-- Inputs of the seven builders in `Verifier::bytes`. -/
structure ByteSlots (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC)
    (K₀ : U32 → Prop) (L : LogicalWorld) (B : Layered.Check.ByteTerms L.E) (k : nbe.Known) : Prop where
  byte : LiteralSlot v S_drop g K₀ L k.uint8 List.nil B.u8
  list : ∃ f, LiteralSlot v S_drop g K₀ L k.list ([.zero]) f ∧ Expr.app f B.u8 = B.listU8
  nil : ∃ f, LiteralSlot v S_drop g K₀ L k.list_nil ([.zero]) f ∧ Expr.app f B.u8 = B.nilU8
  cons : ∃ f, LiteralSlot v S_drop g K₀ L k.list_cons ([.zero]) f ∧ Expr.app f B.u8 = B.consU8
  array : ∃ f, LiteralSlot v S_drop g K₀ L k.array_mk ([.zero]) f ∧ Expr.app f B.u8 = B.arrMkU8
  ofNat : LiteralSlot v S_drop g K₀ L k.uint8_of_nat List.nil B.u8OfNat
  byteMk : LiteralSlot v S_drop g K₀ L k.byte_array_mk ([]) B.mkHead

/-- The seven returned expressions, in the same placeholder context. -/
structure BytesRead (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC)
    (K₀ : U32 → Prop) (L : LogicalWorld) (B : Layered.Check.ByteTerms L.E)
    (ps : List U32) (Γ : Metalean.Ctx L.ζ 0 0 ps.length) (b : native.literals.Bytes) : Prop where
  byte : VRead L v S_drop g K₀ ps Γ b.byte B.U8
  list : VRead L v S_drop g K₀ ps Γ b.list B.U8L
  nil : VRead L v S_drop g K₀ ps Γ b.nil (Model.Native.w B.nilU8)
  cons : VRead L v S_drop g K₀ ps Γ b.cons (Model.Native.w B.consU8)
  ofNat : VRead L v S_drop g K₀ ps Γ b.of_nat (Model.Native.w B.u8OfNat)
  array : VRead L v S_drop g K₀ ps Γ b.array (Model.Native.w B.arrMkU8)
  byteMk : VRead L v S_drop g K₀ ps Γ b.mk (Model.Native.w B.mkHead)

variable {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {b : native.literals.Bytes}

theorem BytesRead.mono (h : BytesRead v S_drop g K₀ L B ps Γ b) (ext : VExt v w) :
    BytesRead w S_drop g K₀ L B ps Γ b :=
  ⟨h.byte.mono ext, h.list.mono ext, h.nil.mono ext, h.cons.mono ext, h.ofNat.mono ext,
    h.array.mono ext, h.byteMk.mono ext⟩

private theorem v_specializeP {f x i : U32} {fE a result : Expr L.ζ 0 0}
    (st : VState G Δ v)
    (fn : VRead L v S_drop g K₀ ps Γ f (Model.Native.w fE))
    (arg : VRead L v S_drop g K₀ ps Γ x (Model.Native.w a))
    (eq : Expr.app fE a = result)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let args := Array.to_slice (Array.make 1#usize ([x]) rfl)
           let body := Twin.Body.Kernel.native.Verifier.app v f args
           body.eval body.entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (Model.Native.w result) := by
  subst result
  rw [Model.Native.w, Expr.wkClosed_app]
  exact v_appP (args := Array.to_slice (Array.make 1#usize ([x]) rfl)) (argsE := [Model.Native.w a])
    st fn (by simpa [Array.to_slice, Array.make] using List.Forall₂.cons arg .nil) legal run

theorem v_bytesP {k : nbe.Known} (st : VState G Δ v)
    (slots : ByteSlots v S_drop g K₀ L B k)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (zero : L.srcLevels 0 = some .Zero)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.bytes v k
           body.eval body.entry q = .ok ((some b, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ BytesRead w S_drop g K₀ L B ps Γ b := by
  obtain ⟨byteN, byteSlot, byteFoot, byteKept, byteHead⟩ := slots.byte
  obtain ⟨listF, ⟨listN, listSlot, listFoot, listKept, listHead⟩, listEq⟩ := slots.list
  obtain ⟨nilF, ⟨nilN, nilSlot, nilFoot, nilKept, nilHead⟩, nilEq⟩ := slots.nil
  obtain ⟨consF, ⟨consN, consSlot, consFoot, consKept, consHead⟩, consEq⟩ := slots.cons
  obtain ⟨arrF, ⟨arrN, arrSlot, arrFoot, arrKept, arrHead⟩, arrEq⟩ := slots.array
  obtain ⟨ofN, ofSlot, ofFoot, ofKept, ofHead⟩ := slots.ofNat
  obtain ⟨mkN, mkSlot, mkFoot, mkKept, mkHead⟩ := slots.byteMk
  dsimp only at run
  rw [Twin.Body.Kernel.native.literals.Verifier.bytes.eq_body] at run
  dsimp only at run
  rw [byteSlot, listSlot, nilSlot, consSlot, arrSlot, ofSlot, mkSlot] at run
  obtain ⟨⟨byte, v₁⟩, _, cByte, l₁, run⟩ := body_bind_legal legal run
  obtain ⟨st₁, e₁, n₁, rByte⟩ := v_cP (L := L) (Γ := Γ) (h := B.u8) st hps byteFoot byteKept byteHead legal cByte
  have ps₁ : ps.Nodup ∧ ∀ p ∈ ps, p.val < v₁.next.val := by rw [n₁]; exact hps
  have levels : List.Forall₂ (UnivDenotes L.srcLevels List.nil List.nodup_nil)
      (Array.to_slice (Array.make 1#usize ([0#u32]) rfl)).val ([.zero]) :=
    by simp only [Array.to_slice, Array.make]; exact .cons ⟨.zero, .zero zero, rfl⟩ .nil
  obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
  simp only [lift] at slice
  cases Result.ok_injective slice
  obtain ⟨⟨listH, t2⟩, _, call2, l2, run⟩ := body_bind_legal l₁ run
  obtain ⟨st2, e2, r2⟩ := v_constantP (L := L) (Γ := Γ) (h := listF)
    (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl)) (levels := [.zero]) st₁ ps₁
    (cfootprint_of_vext listFoot e₁) listKept levels listHead l₁ call2
  have x2 := e₁.trans e2
  obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
  simp only [lift] at slice
  cases Result.ok_injective slice
  obtain ⟨⟨nilH, t3⟩, _, call3, l3, run⟩ := body_bind_legal l2 run
  obtain ⟨st3, e3, r3⟩ := v_constantP (L := L) (Γ := Γ) (h := nilF)
    (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl)) (levels := [.zero]) st2 ps₁
    (cfootprint_of_vext nilFoot x2) nilKept levels nilHead l2 call3
  have x3 := x2.trans e3
  obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
  simp only [lift] at slice
  cases Result.ok_injective slice
  obtain ⟨⟨consH, t4⟩, _, call4, l4, run⟩ := body_bind_legal l3 run
  obtain ⟨st4, e4, r4⟩ := v_constantP (L := L) (Γ := Γ) (h := consF)
    (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl)) (levels := [.zero]) st3 ps₁
    (cfootprint_of_vext consFoot x3) consKept levels consHead l3 call4
  have x4 := x3.trans e4
  obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
  simp only [lift] at slice
  cases Result.ok_injective slice
  obtain ⟨⟨arrayH, t5⟩, _, call5, l5, run⟩ := body_bind_legal l4 run
  obtain ⟨st5, e5, r5⟩ := v_constantP (L := L) (Γ := Γ) (h := arrF)
    (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl)) (levels := [.zero]) st4 ps₁
    (cfootprint_of_vext arrFoot x4) arrKept levels arrHead l4 call5
  have x5 := x4.trans e5
  have y5 := ((e2.trans e3).trans e4).trans e5
  obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
  simp only [lift] at slice
  cases Result.ok_injective slice
  obtain ⟨⟨listId, v6⟩, _, call6, l6, run⟩ := body_bind_legal l5 run
  obtain ⟨st6, e6, n6, r6⟩ := v_specializeP st5 (r2.mono ((e3.trans e4).trans e5))
    (rByte.mono y5) listEq l5 call6
  have x6 := x5.trans e6
  have y6 := y5.trans e6
  obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
  simp only [lift] at slice
  cases Result.ok_injective slice
  obtain ⟨⟨nilId, v7⟩, _, call7, l7, run⟩ := body_bind_legal l6 run
  obtain ⟨st7, e7, n7, r7⟩ := v_specializeP st6 (r3.mono ((e4.trans e5).trans e6))
    (rByte.mono y6) nilEq l6 call7
  have x7 := x6.trans e7
  have y7 := y6.trans e7
  obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
  simp only [lift] at slice
  cases Result.ok_injective slice
  obtain ⟨⟨consId, v8⟩, _, call8, l8, run⟩ := body_bind_legal l7 run
  obtain ⟨st8, e8, n8, r8⟩ := v_specializeP st7 (r4.mono ((e5.trans e6).trans e7))
    (rByte.mono y7) consEq l7 call8
  have x8 := x7.trans e8
  have y8 := y7.trans e8
  obtain ⟨⟨ofNatId, v9⟩, _, call9, l9, run⟩ := body_bind_legal l8 run
  obtain ⟨st9, e9, n9, r9⟩ := v_cP (L := L) (Γ := Γ) (h := B.u8OfNat) st8
    ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) x8.nextLe⟩
    (cfootprint_of_vext ofFoot x8) ofKept ofHead l8 call9
  have x9 := x8.trans e9
  have y9 := y8.trans e9
  obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
  simp only [lift] at slice
  cases Result.ok_injective slice
  obtain ⟨⟨arrId, v10⟩, _, call10, l10, run⟩ := body_bind_legal l9 run
  obtain ⟨st10, e10, n10, r10⟩ := v_specializeP st9 (r5.mono (((e6.trans e7).trans e8).trans e9))
    (rByte.mono y9) arrEq l9 call10
  have x10 := x9.trans e10
  have y10 := y9.trans e10
  obtain ⟨⟨mkId, v11⟩, _, call11, -, run⟩ := body_bind_legal l10 run
  obtain ⟨st11, e11, n11, r11⟩ := v_cP (L := L) (Γ := Γ) (h := B.mkHead) st10
    ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) x10.nextLe⟩
    (cfootprint_of_vext mkFoot x10) mkKept mkHead l10 call11
  have x11 := x10.trans e11
  cases Result.ok_injective (body_lift_ok run).1
  have z9 := e10.trans e11
  have z8 := e9.trans z9
  have z7 := e8.trans z8
  have z6 := e7.trans z7
  exact ⟨st11, x11, by rw [n11, n10, n9, n8, n7, n6]; exact n₁,
    (rByte.mono (y10.trans e11)), r6.mono z6, r7.mono z7, r8.mono z8, r9.mono z9, r10.mono e11, r11⟩

/-- The spelling table and the verifier refer to the same retained declaration. -/
theorem LiteralSlot.of_litC {kn : nbe.Known} {sp : Lean.Name} {slot : Option U32}
    {us : List (Metalean.Level 0)} {e : Expr L.ζ 0 0}
    (agree : WorldAgreesC (maskedNatFreeAt v S_drop kn) g K₀ (withTerms L v.en.t))
    (fixed : sp ∈ fixedSpellings) (hname : slot = g.resolve sp)
    (read : litC L.E L.B sp us = some e) :
    LiteralSlot v S_drop g K₀ L slot us e := by
  unfold litC at read
  cases hs : L.B.support sp with
  | none => rw [hs] at read; cases read
  | some occ =>
    rw [hs] at read
    cases hc : L.B.coord occ with
    | none => simp [hc] at read
    | some rc =>
      simp [hc] at read
      have support := agree.spellingsAgree sp fixed
      unfold withTerms at support
      cases hg : g.resolve sp with
      | none => simp [hg, hs] at support
      | some n =>
        refine ⟨n, hname.trans hg, .ofSpelling ⟨sp, fixed, hg⟩, ?_, occ, rc, ?_, hc, read⟩
        · cases hd : S_drop n with
          | false => rfl
          | true => simp [hg, maskedNatFreeAt, Layered.Check.maskWorld, hd, hs] at support
        · cases hd : (maskedNatFreeAt v S_drop kn).decl n with
          | none => simp [hg, hd, hs] at support
          | some d =>
            by_cases safe : d.unsafe_ = false ∧ d.partial_ = false
            · simp only [hg, hd, safe] at support
              obtain ⟨occ', resolved, matched⟩ := support
              have same : occ = occ' := Option.some.inj (hs.symm.trans matched)
              exact same.symm ▸ resolved
            · simp [hg, hd, safe, hs] at support

/-- A canonical byte package supplies all seven verifier slots in the concrete world. -/
theorem ByteSlots.of_heads {k kn : nbe.Known}
    (agree : WorldAgreesC (maskedNatFreeAt v S_drop kn) g K₀ (withTerms L v.en.t))
    (ext : KnownExtends k kn)
    (present : k.uint8.isSome ∧ k.list.isSome ∧ k.list_nil.isSome ∧ k.list_cons.isSome ∧
      k.array_mk.isSome ∧ k.uint8_of_nat.isSome ∧ k.byte_array_mk.isSome)
    (heads : Layered.Check.ByteHeads L.B B)
    (list : ∃ f, litC L.E L.B `List ([.zero]) = some f ∧ Expr.app f B.u8 = B.listU8) :
    ByteSlots v S_drop g K₀ L B k := by
  have same {a b : Option U32} (someA : a.isSome) (extend : ∀ n, a = some n → b = some n) :
      a = b := by
    obtain ⟨n, h⟩ := Option.isSome_iff_exists.mp someA
    exact h.trans (extend n h).symm
  obtain ⟨u, l, n, c, a, o, m⟩ := present
  obtain ⟨listF, listHead, listEq⟩ := list
  obtain ⟨nilF, nilHead, nilEq⟩ := heads.nil
  obtain ⟨consF, consHead, consEq⟩ := heads.cons
  obtain ⟨arrF, arrHead, arrEq⟩ := heads.array
  have names := agree.knownMatch
  exact {
    byte := .of_litC agree (by decide) ((same u ext.uint8).trans names.uint8) heads.u8
    list := ⟨listF, .of_litC agree (by decide) ((same l ext.list).trans names.list) listHead, listEq⟩
    nil := ⟨nilF, .of_litC agree (by decide) ((same n ext.list_nil).trans names.list_nil) nilHead, nilEq⟩
    cons := ⟨consF, .of_litC agree (by decide) ((same c ext.list_cons).trans names.list_cons) consHead, consEq⟩
    array := ⟨arrF, .of_litC agree (by decide) ((same a ext.array_mk).trans names.array_mk) arrHead, arrEq⟩
    ofNat := .of_litC agree (by decide) ((same o ext.uint8_of_nat).trans names.uint8_of_nat) heads.ofNat
    byteMk := .of_litC agree (by decide) ((same m ext.byte_array_mk).trans names.byte_array_mk) heads.byteMk }

/-- The same hole can occur in different positions in the three indexing equations. -/
private theorem holeCell {p i : U32}
    (st : VState G Δ v) (legal : AllReplies (LegalReply pureClosures o) q)
    (call : let body := Twin.Body.Kernel.native.Verifier.hole v
            body.eval body.entry q = .ok (((p, i), w), rest)) :
    termCell w.en.t.scope i.val = some (.Free p) := by
  have built := (Layered.Check.verifier_hole_term st.privBase
    (verifier_hole_srcP st.storeOK st.levelsWF legal call)).2.2
  cases built.reads with | free hc => exact hc

private theorem readHoleAt {p i : U32} {j : Var ps.length}
    (cell : termCell v.en.t.scope i.val = some (.Free p))
    (bounds : ps.Nodup ∧ ∀ z ∈ ps, z.val < v.next.val)
    (atIndex : placeholderMap ps p = some j) :
    VRead L v S_drop g K₀ ps Γ i (.var j) := by
  refine ⟨bounds.1, bounds.2, fun _ => .free cell, ?_, ?_, .free cell atIndex, .free cell, .free cell⟩
  · intro c h; cases h <;> simp [cell] at *
  · intro kind h; cases h <;> simp [cell] at *

open Layered.Check.ByteHeads

/-- In a two-hole list equation, every closed handle denotes its weakening. -/
private theorem readTele2 {p₀ p₁ i : U32} {d₀ : Expr L.ζ 0 0} {d₁ : Expr L.ζ 0 1}
    {a : Expr L.ζ 0 0}
    (h : VRead L v S_drop g K₀ ([]) .nil i a)
    (lt₀ : p₀.val < v.next.val) (lt₁ : p₁.val < v.next.val) (fresh : p₁ ∉ [p₀]) :
    VRead L v S_drop g K₀ ([p₀, p₁]) (tele2 d₀ d₁) i (Model.Native.w a) :=
  by
    have h₀ := VRead.wk (D := d₀) (p := p₀) h (by simp) lt₀
    have h₁ := VRead.wk (D := d₁) h₀ fresh lt₁
    simpa [Model.Native.w, Expr.wkClosed, Expr.wk, Expr.rename_rename, tele2, tele1] using h₁

open scoped Model.ProofParts

start_proof byte_schemas_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {B : Layered.Check.ByteTerms L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {size : Bool} {modOp : Expr L.ζ 0 0} {k : nbe.Known} {closure : native.Closure} {n : U32}
    {fE : Expr L.ζ 0 0} {Bl : Option (Bools L.E)}
    (st : VState G Δ v) (world : VWorld v S_drop g K₀ L B.P Bl)
    (slots : ByteSlots v S_drop g K₀ L B k)
    (foot : CFootprint (maskedNatFree v S_drop) g K₀ n) (kept : S_drop n = false)
    (head : DenotesHead L n 0 fE) (next : v.next.val + 3 < 2 ^ 32)
    (_modHead : size = false → ∀ m, native.Closure.get closure (toStr "Nat.mod") = .ok (some m) →
      CFootprint (maskedNatFree v S_drop) g K₀ m ∧ S_drop m = false ∧ DenotesHead L m 0 modOp)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.byte_schemas v k n closure size
           body.eval body.entry q = .ok ((some (), w), rest)) :
    (if size then SizeChecks B fE else GetChecks B fE modOp) := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.literals.Verifier.byte_schemas.eq_body] at run
  obtain ⟨⟨bytes, v1⟩, _, call1, l1, run⟩ := body_bind_legal legal run
  cases bytes
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  rename_i b
  obtain ⟨st1, e1, n1, read⟩ := v_bytesP (ps := []) (Γ := .nil) st slots ⟨List.nodup_nil, by simp⟩
    (by rw [world.srcLevels]; exact st.levelZero) legal call1
  obtain ⟨⟨f, v2⟩, _, call2, l2, run⟩ := body_bind_legal l1 run
  obtain ⟨st2, e2, n2, rf⟩ := v_cP (ps := []) (Γ := .nil) st1 ⟨List.nodup_nil, by simp⟩
    (cfootprint_of_vext foot e1) kept head l1 call2
  obtain ⟨⟨nat, v3⟩, _, call3, l3, run⟩ := body_bind_legal l2 run
  have x2 := e1.trans e2
  obtain ⟨st3, e3, n3, rn⟩ := v_natP (ps := []) (Γ := .nil) st2 (st.vworld_mono world x2)
    ⟨List.nodup_nil, by simp⟩ l2 call3
  have x3 := x2.trans e3
  obtain ⟨⟨zero, v4⟩, _, call4, l4, run⟩ := body_bind_legal l3 run
  obtain ⟨st4, e4, n4, rz⟩ := v_zeroP (ps := []) (Γ := .nil) st3 (st.vworld_mono world x3)
    ⟨List.nodup_nil, by simp⟩ l3 call4
  obtain ⟨⟨⟨px, x⟩, v5⟩, _, call5, l5, run⟩ := body_bind_legal l4 run
  obtain ⟨st5, e5, -, -, n5, px5, rx⟩ := v_holeP (ps := []) (Γ := .nil) (D := B.U8) st4
    ⟨List.nodup_nil, by simp⟩ (by rw [n4, n3, n2, n1]; omega) l4 call5
  obtain ⟨⟨⟨pxs, xs⟩, v6⟩, _, call6, l6, run⟩ := body_bind_legal l5 run
  obtain ⟨st6, e6, _, fresh, _n6, pxs6, rxs⟩ :=
    v_holeP (ps := [px]) (Γ := tele1 B.U8) (D := B.U8L) st5
      ⟨by simp, by simpa using px5⟩ (by rw [n5, n4, n3, n2, n1]; omega) l5 call6
  have px6 := Nat.lt_of_lt_of_le px5 e6.nextLe
  have y6 := (((e2.trans e3).trans e4).trans e5).trans e6
  have read6 := read.mono y6
  have tele6 : VTeles L v6 S_drop g K₀ ([(px, b.byte), (pxs, b.list)]) (tele2 B.U8 B.U8L) :=
    .snoc (.snoc .nil (by simp) px6 read6.byte) (by simpa using fresh) pxs6
      (VRead.wk read6.list (by simp) px6)
  have x6 := e1.trans y6
  obtain ⟨⟨empty, v7⟩, _, call7, l7, run⟩ := body_bind_legal l6 run
  obtain ⟨st7, e7, _n7, rEmpty⟩ := v_pack_bytesP (B := B) st6 read6.array read6.byteMk read6.nil l6 call7
  obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
  simp only [lift] at slice
  cases Result.ok_injective slice
  obtain ⟨⟨cons, v8⟩, _, call8, l8, run⟩ := body_bind_legal l7 run
  have rCons := readTele2 (d₀ := B.U8) (d₁ := B.U8L) read6.cons px6 pxs6 fresh
  have rx6 : VRead L v6 S_drop g K₀ ([px, pxs]) (tele2 B.U8 B.U8L) x (Model.Native.v (k := 2) 0 (by decide)) :=
    VRead.wk (rx.mono e6) fresh pxs6
  obtain ⟨st8, e8, _n8, rItems⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([x, xs]) rfl))
    (argsE := [Model.Native.v (k := 2) 0 (by decide), Model.Native.v (k := 2) 1 (by decide)]) st7 (rCons.mono e7)
    (by simpa [Array.to_slice, Array.make] using! List.Forall₂.cons (rx6.mono e7) (.cons (rxs.mono e7) .nil)) l7 call8
  have z8 := e7.trans e8
  have arr := readTele2 (d₀ := B.U8) (d₁ := B.U8L) read6.array px6 pxs6 fresh
  have mk := readTele2 (d₀ := B.U8) (d₁ := B.U8L) read6.byteMk px6 pxs6 fresh
  obtain ⟨⟨whole, v9⟩, _, call9, l9, run⟩ := body_bind_legal l8 run
  obtain ⟨st9, e9, _n9, rWhole⟩ := v_pack_bytesP (B := B) st8 (arr.mono z8) (mk.mono z8) rItems l8 call9
  have z9 := z8.trans e9
  obtain ⟨⟨tail, v10⟩, _, call10, l10, run⟩ := body_bind_legal l9 run
  obtain ⟨st10, e10, _n10, rTail⟩ := v_pack_bytesP (B := B) st9 (arr.mono z9) (mk.mono z9) (rxs.mono z9) l9 call10
  have z10 := z9.trans e10
  have rf6 := rf.mono (((e3.trans e4).trans e5).trans e6)
  have rn6 := rn.mono ((e4.trans e5).trans e6)
  -- The size branch checks both list equations and returns.
  cases size
  case true =>
    obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
    simp only [lift] at slice
    cases Result.ok_injective slice
    obtain ⟨⟨lhs, v11⟩, _, call11, l11, run⟩ := body_bind_legal l10 run
    obtain ⟨st11, e11, -, left⟩ := v_appP (args := Array.to_slice (Array.make 1#usize ([empty]) rfl))
      (argsE := [pack B (Model.Native.w B.nilU8)]) st10 (rf6.mono z10)
      (by simpa [Array.to_slice, Array.make] using! List.Forall₂.cons (rEmpty.mono ((e8.trans e9).trans e10)) .nil) l10 call11
    obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
    simp only [lift] at slice
    cases Result.ok_injective slice
    obtain ⟨⟨accepted, v12⟩, _, call12, l12, run⟩ := body_bind_legal l11 run
    cases accepted with
    | none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | some _ =>
    have z11 := z10.trans e11
    obtain ⟨_, st12, e12, -, nilCheck⟩ := holds_listCheck (xs := []) (Γ := tele0)
      (T := B.P.N) (lhsE := Expr.app (Model.Native.w fE) (pack B (Model.Native.w B.nilU8))) (rhsE := B.P.Z)
      st11 (st.vworld_mono world (x6.trans z11)) rfl rfl .nil (rn6.mono z11) left
      (rz.mono ((e5.trans e6).trans z11)) l11 call12 rfl
    have z12 := z11.trans e12
    have rf₂ := readTele2 (d₀ := B.U8) (d₁ := B.U8L) rf6 px6 pxs6 fresh
    have rn₂ := readTele2 (d₀ := B.U8) (d₁ := B.U8L) rn6 px6 pxs6 fresh
    obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
    simp only [lift] at slice
    cases Result.ok_injective slice
    obtain ⟨⟨lhs', v13⟩, _, call13, l13, run⟩ := body_bind_legal l12 run
    obtain ⟨st13, e13, -, left'⟩ := v_appP (args := Array.to_slice (Array.make 1#usize ([whole]) rfl))
      (argsE := [pack B (ap₂ (Model.Native.w B.consU8) (Model.Native.v (k := 2) 0 (by decide)) (Model.Native.v (k := 2) 1 (by decide)))])
      st12 (rf₂.mono z12) (by simpa [Array.to_slice, Array.make] using! List.Forall₂.cons (rWhole.mono ((e10.trans e11).trans e12)) .nil) l12 call13
    obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
    simp only [lift] at slice
    cases Result.ok_injective slice
    obtain ⟨⟨len, v14⟩, _, call14, l14, run⟩ := body_bind_legal l13 run
    have z13 := z12.trans e13
    obtain ⟨st14, e14, -, lenRead⟩ := v_appP (args := Array.to_slice (Array.make 1#usize ([tail]) rfl))
      (argsE := [pack B (Model.Native.v (k := 2) 1 (by decide))]) st13 (rf₂.mono z13)
      (by simpa [Array.to_slice, Array.make] using! List.Forall₂.cons (rTail.mono ((e11.trans e12).trans e13)) .nil) l13 call14
    obtain ⟨⟨rhs, v15⟩, _, call15, l15, run⟩ := body_bind_legal l14 run
    have z14 := z13.trans e14
    obtain ⟨st15, e15, -, right⟩ := v_succP st14 (st.vworld_mono world (x6.trans z14)) lenRead l14 call15
    have z15 := z14.trans e15
    obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
    simp only [lift] at slice
    cases Result.ok_injective slice
    obtain ⟨_, _, _, _, consCheck⟩ := holds_listCheck (Γ := tele2 B.U8 B.U8L) (T := B.P.N)
      (lhsE := .app (Model.Native.w fE) (pack B (ap₂ (Model.Native.w B.consU8) (Model.Native.v (k := 2) 0 (by decide)) (Model.Native.v (k := 2) 1 (by decide)))))
      (rhsE := B.P.S (.app (Model.Native.w fE) (pack B (Model.Native.v (k := 2) 1 (by decide)))))
      st15 (st.vworld_mono world (x6.trans z15)) rfl rfl (tele6.mono z15)
      (rn₂.mono z15) (left'.mono (e14.trans e15)) right l15 run rfl
    exact ⟨nilCheck, consCheck⟩

-- Empty-list and successor-index equations.
resume_proof byte_schemas_parts := by
  obtain ⟨⟨⟨pi, i⟩, v11⟩, _, call11, l11, run⟩ := body_bind_legal l10 run
  have next10 : v10.next.val = v.next.val + 2 := by rw [_n10, _n9, _n8, _n7, _n6, n5, n4, n3, n2, n1]
  have px10 := Nat.lt_of_lt_of_le px6 z10.nextLe
  have pxs10 := Nat.lt_of_lt_of_le pxs6 z10.nextLe
  obtain ⟨st11, e11, piEq, _, _, pi11, ri⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀)
      (ps := []) (Γ := .nil) (D := B.P.N) st10 ⟨by simp, by simp⟩ (by rw [next10]; omega) l10 call11
  have neX : pi ≠ px := by rw [piEq]; exact fun h => Nat.lt_irrefl _ (h ▸ px10)
  have neXs : pi ≠ pxs := by rw [piEq]; exact fun h => Nat.lt_irrefl _ (h ▸ pxs10)
  have z11 := z10.trans e11
  have px11 := Nat.lt_of_lt_of_le px6 z11.nextLe
  have pxs11 := Nat.lt_of_lt_of_le pxs6 z11.nextLe
  have one : ∀ p ∈ [pi], p.val < v11.next.val := by simpa using pi11
  have three : [px, pxs, pi].Nodup ∧ ∀ p ∈ [px, pxs, pi], p.val < v11.next.val := by
    have ne : pxs ≠ px := by simpa using fresh
    simp [ne.symm, neX.symm, neXs.symm, px11, pxs11, pi11]
  have iCell := holeCell st10 l10 call11
  have ri3 := readHoleAt (S_drop := S_drop) (g := g) (K₀ := K₀) (Γ := tele3 B.U8 B.U8L B.P.N)
    (j := ⟨2, by simp⟩) iCell three (by simp [placeholderMap, neX, neXs])
  have rn11 := rn6.mono z11
  have rf11 := rf6.mono z11
  have rz11 := rz.mono ((e5.trans e6).trans z11)
  have teleOne : VTeles L v11 S_drop g K₀ ([(pi, nat)]) (tele1 B.P.N) :=
    .snoc .nil (by simp) pi11 rn11
  have teleThree : VTeles L v11 S_drop g K₀ ([(px, b.byte), (pxs, b.list), (pi, nat)]) (tele3 B.U8 B.U8L B.P.N) :=
    .snoc (tele6.mono z11) (by simp [neX, neXs]) pi11
      (readTele2 (d₀ := B.U8) (d₁ := B.U8L) rn11 px11 pxs11 fresh)
  have empty11 := rEmpty.mono (((e8.trans e9).trans e10).trans e11)
  have emp := empty11.wkClosed (ps := [pi]) (tele1 B.P.N) (by simp) one
  have fn1 := rf11.wkClosed (ps := [pi]) (tele1 B.P.N) (by simp) one
  have n1' := rn11.wkClosed (ps := [pi]) (tele1 B.P.N) (by simp) one
  have rz1 := rz11.wkClosed (ps := [pi]) (tele1 B.P.N) (by simp) one
  obtain ⟨_, sl, run⟩ := body_bind_lift_ok run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨lhs, v12⟩, _, call12, l12, run⟩ := body_bind_legal l11 run
  obtain ⟨st12, e12, _, left⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([empty, i]) rfl))
    (argsE := [Model.Native.w (pack B (Model.Native.w B.nilU8)), .var ⟨0, by simp⟩]) st11 fn1
    (by simpa [Array.to_slice, Array.make] using! List.Forall₂.cons emp (.cons ri .nil)) l11 call12
  obtain ⟨_, sl, run⟩ := body_bind_lift_ok run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v13⟩, _, call13, l13, run⟩ := body_bind_legal l12 run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  have x11 := x6.trans z11
  obtain ⟨_, st13, e13, _, _nilCheck⟩ := holds_listCheck (Γ := tele1 B.P.N) (T := B.P.N)
    (lhsE := ap₂ (Model.Native.w fE) (Model.Native.w (pack B (Model.Native.w B.nilU8))) (.var ⟨0, by simp⟩))
    (rhsE := B.P.Z) st12 (st.vworld_mono world (x11.trans e12)) rfl rfl (teleOne.mono e12)
    (n1'.mono e12) left (rz1.mono e12) l12 call13 rfl
  have y13 := e12.trans e13
  obtain ⟨⟨succ, v14⟩, _, call14, l14, run⟩ := body_bind_legal l13 run
  obtain ⟨st14, e14, _, rSucc⟩ := v_succP st13 (st.vworld_mono world (x11.trans y13)) (ri3.mono y13) l13 call14
  have y14 := y13.trans e14
  have fn3 := rf11.wkClosed (ps := [px, pxs, pi]) (tele3 B.U8 B.U8L B.P.N) three.1 three.2
  have nat3 := rn11.wkClosed (ps := [px, pxs, pi]) (tele3 B.U8 B.U8L B.P.N) three.1 three.2
  have whole3 := VRead.wk (D := B.P.N) (rWhole.mono (e10.trans e11)) (by simp [neX, neXs]) pi11
  have tail3 := VRead.wk (D := B.P.N) (rTail.mono e11) (by simp [neX, neXs]) pi11
  obtain ⟨_, sl, run⟩ := body_bind_lift_ok run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨lhs', v15⟩, _, call15, l15, run⟩ := body_bind_legal l14 run
  obtain ⟨st15, e15, _, left'⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([whole, succ]) rfl))
    (argsE := [(pack B (ap₂ (Model.Native.w B.consU8) (.var ⟨0, by simp⟩) (.var ⟨1, by simp⟩))).wk, B.P.S (.var ⟨2, by simp⟩)])
    st14 (fn3.mono y14) (by simpa [Array.to_slice, Array.make] using! List.Forall₂.cons (whole3.mono y14) (.cons (rSucc) .nil)) l14 call15
  have y15 := y14.trans e15
  obtain ⟨_, sl, run⟩ := body_bind_lift_ok run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨rhs', v16⟩, _, call16, l16, run⟩ := body_bind_legal l15 run
  obtain ⟨st16, e16, _, right'⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([tail, i]) rfl))
    (argsE := [(pack B (.var ⟨1, by simp⟩)).wk, .var ⟨2, by simp⟩]) st15 (fn3.mono y15)
    (by simpa [Array.to_slice, Array.make] using! List.Forall₂.cons (tail3.mono y15) (.cons (ri3.mono y15) .nil)) l15 call16
  have y16 := y15.trans e16
  obtain ⟨_, sl, run⟩ := body_bind_lift_ok run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v17⟩, _, call17, _l17, run⟩ := body_bind_legal l16 run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  obtain ⟨_, _st17, _e17, _, _succCheck⟩ := holds_listCheck (Γ := tele3 B.U8 B.U8L B.P.N) (T := B.P.N)
    (lhsE := ap₂ (Model.Native.w fE) (pack B (ap₂ (Model.Native.w B.consU8) (.var ⟨0, by simp⟩) (.var ⟨1, by simp⟩))).wk (B.P.S (.var ⟨2, by simp⟩)))
    (rhsE := ap₂ (Model.Native.w fE) (pack B (.var ⟨1, by simp⟩)).wk (.var ⟨2, by simp⟩))
    st16 (st.vworld_mono world (x11.trans y16)) rfl rfl (teleThree.mono y16)
    (nat3.mono y16) (left'.mono e16) right' l16 call17 rfl

-- Zero index on a cons built from UInt8.ofNat, with the natural input and tail as binders.
finish_proof byte_schemas_parts := by
  have two : [pi, pxs].Nodup ∧ ∀ p ∈ [pi, pxs], p.val < v11.next.val := by simp [neXs, pi11, pxs11]
  have xsCell := z11.cells _ _ (holeCell st5 l5 call6)
  have ri2 := readHoleAt (S_drop := S_drop) (g := g) (K₀ := K₀) (Γ := tele2 B.P.N B.U8L)
    (j := ⟨0, by simp⟩) iCell two (by simp [placeholderMap])
  have rxs2 := readHoleAt (S_drop := S_drop) (g := g) (K₀ := K₀) (Γ := tele2 B.P.N B.U8L)
    (j := ⟨1, by simp⟩) xsCell two (by simp [placeholderMap, neXs.symm])
  have rb11 := read6.mono z11
  have teleTwo : VTeles L v11 S_drop g K₀ ([(pi, nat), (pxs, b.list)]) (tele2 B.P.N B.U8L) :=
    .snoc teleOne (by simp [neXs.symm]) pxs11 (VRead.wk rb11.list (by simp) pi11)
  have y17 := y16.trans _e17
  have ofNat2 := rb11.ofNat.wkClosed (ps := [pi, pxs]) (tele2 B.P.N B.U8L) two.1 two.2
  have cons2 := rb11.cons.wkClosed (ps := [pi, pxs]) (tele2 B.P.N B.U8L) two.1 two.2
  have arr2 := rb11.array.wkClosed (ps := [pi, pxs]) (tele2 B.P.N B.U8L) two.1 two.2
  have mk2 := rb11.byteMk.wkClosed (ps := [pi, pxs]) (tele2 B.P.N B.U8L) two.1 two.2
  have fn2 := rf11.wkClosed (ps := [pi, pxs]) (tele2 B.P.N B.U8L) two.1 two.2
  have nat2 := rn11.wkClosed (ps := [pi, pxs]) (tele2 B.P.N B.U8L) two.1 two.2
  have zero2 := rz11.wkClosed (ps := [pi, pxs]) (tele2 B.P.N B.U8L) two.1 two.2
  obtain ⟨_, sl, run⟩ := body_bind_lift_ok run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨byte, v18⟩, _, call18, l18, run⟩ := body_bind_legal _l17 run
  obtain ⟨st18, e18, _, byteRead⟩ := v_appP (args := Array.to_slice (Array.make 1#usize ([i]) rfl))
    (argsE := [.var ⟨0, by simp⟩]) _st17 (ofNat2.mono y17)
    (by simpa [Array.to_slice, Array.make] using! List.Forall₂.cons (ri2.mono y17) .nil) _l17 call18
  have y18 := y17.trans e18
  obtain ⟨_, sl, run⟩ := body_bind_lift_ok run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨items, v19⟩, _, call19, l19, run⟩ := body_bind_legal l18 run
  obtain ⟨st19, e19, _, itemsRead⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([byte, xs]) rfl))
    (argsE := [.app (Model.Native.w B.u8OfNat) (.var ⟨0, by simp⟩), .var ⟨1, by simp⟩])
    st18 (cons2.mono y18) (by simpa [Array.to_slice, Array.make] using! List.Forall₂.cons byteRead (.cons (rxs2.mono y18) .nil)) l18 call19
  have y19 := y18.trans e19
  obtain ⟨⟨literal, v20⟩, _, call20, l20, run⟩ := body_bind_legal l19 run
  obtain ⟨st20, e20, _, literalRead⟩ := v_pack_bytesP (B := B) st19 (arr2.mono y19)
    (mk2.mono y19) itemsRead l19 call20
  have y20 := y19.trans e20
  obtain ⟨_, sl, run⟩ := body_bind_lift_ok run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨lhs0, v21⟩, _, call21, l21, run⟩ := body_bind_legal l20 run
  obtain ⟨st21, e21, _, left0⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([literal, zero]) rfl))
    (argsE := [pack B (ap₂ (Model.Native.w B.consU8)
      (.app (Model.Native.w B.u8OfNat) (.var ⟨0, by simp⟩)) (.var ⟨1, by simp⟩)), B.P.Z])
    st20 (fn2.mono y20) (by simpa [Array.to_slice, Array.make] using! List.Forall₂.cons literalRead (.cons (zero2.mono y20) .nil)) l20 call21
  have y21 := y20.trans e21
  obtain ⟨⟨modulus, v22⟩, _, call22, l22, run⟩ := body_bind_legal l21 run
  obtain ⟨st22, e22, _, divisor⟩ := v_litP (ps := [pi, pxs]) (Γ := tele2 B.P.N B.U8L)
    st21 (st.vworld_mono world (x11.trans y21))
    ⟨two.1, fun p hp => Nat.lt_of_lt_of_le (two.2 p hp) y21.nextLe⟩ l21 call22
  have y22 := y21.trans e22
  obtain ⟨m, hm, run⟩ := body_bind_lift_ok run
  cases m with
  | none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | some modId =>
  obtain ⟨mf, mk, mh⟩ := _modHead rfl modId hm
  obtain ⟨⟨rhs0, v23⟩, _, call23, l23, run⟩ := body_bind_legal l22 run
  obtain ⟨st23, e23, _, right0⟩ := v_app2P st22 (cfootprint_of_vext mf (x11.trans y22))
    mk mh (ri2.mono y22) divisor l22 call23
  have y23 := y22.trans e23
  obtain ⟨_, sl, run⟩ := body_bind_lift_ok run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨_, _, _, _, zeroCheck⟩ := holds_listCheck (Γ := tele2 B.P.N B.U8L) (T := B.P.N)
    (lhsE := ap₂ (Model.Native.w fE) (pack B (ap₂ (Model.Native.w B.consU8)
      (.app (Model.Native.w B.u8OfNat) (.var ⟨0, by simp⟩)) (.var ⟨1, by simp⟩))) B.P.Z)
    (rhsE := ap₂ (Model.Native.w modOp) (.var ⟨0, by simp⟩) (B.P.L 256))
    st23 (st.vworld_mono world (x11.trans y23)) rfl rfl (teleTwo.mono y23)
    (nat2.mono y23) (left0.mono (e22.trans e23)) right0 l23 run rfl
  refine ⟨?_, ?_, zeroCheck⟩
  · simpa [pack, Model.Native.w, Expr.wkClosed, Expr.rename_rename] using! _nilCheck
  · simpa [pack, ap₂, Model.Native.w, Expr.wkClosed, Expr.wk, Expr.wkFrom, Expr.rename_rename] using! _succCheck

/-- A successful byte verifier run supplies the equations for the selected operation. -/
theorem verifier_byte_schemas_soundP {size : Bool} {modOp : Expr L.ζ 0 0} {k : nbe.Known} {closure : native.Closure} {n : U32}
    {fE : Expr L.ζ 0 0} {Bl : Option (Bools L.E)}
    (st : VState G Δ v) (world : VWorld v S_drop g K₀ L B.P Bl)
    (slots : ByteSlots v S_drop g K₀ L B k)
    (foot : CFootprint (maskedNatFree v S_drop) g K₀ n) (kept : S_drop n = false)
    (head : DenotesHead L n 0 fE) (next : v.next.val + 3 < 2 ^ 32)
    (modHead : size = false → ∀ m, native.Closure.get closure (toStr "Nat.mod") = .ok (some m) →
      CFootprint (maskedNatFree v S_drop) g K₀ m ∧ S_drop m = false ∧ DenotesHead L m 0 modOp)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.byte_schemas v k n closure size
           body.eval body.entry q = .ok ((some (), w), rest)) :
    (if size then SizeChecks B fE else GetChecks B fE modOp) :=
  byte_schemas_parts st world slots foot kept head next modHead legal run

end Layered.Stateful.Native
