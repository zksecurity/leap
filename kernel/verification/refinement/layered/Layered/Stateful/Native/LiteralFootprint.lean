import Layered.Stateful.Native.LiteralDependencies

/-! Native literal dependencies are reached by definition walks from
literal spellings. The size verifier has no dependency reads. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Terms Layered.Check

namespace Layered.Stateful.Native

variable {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {k kw : nbe.Known}
  {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
  {n : U32} {text : Str} {closure : native.Closure} {deps : Slice native.Op}
  {o : Option InputId} {q rest : Cursor pureSignature}

/-- Each lookup in a selected dependency closure has a definition walk
from one of the checked roots, including the non-arithmetic helpers. -/
theorem literal_closure_footprint
    (phys : VerifyPhysOK t ev ctx k) (ext : KnownExtends k kw)
    (sub : WorldSubClosed (maskWorld (natFreeWorld t ev kw) S) (natFreeWorld t ev kw) S)
    (agree : WorldAgreesC (maskWorld (natFreeWorld t ev kw) S) g K (withTerms L t))
    (bytes : ByteArrayKnownClean (maskWorld (natFreeWorld t ev kw) S) S)
    (strings : text = toStr "String.ofList" → StringKnownClean (maskWorld (natFreeWorld t ev kw) S) S)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (selected : LiteralVerifierSelection t ev k n text (some closure) deps q rest)
    (nonempty : deps.val ≠ []) :
    ∀ depName m, closure.get depName = .ok (some m) →
      S m = false ∧ CFootprint (maskWorld (natFreeWorld t ev kw) S) g K m ∧
      ∃ s, native.spelling ev m = .ok s ∧ StdModel.strOfString s = .ok depName := by
  intro depName m read
  obtain ⟨rows, envOK⟩ := phys.envOK
  have safe := selected_literal_rows phys.storeOK phys.levelsWF envOK legal selected
  let W := maskWorld (natFreeWorld t ev kw) S
  have atRoot {i : U32} (used : some i ∈ literalSlots k text) (kept : S i = false) :
      ∀ d, W.decl i = some d → d.Safe := by
    obtain ⟨j, raw, eq, found, flags⟩ := safe _ used
    obtain rfl := Option.some.inj eq
    have row : W.decl i = some (declInfoOf raw) :=
      (sub.decl_clean _ kept).trans (natFreeWorld_decl_of_lookup envOK found)
    intro d hd
    cases Option.some.inj (row.symm.trans hd)
    exact flags
  have bound : ∀ i d val hints, (natFreeWorld t ev kw).decl i = some d →
      d.kind = .Definition val hints → val.val < termLen t.scope :=
    fun i d val hints hd hk => (declsTermsIn_of_envOK phys.storeOK envOK i d hd).2.1 val hints hk
  have wf := phys.storeOK.terms.store
  rcases selected with ⟨rfl, sn, ch, mid, roots, cn, pkg, rootsEq, run, _⟩ |
    ⟨_, _, _, _, _, empty⟩ | ⟨_, ofNat, mid, hOfNat, pkg, run, _⟩
  · obtain ⟨_, cut⟩ := body_prefix _ _ pkg
    have src := native_Closure_roots_srcP wf.packed.base wf.extra.base envOK.declsFlat
      phys.nameKeysFlat (allReplies_suffix (cut ▸ legal)) run
    obtain ⟨⟨root, mem, walk⟩, printed⟩ :=
      closure_roots_read phys.storeOK phys.declsMap bound src depName m read
    have source : S root = false ∧ CFootprint W g K root ∧ some root ∈ literalSlots k (toStr "String.ofList") := by
      rw [rootsEq] at mem
      rcases List.mem_cons.mp mem with rfl | tail
      · have key := ext.string_of_list _ sn
        exact ⟨(strings rfl).2.1 _ key,
          .ofSpelling ⟨`String.ofList, by decide, agree.knownMatch.string_of_list.symm.trans key⟩,
          by simp [literalSlots, sn]⟩
      · obtain rfl := List.mem_singleton.mp tail
        have key := ext.char_of_nat _ cn
        exact ⟨(strings rfl).2.2.2.1 _ key,
          .ofSpelling ⟨`Char.ofNat, by decide, agree.knownMatch.char_of_nat.symm.trans key⟩,
          by simp [literalSlots, cn]⟩
    obtain ⟨kept, foot, used⟩ := source
    obtain ⟨km, fm, _⟩ := defWalk_safe_footprint sub kept foot (atRoot used kept) agree walk
    exact ⟨km, fm, printed⟩
  · exact False.elim (nonempty empty)
  · obtain ⟨_, cut⟩ := body_prefix _ _ pkg
    have src := native_Closure_of_srcP wf.packed.base wf.extra.base envOK.declsFlat
      phys.nameKeysFlat (allReplies_suffix (cut ▸ legal)) run
    have key := ext.uint8_of_nat _ hOfNat
    have kept := bytes.2.2.2.2.1 _ key
    have foot : CFootprint W g K ofNat :=
      .ofSpelling ⟨`UInt8.ofNat, by decide, agree.knownMatch.uint8_of_nat.symm.trans key⟩
    have used : some ofNat ∈ literalSlots k text := by unfold literalSlots; split <;> simp [hOfNat]
    obtain ⟨_, km, fm, _, printed⟩ := closure_of_in_footprint phys.storeOK phys.declsMap bound
      sub kept foot (atRoot used kept) agree src depName m read
    exact ⟨km, fm, printed⟩

/-- The lookup is in the actual selected closure. Its handle is kept and
has the requested arithmetic spelling in the verifier environment. -/
theorem literal_dependency_footprint
    (phys : VerifyPhysOK t ev ctx k) (ext : KnownExtends k kw)
    (sub : WorldSubClosed (maskWorld (natFreeWorld t ev kw) S) (natFreeWorld t ev kw) S)
    (agree : WorldAgreesC (maskWorld (natFreeWorld t ev kw) S) g K (withTerms L t))
    (bytes : ByteArrayKnownClean (maskWorld (natFreeWorld t ev kw) S) S)
    (strings : text = toStr "String.ofList" → StringKnownClean (maskWorld (natFreeWorld t ev kw) S) S)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (selected : LiteralVerifierSelection t ev k n text (some closure) deps q rest)
    (receipts : DependencyReceipts t ev ctx closure deps.val) :
    ∀ dep ∈ deps.val, ∃ depName m, dep.spelling = .ok depName ∧ closure.get depName = .ok (some m) ∧
      NativeMatch t ev ctx m ∧ opOfSpelling ev m dep ∧ S m = false ∧
      CFootprint (maskWorld (natFreeWorld t ev kw) S) g K m := by
  intro dep member
  obtain ⟨depName, m, spell, read, receipt⟩ := receipts dep member
  obtain ⟨kept, foot, s, found, deref⟩ :=
    literal_closure_footprint phys ext sub agree bytes strings legal selected
      (List.ne_nil_of_mem member) depName m read
  have op := op_of_spelling dep spell
  have eq := verifier_spelling deref op (by intro h; cases h)
  exact ⟨depName, m, spell, read, receipt, ⟨s, found, eq ▸ op⟩, kept, foot⟩

end Layered.Stateful.Native
