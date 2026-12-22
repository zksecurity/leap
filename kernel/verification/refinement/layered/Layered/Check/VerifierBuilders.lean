import Layered.Check.TermsPrivExt
import Layered.Terms.Builders

/-! Physical readings of native verifier builders in the term store their call returns. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

structure BuiltTerm (before after : term.Terms) (e : U32) (raw : RawTerm) : Prop where
  growth : TermsPrivExt before after
  reads : RawTermDenotes (termCell after.scope) e raw
  u : after.u = before.u

theorem BuiltTerm.bound {a b : term.Terms} {e : U32} {raw : RawTerm} (h : BuiltTerm a b e raw) :
    e.val < termLen b.scope := rawTermDenotes_lt h.growth.1.terms.store h.reads

theorem BuiltTerm.before {a b c : term.Terms} {e : U32} {raw : RawTerm}
    (built : BuiltTerm b c e raw) (ab : TermsPrivExt a b) (u : b.u = a.u) : BuiltTerm a c e raw :=
  ⟨ab.trans built.growth, built.reads, built.u.trans u⟩

theorem built_node {a b : term.Terms} {nd : expr_ast.Node} {e : U32} {raw : RawTerm}
    (base : TermsPrivExt a a) (call : term.Terms.node a nd = Result.ok (e, b))
    (reads : RawOfNode (termCell a.scope) nd raw) : BuiltTerm a b e raw := by
  obtain ⟨growth, -⟩ := terms_node_priv_ext base call reads
  have hn := node_raw base.1.terms.store reads call
  exact ⟨growth, hn.2.2.2, hn.2.2.1⟩

theorem built_constant {a b : term.Terms} {n i : U32} {us : Slice U32}
    (base : TermsPrivExt a a) (call : term.Terms.constant a n us = Result.ok (i, b)) :
    BuiltTerm a b i (.const n us.val) := by
  unfold term.Terms.constant at call
  obtain ⟨args, array, node⟩ := bind_eq_ok call
  rw [← universe_args_toList array]
  exact built_node base node rfl

theorem verifier_c_term {v w : native.Verifier} {n i : U32} (base : TermsPrivExt v.en.t v.en.t)
    (call : native.Verifier.c v n = Result.ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.const n ([] : List _)) := by
  unfold native.Verifier.c at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨handle, t⟩, build, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, built_constant base build⟩

theorem verifier_hole_term {v w : native.Verifier} {p i : U32} (base : TermsPrivExt v.en.t v.en.t)
    (call : native.Verifier.hole v = Result.ok ((p, i), w)) :
    p = v.next ∧ w = {v with en := {v.en with t := w.en.t}, next := U32.wrapping_add p 1#u32} ∧
    BuiltTerm v.en.t w.en.t i (.free p) := by
  unfold native.Verifier.hole at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨handle, t⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl, built_node base node rfl⟩

theorem verifier_lit_term {v w : native.Verifier} {k i : U32} (base : TermsPrivExt v.en.t v.en.t)
    (call : native.Verifier.lit v k = Result.ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.natLit k.val) := by
  unfold native.Verifier.lit at call
  simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from, lift, bind_ok] at call
  obtain ⟨⟨handle, t⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, built_node base node rfl⟩

theorem verifier_prop_term {v w : native.Verifier} {i : U32} (base : TermsPrivExt v.en.t v.en.t)
    (call : native.Verifier.prop v = Result.ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.sort 0#u32) := by
  unfold native.Verifier.prop at call
  obtain ⟨⟨handle, t⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, built_node base node rfl⟩

private theorem inputs_bounded {t : term.Terms} {xs : List U32} {rs : List RawTerm}
    (wf : TermStoreWF t.scope)
    (args : List.Forall₂ (RawTermDenotes (termCell t.scope)) xs rs) :
    ∀ x ∈ xs, x.val < termLen t.scope := by
  induction args with
  | nil => simp
  | cons hd _ ih =>
    intro x member
    rcases List.mem_cons.mp member with rfl | tail
    · exact rawTermDenotes_lt wf hd
    · exact ih _ tail

theorem verifier_app_term {v w : native.Verifier} {f i : U32} {args : Slice U32}
    {head : RawTerm} {operands : List RawTerm} (base : TermsPrivExt v.en.t v.en.t)
    (hhead : RawTermDenotes (termCell v.en.t.scope) f head)
    (hargs : List.Forall₂ (RawTermDenotes (termCell v.en.t.scope)) args.val operands)
    (call : native.Verifier.app v f args = Result.ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧
    BuiltTerm v.en.t w.en.t i (operands.foldl .app head) := by
  unfold native.Verifier.app at call
  obtain ⟨⟨handle, t⟩, build, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨growth, -⟩ := terms_apps_priv_ext base (rawTermDenotes_lt base.1.terms.store hhead)
    (inputs_bounded base.1.terms.store hargs) build
  have hn := apps_raw base.1.terms.store hhead hargs build
  exact ⟨rfl, growth, hn.2.2.2, hn.2.2.1⟩

theorem verifier_c1_term {v w : native.Verifier} {n i : U32} {k : Usize}
    (base : TermsPrivExt v.en.t v.en.t) (call : native.Verifier.c1 v n k = Result.ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧
    BuiltTerm v.en.t w.en.t i (.const n (List.replicate k.val v.one)) := by
  unfold native.Verifier.c1 at call
  obtain ⟨vec, copied, call⟩ := bind_eq_ok call
  have copies := alloc.vec.from_elem_spec core.clone.CloneU32 v.one k rfl
  rw [copied, WP.spec_ok] at copies
  obtain ⟨⟨handle, t⟩, build, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, by simpa only [alloc.vec.Vec.deref, Slice.from_val, copies.1] using built_constant base build⟩

theorem verifier_bool_lit_term {v w : native.Verifier} {bit : Bool} {i : U32}
    (base : TermsPrivExt v.en.t v.en.t) (call : native.Verifier.bool_lit v bit = Result.ok (some i, w)) :
    ∃ b no yes, v.boolean = some (b, no, yes) ∧ w = {v with en := {v.en with t := w.en.t}} ∧
      BuiltTerm v.en.t w.en.t i (.const (if bit then yes else no) ([] : List _)) := by
  unfold native.Verifier.bool_lit at call
  cases found : v.boolean with
  | none => simp [found] at call
  | some triple =>
    obtain ⟨b, no, yes⟩ := triple
    simp only [found] at call
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] at call ⊢
    all_goals
      obtain ⟨⟨h, u⟩, build, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨b, no, yes, rfl, by simpa only [found] using verifier_c_term base build⟩

theorem verifier_arrow_term {v w : native.Verifier} {dom body i : U32} {rd rb : RawTerm}
    (base : TermsPrivExt v.en.t v.en.t) (domain : RawTermDenotes (termCell v.en.t.scope) dom rd)
    (term : RawTermDenotes (termCell v.en.t.scope) body rb)
    (call : native.Verifier.arrow v dom body = Result.ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.pi rd rb) := by
  unfold native.Verifier.arrow at call
  obtain ⟨⟨j, t⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, built_node base node ⟨rd, rb, rfl, domain, term⟩⟩

theorem verifier_konst_term {v w : native.Verifier} {dom body i : U32} {rd rb : RawTerm}
    (base : TermsPrivExt v.en.t v.en.t) (domain : RawTermDenotes (termCell v.en.t.scope) dom rd)
    (term : RawTermDenotes (termCell v.en.t.scope) body rb)
    (call : native.Verifier.konst v dom body = Result.ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.lam rd rb) := by
  unfold native.Verifier.konst at call
  obtain ⟨⟨j, t⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, built_node base node ⟨rd, rb, rfl, domain, term⟩⟩

private theorem verifier_abstract_body {t out : term.Terms} {body p j : U32} {rb : RawTerm}
    (base : TermsPrivExt t t) (term : RawTermDenotes (termCell t.scope) body rb)
    (call : Kernel.term.Terms.abstract_free t body p 0#u32 = Result.ok (j, out)) : BuiltTerm t out j (rb.close p 0) := by
  have hn := abstract_free_ok base.1 call
  obtain ⟨growth, -⟩ := terms_abstract_free_priv_ext base (rawTermDenotes_lt base.1.terms.store term) call
  exact ⟨growth, hn.2.2.2 _ term, hn.2.2.1⟩

theorem verifier_pi_term {v w : native.Verifier} {p dom body i : U32} {rd rb : RawTerm}
    (base : TermsPrivExt v.en.t v.en.t) (domain : RawTermDenotes (termCell v.en.t.scope) dom rd)
    (term : RawTermDenotes (termCell v.en.t.scope) body rb)
    (call : native.Verifier.pi v p dom body = Result.ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.pi rd (rb.close p 0)) := by
  unfold native.Verifier.pi at call
  obtain ⟨⟨j, t⟩, ab, call⟩ := bind_eq_ok call
  obtain ⟨⟨i', t'⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have closed := verifier_abstract_body base term ab
  have post := built_node (TermsPrivExt.of_base closed.growth.1 closed.growth.2.1 closed.growth.2.2.1)
    (raw := .pi rd (rb.close p 0)) node ⟨rd, _, rfl, domain.mono closed.growth.nodesExt.cells, closed.reads⟩
  exact ⟨rfl, post.before closed.growth closed.u⟩

theorem verifier_lam_term {v w : native.Verifier} {p dom body i : U32} {rd rb : RawTerm}
    (base : TermsPrivExt v.en.t v.en.t) (domain : RawTermDenotes (termCell v.en.t.scope) dom rd)
    (term : RawTermDenotes (termCell v.en.t.scope) body rb)
    (call : native.Verifier.lam v p dom body = Result.ok (i, w)) :
    w = {v with en := {v.en with t := w.en.t}} ∧ BuiltTerm v.en.t w.en.t i (.lam rd (rb.close p 0)) := by
  unfold native.Verifier.lam at call
  obtain ⟨⟨j, t⟩, ab, call⟩ := bind_eq_ok call
  obtain ⟨⟨i', t'⟩, node, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have closed := verifier_abstract_body base term ab
  have post := built_node (TermsPrivExt.of_base closed.growth.1 closed.growth.2.1 closed.growth.2.2.1)
    (raw := .lam rd (rb.close p 0)) node ⟨rd, _, rfl, domain.mono closed.growth.nodesExt.cells, closed.reads⟩
  exact ⟨rfl, post.before closed.growth closed.u⟩

end Layered.Check
