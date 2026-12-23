import Layered.Check.BaseLen
import Layered.Terms.Substitute

/-! Substitution only appends to the term arenas of the caller's fork. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

local notation "SI" => scope_backend.Storage.Insts.Leap_kernelScope_storeStore

private def growthStoreContract (L : verified_arena.Arena level_ast.Univ) (args : List RawTerm) :
    ScopeStoreContract SI :=
  let C := storeContract L args
  { C with
    extendsSt := fun a b => C.extendsSt a b ∧ StorageGrowth a b
    ext_refl := fun s => ⟨C.ext_refl s, .refl _⟩
    ext_trans := fun ab bc => ⟨C.ext_trans ab.1 bc.1, ab.2.trans bc.2⟩
    denotes_mono := fun ab => C.denotes_mono ab.1
    args_mono := fun ab => C.args_mono ab.1
    intern_spec := by
      intro a sh o b inv call prov
      obtain ⟨inv', ext, den⟩ := C.intern_spec inv call prov
      exact ⟨inv', ⟨ext, storage_intern_growth call⟩, den⟩
    saveBlock_spec := by
      intro a e d r b t inv he hr call
      obtain ⟨inv', ext⟩ := C.saveBlock_spec inv he hr call
      refine ⟨inv', ext, ?_⟩
      change scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block a e d r = Result.ok b at call
      unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _, rfl⟩
    saveSubst_spec := by
      intro a e v d r b te tv inv he hv hr call
      obtain ⟨inv', ext⟩ := C.saveSubst_spec inv he hv hr call
      refine ⟨inv', ext, ?_⟩
      change scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst a e v d r = Result.ok b at call
      unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _, rfl⟩
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _, rfl⟩ }

private theorem single_growth {L : verified_arena.Arena level_ast.Univ} {a b : scope_backend.Storage}
    {e v depth : U32} {o : Option U32} {te tv : RawTerm}
    (hok : StoreOK L a) (he : RawTermDenotes (termCell a) e te)
    (hv : RawTermDenotes (termCell a) v tv)
    (call : scope_backend.Storage.single a e v depth = Result.ok (o, b)) :
    StorageGrowth a b := by
  obtain ⟨args, hargs⟩ := values_args hok.values
  have result := scope_engine_subst_sound (growthStoreContract L args) v a e depth o b call
    te tv ⟨hok, hargs⟩ he hv
  exact result.2.1.2

/-- The two substitutions used by the literal verifier preserve the private fork. -/
theorem terms_subst_priv_ext {t₀ t t' : term.Terms} {e v r : U32}
    {te tv : RawTerm} (ext : TermsPrivExt t₀ t)
    (he : RawTermDenotes (termCell t.scope) e te)
    (hv : RawTermDenotes (termCell t.scope) v tv)
    (call : term.Terms.subst t e v = Result.ok (r, t')) :
    TermsPrivExt t₀ t' ∧ t'.u = t.u ∧ r.val < termLen t'.scope := by
  obtain ⟨scope, ok, frame, raw⟩ := terms_subst_ok ext.1 he hv call
  have u := ScopeOnly.u scope
  refine ⟨ext.scope_step ok u scope frame ?_, u, rawTermDenotes_lt ok.terms.store raw⟩
  unfold term.Terms.subst term.Terms.subst_at term.scope_adapter.single at call
  obtain ⟨⟨_, _⟩, sub, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨single_growth ext.1 he hv sub, scope_single_base_len sub⟩

private theorem set_arguments_growth {a b : scope_backend.Storage} {vs : alloc.vec.Vec U32}
    (h : scope_backend.Storage.set_arguments a vs = Result.ok b) : StorageGrowth a b := by
  unfold scope_backend.Storage.set_arguments at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
    exact .refl _
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _, rfl⟩

private theorem many_growth {L : verified_arena.Arena level_ast.Univ} {a b : scope_backend.Storage}
    {e : U32} {vs : alloc.vec.Vec U32} {o : Option U32} {te : RawTerm} {args : List RawTerm}
    (hok : StoreOK L a) (he : RawTermDenotes (termCell a) e te)
    (hv : List.Forall₂ (RawTermDenotes (termCell a)) vs.val args)
    (call : scope_backend.Storage.many a e vs = Result.ok (o, b)) :
    StorageGrowth a b := by
  unfold scope_backend.Storage.many at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call
    exact .refl _
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call
    exact .refl _
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨v, atIndex, call⟩ := bind_eq_ok call
    obtain ⟨raw, den⟩ := forall2_mem_left hv v (List.mem_of_getElem? (Layered.Nbe.vec_index atIndex))
    exact single_growth hok he den call
  · obtain ⟨a', setArgs, call⟩ := bind_eq_ok call
    obtain ⟨hok', hframes, hvalues⟩ := set_arguments_ok hok (forall2_mem_left hv) setArgs
    have hargs : List.Forall₂ (RawTermDenotes (termCell a')) a'.values.val args := by
      rw [hvalues]
      exact hv.imp (fun _ _ h => h.mono hframes.cells)
    have result := scope_engine_block_sound (growthStoreContract L args) a' e 0#u32 o b call te
      ⟨hok', hargs⟩ (he.mono hframes.cells)
    exact (set_arguments_growth setArgs).trans result.2.1.2

theorem terms_subst_many_growth {a b : term.Terms} {e i : U32} {vs : Slice U32}
    {te : RawTerm} {args : List RawTerm} (hok : StoreOK a.u.levels a.scope)
    (he : RawTermDenotes (termCell a.scope) e te)
    (hv : List.Forall₂ (RawTermDenotes (termCell a.scope)) vs.val args)
    (call : term.Terms.subst_many a e vs = Result.ok (i, b)) :
    StorageGrowth a.scope b.scope := by
  unfold term.Terms.subst_many term.scope_adapter.many at call
  dsimp only at call
  split at call
  · obtain ⟨v, atIndex, call⟩ := bind_eq_ok call
    obtain ⟨tv, den⟩ := forall2_mem_left hv v (List.mem_of_getElem? (slice_index_val atIndex))
    unfold term.scope_adapter.single at call
    obtain ⟨⟨_, _⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact single_growth hok he den sub
  · obtain ⟨v, toVec, call⟩ := bind_eq_ok call
    have cells := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 vs (fun _ _ => rfl)
    rw [toVec, WP.spec_ok] at cells
    obtain ⟨⟨_, _⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact many_growth hok he (by rw [cells] at hv; exact hv) sub

end Layered.Check
