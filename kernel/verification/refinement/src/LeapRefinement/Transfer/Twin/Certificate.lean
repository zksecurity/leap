module

public import LeapRefinement.Transfer.Twin.Env

/-! Replay of the raw name check and the insertion gate on a legal reply cursor. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms

namespace Leap.Host.Transfer

theorem vlean.cert.is_canonical_vlean_sound_src {ev : env.Environment} {n : U32} {accepted : Bool}
    {own : Option InputId} (keyBase : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureClosures own) q)
    (h : let b := Twin.Body.Kernel.vlean.cert.is_canonical_vlean_sound ev n
         b.eval b.entry q = ok (accepted, rest)) :
    vlean.cert.is_canonical_vlean_sound ev n = ok accepted := by
  dsimp only at h
  rw [Twin.Body.Kernel.vlean.cert.is_canonical_vlean_sound.eq_body,
    Twin.Body.Kernel.vlean.cert.is_canonical_two_part.eq_body] at h
  unfold vlean.cert.is_canonical_vlean_sound vlean.cert.is_canonical_two_part
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨keys, hk, h⟩ := body_bind_lift_ok h
  obtain ⟨size, hs, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok, hk, bind_ok, hs, bind_ok]
  by_cases out : i ≥ size
  · replace h := (body_dite_pos out).symm.trans h
    rw [ite_eq_left out]
    exact (body_lift_ok h).1
  replace h := (body_dite_neg out).symm.trans h
  simp only [out, ↓reduceIte]
  obtain ⟨key, mid, step, h⟩ := body_bind_ok h
  rw [env.Environment.name_key_src keyBase legal step, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ step
  cases key with
  | Root | Num => exact (body_lift_ok h).1
  | Str p suffix =>
    obtain ⟨_, hu, h⟩ := body_bind_lift_ok h
    obtain ⟨bad, hb, h⟩ := body_bind_lift_ok h
    dsimp only
    rw [hu, bind_ok, hb, bind_ok]
    cases bad
    case true =>
      replace h := (body_dite_pos rfl).symm.trans h
      exact (body_lift_ok h).1
    obtain ⟨j, hj, h⟩ := body_bind_lift_ok h
    obtain ⟨ks, hks, h⟩ := body_bind_lift_ok h
    obtain ⟨len, hl, h⟩ := body_bind_lift_ok h
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hj, bind_ok, bind_ok, hs, bind_ok]
    have eq : keys = ks := Result.ok_injective (hk.symm.trans hks)
    subst ks
    have eqLen : size = len := Result.ok_injective (hs.symm.trans hl)
    subst len
    by_cases beyond : j ≥ size
    · replace h := (body_dite_pos beyond).symm.trans h
      rw [ite_eq_left beyond]
      exact (body_lift_ok h).1
    replace h := (body_dite_neg beyond).symm.trans h
    simp only [beyond, ↓reduceIte]
    obtain ⟨_, _, inner, tail⟩ := body_bind_ok h
    rw [env.Environment.name_key_src keyBase (allReplies_suffix (pre ▸ legal)) inner, bind_ok]
    exact (body_lift_ok tail).1

/-- The gate can read the two name keys, including on an unsuccessful insertion.
A refusal returns the original receiver and skips the environment update. -/
theorem insertion_gate {s : parse.Input} {row : alloc.sync.Arc env.Decl} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {out : Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)}
    (keyBase : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (h : let b : Body pureSignature (Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)) :=
      if _ : s.vlean_enabled = true then Body.lift (ok (.inl ()))
      else (Body.lift (lift row.deref)).bind fun d =>
        (Twin.Body.Kernel.vlean.cert.is_canonical_vlean_sound s.env d.name).bind fun disabled =>
          Body.lift (if disabled then do
            let e ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr "VLean.sound is disabled")
            ok (.inr (.Err e, s))
          else ok (.inl ()))
      b.eval b.entry q = ok (out, rest)) :
    (show Result (Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)) from if s.vlean_enabled then ok (.inl ())
     else do
       let d ← lift row.deref
       let disabled ← vlean.cert.is_canonical_vlean_sound s.env d.name
       if disabled then
         let e ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
           (toStr "VLean.sound is disabled")
         ok (.inr (.Err e, s))
       else ok (.inl ())) = ok out := by
  dsimp only at h
  by_cases enabled : s.vlean_enabled = true
  · rw [ite_eq_left enabled]
    exact (body_lift_ok ((body_dite_pos enabled).symm.trans h)).1
  replace h := (body_dite_neg enabled).symm.trans h
  obtain ⟨d, deref, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, test, h⟩ := body_bind_ok h
  rw [ite_eq_right enabled, deref, bind_ok, vlean.cert.is_canonical_vlean_sound_src keyBase legal test, bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer
