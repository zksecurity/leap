import Layered.Check.NdjsonBuilders
import Layered.Check.QuotientDeclareSound

/-!
# NDJSON Declaration Records (`parse.rs:464-484`, `quotient.rs:9-15`)

`base_decl` builds a declaration record's declaration from its name, universe parameter and type
indices. A quotient record is `base_decl` with a quotient kind followed by `quotient::declare`, the
typed path's function, so `quotient_declare_sound` applies to it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- `Input::base_decl` (`parse.rs:464-484`) builds a total, non-partial declaration of the given kind
with no identity, whose type is the expression the record's type index names, whose name is the
constant the record's name index names, and whose universe parameters are distinct. -/
theorem base_decl_ok {inp : parse.Input} {v : json.Value} {kind : env.Kind} {d : env.Decl}
    (h : parse.Input.base_decl inp v kind = ok (.Ok d)) :
    d.kind = kind ∧ d.«partial» = false ∧ d.identity = none ∧
      (∃ w, parse.Input.expr inp w = ok (.Ok d.ty)) ∧ (∃ w, parse.Input.constant_name inp w = ok (.Ok d.name)) ∧
      parse.has_duplicates (alloc.vec.Vec.deref d.params) = ok false := by
  unfold parse.Input.base_decl at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok v1 =>
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases Result.ok_injective h
    | Ok val =>
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
      · rename_i hbf
        have hb0 : parse.has_duplicates (alloc.vec.Vec.deref val) = ok false := by
          cases b
          · exact hb
          · exact absurd rfl hbf
        obtain ⟨r2, -, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ => cases Result.ok_injective h
        | Ok v2 =>
          obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
          cases r3 with
          | Err _ => cases Result.ok_injective h
          | Ok val1 =>
            obtain ⟨r4, -, h⟩ := bind_eq_ok h
            cases r4 with
            | Err _ => cases Result.ok_injective h
            | Ok v3 =>
              obtain ⟨r5, hr5, h⟩ := bind_eq_ok h
              cases r5 with
              | Err _ => cases Result.ok_injective h
              | Ok val2 =>
                obtain ⟨o, -, h⟩ := bind_eq_ok h
                obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
                cases s1 with
                | inl u =>
                  cases Result.ok_injective h
                  exact ⟨rfl, rfl, rfl, ⟨v3, hr5⟩, ⟨v2, hr3⟩, hb0⟩
                | inr r6 =>
                  have : ∃ e, r6 = .Err e := by
                    split at hs1
                    · cases Result.ok_injective hs1
                    · obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
                      obtain ⟨r7, -, hs1⟩ := bind_eq_ok hs1
                      cases r7 with
                      | Ok _ => cases Result.ok_injective hs1
                      | Err _ =>
                        obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
                        cases Result.ok_injective hs1
                        exact ⟨e1, rfl⟩
                  obtain ⟨e, rfl⟩ := this
                  cases Result.ok_injective h

#print axioms base_decl_ok

/-- `quotient::add` (`quotient.rs:9-15`) reads the quotient kind and declares the record's declaration,
built by `base_decl` with that kind, with `quotient::declare`. -/
theorem quotient_add_frame {inp inp' : parse.Input} {v : json.Value}
    (h : quotient.add inp v = ok (.Ok (), inp')) :
    ∃ (kind : Str) (s : String) (d : env.Decl),
      core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str kind = ok s ∧
      parse.Input.base_decl inp v (.Quot s) = ok (.Ok d) ∧ quotient.declare inp d kind = ok (.Ok (), inp') := by
  unfold quotient.add at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok v1 =>
      obtain ⟨r2, -, h⟩ := bind_eq_ok h
      cases r2 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val =>
        obtain ⟨kind, -, h⟩ := bind_eq_ok h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
        cases r3 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok d => exact ⟨kind, s1, d, hs1, hr3, h⟩

#print axioms quotient_add_frame

end Layered.Check
