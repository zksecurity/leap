import Layered.Check.VerifierFramePrim

/-! Frames of the verifier's composite methods, each from the frames of the methods it calls. -/

set_option autoImplicit false
set_option maxErrors 2000

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check.VF

theorem bool_arrow2 {rows Δ} {self out : native.Verifier} {res : Option U32}
    (hv : VS rows Δ self) (call : native.Verifier.bool_arrow2 self = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstart native.Verifier.bool_arrow2
  vrun

theorem eq {rows Δ} {self out : native.Verifier} {eq : Std.U32} {alpha : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.eq self eq alpha x y = Result.ok (res, out))
    (h_alpha : Live self alpha := by vlive) (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.eq
  vrun

theorem impl.nat {rows Δ} {self out : native.Verifier} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.impl.nat self = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.impl.nat
  vrun

theorem eq_nat {rows Δ} {self out : native.Verifier} {x : native.Fix} {m : Std.U32} {n : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.eq_nat self x m n = Result.ok (res, out))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.eq_nat
  vrun

theorem typed {rows Δ} {self out : native.Verifier} {ctx : Slice (Std.U32 × Std.U32)} {ty : Std.U32} {e : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.typed self ctx ty e = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) (h_ctx : ∀ q ∈ ctx.val, Live self q.2 := by vlive_slice) (h_ty : Live self ty := by vlive) (h_e : Live self e := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.typed
  vrun

theorem app2 {rows Δ} {self out : native.Verifier} {f : Std.U32} {a : Std.U32} {b : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.app2 self f a b = Result.ok (res, out))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.app2
  vrun

theorem congruence {rows Δ} {self out : native.Verifier} {f : Std.U32} {ty : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.congruence self f ty = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) (h_ty : Live self ty := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.congruence
  vrun

theorem family {rows Δ} {self out : native.Verifier} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.family self = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.family
  vrun

theorem sig {rows Δ} {self out : native.Verifier} {x : native.Fix} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.sig self x = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.sig
  vrun

theorem measure {rows Δ} {self out : native.Verifier} {x : native.Fix} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.measure self x = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.measure
  vrun

theorem mu {rows Δ} {self out : native.Verifier} {x : native.Fix} {s : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.mu self x s = Result.ok (res, out))
    (h_s : Live self s := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.mu
  vrun

theorem le {rows Δ} {self out : native.Verifier} {f : native.Fuel} {a : Std.U32} {b : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.le self f a b = Result.ok (res, out))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.le
  vrun

theorem impl.succ {rows Δ} {self out : native.Verifier} {e : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.impl.succ self e = Result.ok (res, out))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.impl.succ
  vrun

theorem lt {rows Δ} {self out : native.Verifier} {f : native.Fuel} {a : Std.U32} {b : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.lt self f a b = Result.ok (res, out))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.lt
  vrun

theorem rec_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {s : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.rec_ty self x f s = Result.ok (res, out))
    (h_s : Live self s := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.rec_ty
  vrun

theorem pair {rows Δ} {self out : native.Verifier} {x : native.Fix} {m : Std.U32} {n : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.pair self x m n = Result.ok (res, out))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.pair
  vrun

theorem step_context {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : Array (U32 × U32) 3#usize × Array U32 3#usize}
    (hv : VS rows Δ self) (call : native.Verifier.step_context self x f = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ (LiveCtx out res.1 ∧ LiveArr out res.2) := by
  vstart native.Verifier.step_context
  vrun

theorem bits_context {rows Δ} {self out : native.Verifier} {b : native.Bits} {res : Option (Array (U32 × U32) 4#usize × U32 × Array U32 3#usize)}
    (hv : VS rows Δ self) (call : native.Verifier.bits_context self b = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ ∀ x, res = some x → LiveCtx out x.1 ∧ Live out x.2.1 ∧ LiveArr out x.2.2 := by
  vstart native.Verifier.bits_context
  vrun

theorem odd {rows Δ} {self out : native.Verifier} {b : native.Bits} {e : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.odd self b e = Result.ok (res, out))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.odd
  vrun

theorem dite {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {d : Std.U32} {t : Std.U32} {e : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.dite self l p d t e = Result.ok (res, out))
    (h_p : Live self p := by vlive) (h_d : Live self d := by vlive) (h_t : Live self t := by vlive) (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.dite
  vrun

theorem not {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.not self l p = Result.ok (res, out))
    (h_p : Live self p := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.not
  vrun

theorem cdite {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {d : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.cdite self l p d x y = Result.ok (res, out))
    (h_p : Live self p := by vlive) (h_d : Live self d := by vlive) (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.cdite
  vrun

theorem if_true {rows Δ} {self out : native.Verifier} {l : native.Logic} {x : native.Fix} {t : Std.U32} {a : Std.U32} {b : Std.U32} {res : Option U32}
    (hv : VS rows Δ self) (call : native.Verifier.if_true self l x t a b = Result.ok (res, out))
    (h_t : Live self t := by vlive) (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstart native.Verifier.if_true
  vrun

theorem bits_step {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 4#usize} {res : Option U32}
    (hv : VS rows Δ self) (call : native.Verifier.bits_step self b g_ a = Result.ok (res, out))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstart native.Verifier.bits_step
  vrun

theorem bits_right {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 4#usize} {res : Option U32}
    (hv : VS rows Δ self) (call : native.Verifier.bits_right self b g_ a = Result.ok (res, out))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstart native.Verifier.bits_right
  vrun

theorem bits_on_false {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 3#usize} {res : Option U32}
    (hv : VS rows Δ self) (call : native.Verifier.bits_on_false self b g_ a = Result.ok (res, out))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstart native.Verifier.bits_on_false
  vrun

theorem bits_body {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 3#usize} {res : Option U32}
    (hv : VS rows Δ self) (call : native.Verifier.bits_body self b g_ a = Result.ok (res, out))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstart native.Verifier.bits_body
  vrun

theorem step_abstraction {rows Δ} {self out : native.Verifier} {vars : Array (Std.U32 × Std.U32) 3#usize} {body : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.step_abstraction self vars body = Result.ok (res, out))
    (h_vars : LiveCtx self vars := by vlive_arr) (h_body : Live self body := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.step_abstraction
  vrun

theorem bits_lam {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {res : Option U32}
    (hv : VS rows Δ self) (call : native.Verifier.bits_lam self b g_ = Result.ok (res, out))
    (h_g_ : Live self g_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstart native.Verifier.bits_lam
  vrun

begin_verifier_frame bits_schemas for native.Verifier.bits_schemas 12 :
  ∀ {rows Δ} {self out : native.Verifier} {b : native.Bits} {res : Option Unit},
    VS rows Δ self → native.Verifier.bits_schemas self b = Result.ok (res, out) →
    HoldsRefusalFrame rows → Step self out ∧ (res = some () → VS rows Δ out)

split_verifier_frame bits_schemas 12
split_verifier_frame bits_schemas 12
split_verifier_frame bits_schemas 12
split_verifier_frame bits_schemas 12
split_verifier_frame bits_schemas 4
split_verifier_frame bits_schemas 4
split_verifier_frame bits_schemas 4
split_verifier_frame bits_schemas 8

theorem bits_schemas {rows Δ} {self out : native.Verifier} {b : native.Bits} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.bits_schemas self b = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frame bits_schemas

theorem eager {rows Δ} {self out : native.Verifier} {x : native.Fix} {e : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.eager self x e = Result.ok (res, out))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.eager
  vrun

theorem start {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {m : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.start self x f m = Result.ok (res, out))
    (h_m : Live self m := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.start
  vrun

theorem fix_go {rows Δ} {self out : native.Verifier} {x : native.Fix} {g_ : Std.U32} {fuel : Std.U32} {s : Std.U32} {h_ : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.fix_go self x g_ fuel s h_ = Result.ok (res, out))
    (h_g_ : Live self g_ := by vlive) (h_fuel : Live self fuel := by vlive) (h_s : Live self s := by vlive) (h_h_ : Live self h_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.fix_go
  vrun

theorem go_lam {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {g_ : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.go_lam self x f g_ = Result.ok (res, out))
    (h_g_ : Live self g_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.go_lam
  vrun

theorem fuel_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.fuel_ty self x f = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.fuel_ty
  vrun

theorem step_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.step_ty self x f = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.step_ty
  vrun

theorem step_lam {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {g_ : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.step_lam self x f g_ = Result.ok (res, out))
    (h_g_ : Live self g_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.step_lam
  vrun

theorem fun_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.fun_ty self x f = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.fun_ty
  vrun

begin_verifier_frame fix_step_schemas for native.Verifier.fix_step_schemas 16 :
  ∀ {rows Δ} {self out : native.Verifier} {f : native.Fuel} {x : native.Fix} {res : Option Unit},
    VS rows Δ self → native.Verifier.fix_step_schemas self f x = Result.ok (res, out) →
    HoldsRefusalFrame rows → Step self out ∧ (res = some () → VS rows Δ out)

split_verifier_frame fix_step_schemas 16
split_verifier_frame fix_step_schemas 8
split_verifier_frame fix_step_schemas 8
split_verifier_frame fix_step_schemas 8

theorem fix_step_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {x : native.Fix} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.fix_step_schemas self f x = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frame fix_step_schemas

theorem decidable {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.decidable self l p = Result.ok (res, out))
    (h_p : Live self p := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.decidable
  vrun

begin_verifier_frame fix_logic_schemas for native.Verifier.fix_logic_schemas 16 :
  ∀ {rows Δ} {self out : native.Verifier} {l : native.Logic} {x : native.Fix} {res : Option Unit},
    VS rows Δ self → native.Verifier.fix_logic_schemas self l x = Result.ok (res, out) →
    HoldsRefusalFrame rows → Step self out ∧ (res = some () → VS rows Δ out)

split_verifier_frame fix_logic_schemas 16
split_verifier_frame fix_logic_schemas 8
split_verifier_frame fix_logic_schemas 8
split_verifier_frame fix_logic_schemas 8
split_verifier_frame fix_logic_schemas 4
split_verifier_frame fix_logic_schemas 4

theorem fix_logic_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {x : native.Fix} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.fix_logic_schemas self l x = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frame fix_logic_schemas

begin_verifier_frame fix_measure_schemas for native.Verifier.fix_measure_schemas 16 :
  ∀ {rows Δ} {self out : native.Verifier} {l : native.Logic} {f : native.Fuel} {x : native.Fix} {res : Option Unit},
    VS rows Δ self → native.Verifier.fix_measure_schemas self l f x = Result.ok (res, out) →
    HoldsRefusalFrame rows → Step self out ∧ (res = some () → VS rows Δ out)

split_verifier_frame fix_measure_schemas 16

theorem fix_measure_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {f : native.Fuel} {x : native.Fix} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.fix_measure_schemas self l f x = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frame fix_measure_schemas

theorem fix_context {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : Array (U32 × U32) 4#usize × Array U32 4#usize}
    (hv : VS rows Δ self) (call : native.Verifier.fix_context self x f = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ (LiveCtx out res.1 ∧ LiveArr out res.2) := by
  vstart native.Verifier.fix_context
  vrun

theorem descent {rows Δ} {self out : native.Verifier} {x : native.Fix} {args : Array Std.U32 5#usize} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.descent self x args = Result.ok (res, out))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.descent
  vrun

theorem recursion {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {g_ : Std.U32} {k : Std.U32} {s : Std.U32} {hs : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.recursion self x f g_ k s hs = Result.ok (res, out))
    (h_g_ : Live self g_ := by vlive) (h_k : Live self k := by vlive) (h_s : Live self s := by vlive) (h_hs : Live self hs := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.recursion
  vrun

begin_verifier_frame fix_recursion_schemas for native.Verifier.fix_recursion_schemas 16 :
  ∀ {rows Δ} {self out : native.Verifier} {f : native.Fuel} {x : native.Fix} {res : Option Unit},
    VS rows Δ self → native.Verifier.fix_recursion_schemas self f x = Result.ok (res, out) →
    HoldsRefusalFrame rows → Step self out ∧ (res = some () → VS rows Δ out)

split_verifier_frame fix_recursion_schemas 16
split_verifier_frame fix_recursion_schemas 4
split_verifier_frame fix_recursion_schemas 8
split_verifier_frame fix_recursion_schemas 8
split_verifier_frame fix_recursion_schemas 4
split_verifier_frame fix_recursion_schemas 4
split_verifier_frame fix_recursion_schemas 4
split_verifier_frame fix_recursion_schemas 4
split_verifier_frame fix_recursion_schemas 2
split_verifier_frame fix_recursion_schemas 4
split_verifier_frame fix_recursion_schemas 4
split_verifier_frame fix_recursion_schemas 4

theorem fix_recursion_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {x : native.Fix} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.fix_recursion_schemas self f x = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frame fix_recursion_schemas

theorem fix_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {f : native.Fuel} {x : native.Fix} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.fix_schemas self l f x = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.fix_schemas
  vrun

theorem fuel_lemma {rows Δ} {self out : native.Verifier} {f : native.Fuel} {args : Array Std.U32 6#usize} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.fuel_lemma self f args = Result.ok (res, out))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.fuel_lemma
  vrun

theorem lt_succ_self {rows Δ} {self out : native.Verifier} {f : native.Fuel} {x : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.lt_succ_self self f x = Result.ok (res, out))
    (h_x : Live self x := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.lt_succ_self
  vrun

theorem fuel_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.fuel_schemas self f = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.fuel_schemas
  vrun

theorem reflects_decide {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {d : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.reflects_decide self l p d = Result.ok (res, out))
    (h_p : Live self p := by vlive) (h_d : Live self d := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.reflects_decide
  vrun

theorem reflects {rows Δ} {self out : native.Verifier} {l : native.Logic} {b : Std.U32} {p : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.reflects self l b p = Result.ok (res, out))
    (h_b : Live self b := by vlive) (h_p : Live self p := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.reflects
  vrun

theorem intro {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {b : Std.U32} {r : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.intro self l p b r = Result.ok (res, out))
    (h_p : Live self p := by vlive) (h_b : Live self b := by vlive) (h_r : Live self r := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.intro
  vrun

theorem relation {rows Δ} {self out : native.Verifier} {rel : native.Relation} {a : Std.U32} {b : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.relation self rel a b = Result.ok (res, out))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.relation
  vrun

theorem decides {rows Δ} {self out : native.Verifier} {l : native.Logic} {rel : native.Relation} {d : Std.U32} {op : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.decides self l rel d op = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.decides
  vrun

theorem op_lam {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {op : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.op_lam self x f op = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.op_lam
  vrun

theorem unfolds_to_fix {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {op : Std.U32} {g_ : Std.U32} {body : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.unfolds_to_fix self x f op g_ body = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) (h_g_ : Live self g_ := by vlive) (h_body : Live self body := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.unfolds_to_fix
  vrun

theorem euclid_call {rows Δ} {self out : native.Verifier} {e : native.Euclid} {m : Std.U32} {n : Std.U32} {r : Std.U32} {h_ : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.euclid_call self e m n r h_ = Result.ok (res, out))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) (h_r : Live self r := by vlive) (h_h_ : Live self h_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.euclid_call
  vrun

theorem euclid_on_false {rows Δ} {self out : native.Verifier} {e : native.Euclid} {m : Std.U32} {n : Std.U32} {r : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.euclid_on_false self e m n r = Result.ok (res, out))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) (h_r : Live self r := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.euclid_on_false
  vrun

theorem euclid_body {rows Δ} {self out : native.Verifier} {e : native.Euclid} {m : Std.U32} {n : Std.U32} {r : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.euclid_body self e m n r = Result.ok (res, out))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) (h_r : Live self r := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.euclid_body
  vrun

theorem euclid_lam {rows Δ} {self out : native.Verifier} {e : native.Euclid} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.euclid_lam self e = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.euclid_lam
  vrun

begin_verifier_frame euclid_schemas for native.Verifier.euclid_schemas 16 :
  ∀ {rows Δ} {self out : native.Verifier} {e : native.Euclid} {res : Option Unit},
    VS rows Δ self → native.Verifier.euclid_schemas self e = Result.ok (res, out) →
    HoldsRefusalFrame rows → Step self out ∧ (res = some () → VS rows Δ out)

split_verifier_frame euclid_schemas 16
split_verifier_frame euclid_schemas 8
split_verifier_frame euclid_schemas 8
split_verifier_frame euclid_schemas 4
split_verifier_frame euclid_schemas 4

theorem euclid_schemas {rows Δ} {self out : native.Verifier} {e : native.Euclid} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.euclid_schemas self e = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frame euclid_schemas

theorem mod_short {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {x : Std.U32} {y : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.mod_short self f l x y = Result.ok (res, out))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.mod_short
  vrun

theorem mod_fits {rows Δ} {self out : native.Verifier} {f : native.Fuel} {core1 : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.mod_fits self f core1 x y = Result.ok (res, out))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.mod_fits
  vrun

begin_verifier_frame mod_branch_schemas for native.Verifier.mod_branch_schemas 16 :
  ∀ {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32} {res : Option Unit},
    VS rows Δ self → native.Verifier.mod_branch_schemas self f l core1 = Result.ok (res, out) →
    HoldsRefusalFrame rows → Step self out ∧ (res = some () → VS rows Δ out)

split_verifier_frame mod_branch_schemas 16

theorem mod_branch_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.mod_branch_schemas self f l core1 = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frame mod_branch_schemas

theorem mod_branch {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.mod_branch self f l core1 x y = Result.ok (res, out))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.mod_branch
  vrun

theorem impl.zero {rows Δ} {self out : native.Verifier} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.impl.zero self = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.impl.zero
  vrun

theorem mod_unfold_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32} {op : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.mod_unfold_schemas self f l core1 op = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.mod_unfold_schemas
  vrun

theorem fuel_context {rows Δ} {self out : native.Verifier} {f : native.Fuel} {res : Array (U32 × U32) 5#usize × Array U32 5#usize}
    (hv : VS rows Δ self) (call : native.Verifier.fuel_context self f = Result.ok (res, out)) :
    Step self out ∧ VS rows Δ out ∧ (LiveCtx out res.1 ∧ LiveArr out res.2) := by
  vstart native.Verifier.fuel_context
  vrun

theorem base_case {rows Δ} {self out : native.Verifier} {r : native.Recursion} {x : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.base_case self r x = Result.ok (res, out))
    (h_x : Live self x := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.base_case
  vrun

theorem on_short {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {y : Std.U32} {x : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.on_short self f l r y x = Result.ok (res, out))
    (h_y : Live self y := by vlive) (h_x : Live self x := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.on_short
  vrun

theorem step {rows Δ} {self out : native.Verifier} {r : native.Recursion} {e : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.step self r e = Result.ok (res, out))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.step
  vrun

theorem go {rows Δ} {self out : native.Verifier} {r : native.Recursion} {args : Array Std.U32 5#usize} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.go self r args = Result.ok (res, out))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.go
  vrun

theorem on_fits {rows Δ} {self out : native.Verifier} {f : native.Fuel} {r : native.Recursion} {args : Array Std.U32 5#usize} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.on_fits self f r args = Result.ok (res, out))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.on_fits
  vrun

begin_verifier_frame fuel_step_branch_schemas for native.Verifier.fuel_step_branch_schemas 16 :
  ∀ {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit},
    VS rows Δ self → native.Verifier.fuel_step_branch_schemas self f l r = Result.ok (res, out) →
    HoldsRefusalFrame rows → Step self out ∧ (res = some () → VS rows Δ out)

split_verifier_frame fuel_step_branch_schemas 16
split_verifier_frame fuel_step_branch_schemas 8
split_verifier_frame fuel_step_branch_schemas 8

theorem fuel_step_branch_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.fuel_step_branch_schemas self f l r = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frame fuel_step_branch_schemas

theorem fuel_step_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.fuel_step_schemas self f l r = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.fuel_step_schemas
  vrun

theorem on_zero {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {x : Std.U32} {y : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.on_zero self f l r x y = Result.ok (res, out))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.on_zero
  vrun

theorem on_positive {rows Δ} {self out : native.Verifier} {f : native.Fuel} {r : native.Recursion} {x : Std.U32} {y : Std.U32} {res : U32}
    (hv : VS rows Δ self) (call : native.Verifier.on_positive self f r x y = Result.ok (res, out))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstart native.Verifier.on_positive
  vrun

theorem fuel_entry_branch_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.fuel_entry_branch_schemas self f l r = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.fuel_entry_branch_schemas
  vrun

theorem fuel_entry_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.fuel_entry_schemas self f l r = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.fuel_entry_schemas
  vrun

theorem succ_succ {rows Δ} {self out : native.Verifier} {op : Std.U32} {ty : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.succ_succ self op ty = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) (h_ty : Live self ty := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.succ_succ
  vrun

theorem ble {rows Δ} {self out : native.Verifier} {ble : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.ble self ble = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.ble
  vrun

theorem beq {rows Δ} {self out : native.Verifier} {beq : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.beq self beq = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.beq
  vrun

theorem base {rows Δ} {self out : native.Verifier} {op : Std.U32} {rhs : Option Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.base self op rhs = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.base
  vrun

theorem shift_right {rows Δ} {self out : native.Verifier} {shr : Std.U32} {div : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.shift_right self shr div = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.shift_right
  vrun

theorem shift_left {rows Δ} {self out : native.Verifier} {shl : Std.U32} {mul : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.shift_left self shl mul = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.shift_left
  vrun

theorem power {rows Δ} {self out : native.Verifier} {op : Std.U32} {step : Std.U32} {unit : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.power self op step unit = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.power
  vrun

theorem sub {rows Δ} {self out : native.Verifier} {sub : Std.U32} {c : native.Closure} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.sub self sub c = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.sub
  vrun

theorem add {rows Δ} {self out : native.Verifier} {add : Std.U32} {res : Option Unit}
    (hv : VS rows Δ self) (call : native.Verifier.add self add = Result.ok (res, out))
    (hF : HoldsRefusalFrame rows := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstart native.Verifier.add
  vrun

end Layered.Check.VF
