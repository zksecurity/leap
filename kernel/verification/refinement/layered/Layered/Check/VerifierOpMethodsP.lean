import Layered.Check.VerifierOpPrimP

/-! Frames of the verifier's composite methods, each from the frames of the methods it calls. -/

set_option autoImplicit false
set_option maxErrors 2000

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Accessors Leap.Statement

namespace Layered.Check.VFP

private abbrev SchemaFrame (rows : U32 → Option env.Decl) (Δ : Ctx) (self : native.Verifier)
    (body : Body pureSignature (Option Unit × native.Verifier)) : Prop :=
  ∀ {out : native.Verifier} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self → AllReplies (LegalReply pureSessionProgram.closures o) q →
    body.eval body.entry q = Result.ok ((res, out), rest) →
    Step self out ∧ (res = some () → VS rows Δ out)

theorem bool_arrow2 {rows Δ} {self out : native.Verifier} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bool_arrow2 self).eval (Twin.Body.Kernel.native.Verifier.bool_arrow2 self).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstartP Twin.Body.Kernel.native.Verifier.bool_arrow2.eq_body
  vrunP

theorem eq {rows Δ} {self out : native.Verifier} {eq : Std.U32} {alpha : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.eq self eq alpha x y).eval (Twin.Body.Kernel.native.Verifier.eq self eq alpha x y).entry q = Result.ok ((res, out), rest))
    (h_alpha : Live self alpha := by vlive) (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.eq.eq_body
  vrunP

theorem impl.nat {rows Δ} {self out : native.Verifier} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.impl.nat self).eval (Twin.Body.Kernel.native.Verifier.impl.nat self).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.impl.nat.eq_body
  vrunP

theorem eq_nat {rows Δ} {self out : native.Verifier} {x : native.Fix} {m : Std.U32} {n : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.eq_nat self x m n).eval (Twin.Body.Kernel.native.Verifier.eq_nat self x m n).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.eq_nat.eq_body
  vrunP

theorem typed {rows Δ} {self out : native.Verifier} {ctx : Slice (Std.U32 × Std.U32)} {ty : Std.U32} {e : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.typed self ctx ty e).eval (Twin.Body.Kernel.native.Verifier.typed self ctx ty e).entry q = Result.ok ((res, out), rest))
    (h_ctx : ∀ q ∈ ctx.val, Live self q.2 := by vlive_slice) (h_ty : Live self ty := by vlive) (h_e : Live self e := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.typed.eq_body
  vrunP

theorem app2 {rows Δ} {self out : native.Verifier} {f : Std.U32} {a : Std.U32} {b : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.app2 self f a b).eval (Twin.Body.Kernel.native.Verifier.app2 self f a b).entry q = Result.ok ((res, out), rest))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.app2.eq_body
  vrunP

theorem congruence {rows Δ} {self out : native.Verifier} {f : Std.U32} {ty : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.congruence self f ty).eval (Twin.Body.Kernel.native.Verifier.congruence self f ty).entry q = Result.ok ((res, out), rest))
    (h_ty : Live self ty := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.congruence.eq_body
  vrunP

theorem family {rows Δ} {self out : native.Verifier} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.family self).eval (Twin.Body.Kernel.native.Verifier.family self).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.family.eq_body
  vrunP

theorem sig {rows Δ} {self out : native.Verifier} {x : native.Fix} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.sig self x).eval (Twin.Body.Kernel.native.Verifier.sig self x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.sig.eq_body
  vrunP

theorem measure {rows Δ} {self out : native.Verifier} {x : native.Fix} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.measure self x).eval (Twin.Body.Kernel.native.Verifier.measure self x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.measure.eq_body
  vrunP

theorem mu {rows Δ} {self out : native.Verifier} {x : native.Fix} {s : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mu self x s).eval (Twin.Body.Kernel.native.Verifier.mu self x s).entry q = Result.ok ((res, out), rest))
    (h_s : Live self s := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.mu.eq_body
  vrunP

theorem le {rows Δ} {self out : native.Verifier} {f : native.Fuel} {a : Std.U32} {b : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.le self f a b).eval (Twin.Body.Kernel.native.Verifier.le self f a b).entry q = Result.ok ((res, out), rest))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.le.eq_body
  vrunP

theorem impl.succ {rows Δ} {self out : native.Verifier} {e : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.impl.succ self e).eval (Twin.Body.Kernel.native.Verifier.impl.succ self e).entry q = Result.ok ((res, out), rest))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.impl.succ.eq_body
  vrunP

theorem lt {rows Δ} {self out : native.Verifier} {f : native.Fuel} {a : Std.U32} {b : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.lt self f a b).eval (Twin.Body.Kernel.native.Verifier.lt self f a b).entry q = Result.ok ((res, out), rest))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.lt.eq_body
  vrunP

theorem rec_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {s : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.rec_ty self x f s).eval (Twin.Body.Kernel.native.Verifier.rec_ty self x f s).entry q = Result.ok ((res, out), rest))
    (h_s : Live self s := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.rec_ty.eq_body
  vrunP

theorem pair {rows Δ} {self out : native.Verifier} {x : native.Fix} {m : Std.U32} {n : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.pair self x m n).eval (Twin.Body.Kernel.native.Verifier.pair self x m n).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.pair.eq_body
  vrunP

theorem step_context {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : Array (U32 × U32) 3#usize × Array U32 3#usize} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.step_context self x f).eval (Twin.Body.Kernel.native.Verifier.step_context self x f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ (LiveCtx out res.1 ∧ LiveArr out res.2) := by
  vstartP Twin.Body.Kernel.native.Verifier.step_context.eq_body
  vrunP

theorem bits_context {rows Δ} {self out : native.Verifier} {b : native.Bits} {res : Option (Array (U32 × U32) 4#usize × U32 × Array U32 3#usize)} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_context self b).eval (Twin.Body.Kernel.native.Verifier.bits_context self b).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ ∀ x, res = some x → LiveCtx out x.1 ∧ Live out x.2.1 ∧ LiveArr out x.2.2 := by
  vstartP Twin.Body.Kernel.native.Verifier.bits_context.eq_body
  vrunP

theorem odd {rows Δ} {self out : native.Verifier} {b : native.Bits} {e : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.odd self b e).eval (Twin.Body.Kernel.native.Verifier.odd self b e).entry q = Result.ok ((res, out), rest))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.odd.eq_body
  vrunP

theorem dite {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {d : Std.U32} {t : Std.U32} {e : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.dite self l p d t e).eval (Twin.Body.Kernel.native.Verifier.dite self l p d t e).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) (h_d : Live self d := by vlive) (h_t : Live self t := by vlive) (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.dite.eq_body
  vrunP

theorem not {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.not self l p).eval (Twin.Body.Kernel.native.Verifier.not self l p).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.not.eq_body
  vrunP

theorem cdite {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {d : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.cdite self l p d x y).eval (Twin.Body.Kernel.native.Verifier.cdite self l p d x y).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) (h_d : Live self d := by vlive) (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.cdite.eq_body
  vrunP

theorem if_true {rows Δ} {self out : native.Verifier} {l : native.Logic} {x : native.Fix} {t : Std.U32} {a : Std.U32} {b : Std.U32} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.if_true self l x t a b).eval (Twin.Body.Kernel.native.Verifier.if_true self l x t a b).entry q = Result.ok ((res, out), rest))
    (h_t : Live self t := by vlive) (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstartP Twin.Body.Kernel.native.Verifier.if_true.eq_body
  vrunP

theorem bits_step {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 4#usize} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_step self b g_ a).eval (Twin.Body.Kernel.native.Verifier.bits_step self b g_ a).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstartP Twin.Body.Kernel.native.Verifier.bits_step.eq_body
  vrunP

theorem bits_right {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 4#usize} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_right self b g_ a).eval (Twin.Body.Kernel.native.Verifier.bits_right self b g_ a).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstartP Twin.Body.Kernel.native.Verifier.bits_right.eq_body
  vrunP

theorem bits_on_false {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 3#usize} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_on_false self b g_ a).eval (Twin.Body.Kernel.native.Verifier.bits_on_false self b g_ a).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstartP Twin.Body.Kernel.native.Verifier.bits_on_false.eq_body
  vrunP

theorem bits_body {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {a : Array Std.U32 3#usize} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_body self b g_ a).eval (Twin.Body.Kernel.native.Verifier.bits_body self b g_ a).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_a : LiveArr self a := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstartP Twin.Body.Kernel.native.Verifier.bits_body.eq_body
  vrunP

theorem step_abstraction {rows Δ} {self out : native.Verifier} {vars : Array (Std.U32 × Std.U32) 3#usize} {body : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.step_abstraction self vars body).eval (Twin.Body.Kernel.native.Verifier.step_abstraction self vars body).entry q = Result.ok ((res, out), rest))
    (h_vars : LiveCtx self vars := by vlive_arr) (h_body : Live self body := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.step_abstraction.eq_body
  vrunP

theorem bits_lam {rows Δ} {self out : native.Verifier} {b : native.Bits} {g_ : Std.U32} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_lam self b g_).eval (Twin.Body.Kernel.native.Verifier.bits_lam self b g_).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ ∀ i, res = some i → Live out i := by
  vstartP Twin.Body.Kernel.native.Verifier.bits_lam.eq_body
  vrunP

begin_verifier_frameP bits_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {b : native.Bits},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.bits_schemas self b) =>
  intro rows Δ self b out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.bits_schemas.eq_body

split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 8
split_verifier_frameP bits_schemas 4
split_verifier_frameP bits_schemas 4

theorem bits_schemas {rows Δ} {self out : native.Verifier} {b : native.Bits} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_schemas self b).eval (Twin.Body.Kernel.native.Verifier.bits_schemas self b).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP bits_schemas

theorem eager {rows Δ} {self out : native.Verifier} {x : native.Fix} {e : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.eager self x e).eval (Twin.Body.Kernel.native.Verifier.eager self x e).entry q = Result.ok ((res, out), rest))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.eager.eq_body
  vrunP

theorem start {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {m : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.start self x f m).eval (Twin.Body.Kernel.native.Verifier.start self x f m).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.start.eq_body
  vrunP

theorem fix_go {rows Δ} {self out : native.Verifier} {x : native.Fix} {g_ : Std.U32} {fuel : Std.U32} {s : Std.U32} {h_ : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_go self x g_ fuel s h_).eval (Twin.Body.Kernel.native.Verifier.fix_go self x g_ fuel s h_).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_fuel : Live self fuel := by vlive) (h_s : Live self s := by vlive) (h_h_ : Live self h_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.fix_go.eq_body
  vrunP

theorem go_lam {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {g_ : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.go_lam self x f g_).eval (Twin.Body.Kernel.native.Verifier.go_lam self x f g_).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.go_lam.eq_body
  vrunP

theorem fuel_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_ty self x f).eval (Twin.Body.Kernel.native.Verifier.fuel_ty self x f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_ty.eq_body
  vrunP

theorem step_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.step_ty self x f).eval (Twin.Body.Kernel.native.Verifier.step_ty self x f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.step_ty.eq_body
  vrunP

theorem step_lam {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {g_ : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.step_lam self x f g_).eval (Twin.Body.Kernel.native.Verifier.step_lam self x f g_).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.step_lam.eq_body
  vrunP

theorem fun_ty {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fun_ty self x f).eval (Twin.Body.Kernel.native.Verifier.fun_ty self x f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.fun_ty.eq_body
  vrunP

begin_verifier_frameP fix_step_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {f : native.Fuel} {x : native.Fix},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.fix_step_schemas self f x) =>
  intro rows Δ self f x out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.fix_step_schemas.eq_body

split_verifier_frameP fix_step_schemas 8
split_verifier_frameP fix_step_schemas 8
split_verifier_frameP fix_step_schemas 8
split_verifier_frameP fix_step_schemas 8
split_verifier_frameP fix_step_schemas 8
split_verifier_frameP fix_step_schemas 8

theorem fix_step_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {x : native.Fix} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_step_schemas self f x).eval (Twin.Body.Kernel.native.Verifier.fix_step_schemas self f x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP fix_step_schemas

theorem decidable {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.decidable self l p).eval (Twin.Body.Kernel.native.Verifier.decidable self l p).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.decidable.eq_body
  vrunP

begin_verifier_frameP fix_logic_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {l : native.Logic} {x : native.Fix},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.fix_logic_schemas self l x) =>
  intro rows Δ self l x out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.fix_logic_schemas.eq_body

split_verifier_frameP fix_logic_schemas 8
split_verifier_frameP fix_logic_schemas 8
split_verifier_frameP fix_logic_schemas 8
split_verifier_frameP fix_logic_schemas 8
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4
split_verifier_frameP fix_logic_schemas 4

theorem fix_logic_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {x : native.Fix} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_logic_schemas self l x).eval (Twin.Body.Kernel.native.Verifier.fix_logic_schemas self l x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP fix_logic_schemas

begin_verifier_frameP fix_measure_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {l : native.Logic} {f : native.Fuel} {x : native.Fix},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.fix_measure_schemas self l f x) =>
  intro rows Δ self l f x out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.fix_measure_schemas.eq_body

split_verifier_frameP fix_measure_schemas 8
split_verifier_frameP fix_measure_schemas 8
split_verifier_frameP fix_measure_schemas 8
split_verifier_frameP fix_measure_schemas 8
split_verifier_frameP fix_measure_schemas 8

theorem fix_measure_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {f : native.Fuel} {x : native.Fix} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_measure_schemas self l f x).eval (Twin.Body.Kernel.native.Verifier.fix_measure_schemas self l f x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP fix_measure_schemas

theorem fix_context {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {res : Array (U32 × U32) 4#usize × Array U32 4#usize} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_context self x f).eval (Twin.Body.Kernel.native.Verifier.fix_context self x f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ (LiveCtx out res.1 ∧ LiveArr out res.2) := by
  vstartP Twin.Body.Kernel.native.Verifier.fix_context.eq_body
  vrunP

theorem descent {rows Δ} {self out : native.Verifier} {x : native.Fix} {args : Array Std.U32 5#usize} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.descent self x args).eval (Twin.Body.Kernel.native.Verifier.descent self x args).entry q = Result.ok ((res, out), rest))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.descent.eq_body
  vrunP

theorem recursion {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {g_ : Std.U32} {k : Std.U32} {s : Std.U32} {hs : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.recursion self x f g_ k s hs).eval (Twin.Body.Kernel.native.Verifier.recursion self x f g_ k s hs).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_k : Live self k := by vlive) (h_s : Live self s := by vlive) (h_hs : Live self hs := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.recursion.eq_body
  vrunP

begin_verifier_frameP fix_recursion_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {f : native.Fuel} {x : native.Fix},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas self f x) =>
  intro rows Δ self f x out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.fix_recursion_schemas.eq_body

split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 8
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2
split_verifier_frameP fix_recursion_schemas 2

theorem fix_recursion_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {x : native.Fix} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas self f x).eval (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas self f x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP fix_recursion_schemas

theorem fix_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {f : native.Fuel} {x : native.Fix} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_schemas self l f x).eval (Twin.Body.Kernel.native.Verifier.fix_schemas self l f x).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fix_schemas.eq_body
  vrunP

theorem fuel_lemma {rows Δ} {self out : native.Verifier} {f : native.Fuel} {args : Array Std.U32 6#usize} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_lemma self f args).eval (Twin.Body.Kernel.native.Verifier.fuel_lemma self f args).entry q = Result.ok ((res, out), rest))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_lemma.eq_body
  vrunP

theorem lt_succ_self {rows Δ} {self out : native.Verifier} {f : native.Fuel} {x : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.lt_succ_self self f x).eval (Twin.Body.Kernel.native.Verifier.lt_succ_self self f x).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.lt_succ_self.eq_body
  vrunP

theorem fuel_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_schemas self f).eval (Twin.Body.Kernel.native.Verifier.fuel_schemas self f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_schemas.eq_body
  vrunP

theorem reflects_decide {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {d : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.reflects_decide self l p d).eval (Twin.Body.Kernel.native.Verifier.reflects_decide self l p d).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) (h_d : Live self d := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.reflects_decide.eq_body
  vrunP

theorem reflects {rows Δ} {self out : native.Verifier} {l : native.Logic} {b : Std.U32} {p : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.reflects self l b p).eval (Twin.Body.Kernel.native.Verifier.reflects self l b p).entry q = Result.ok ((res, out), rest))
    (h_b : Live self b := by vlive) (h_p : Live self p := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.reflects.eq_body
  vrunP

theorem intro {rows Δ} {self out : native.Verifier} {l : native.Logic} {p : Std.U32} {b : Std.U32} {r : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.intro self l p b r).eval (Twin.Body.Kernel.native.Verifier.intro self l p b r).entry q = Result.ok ((res, out), rest))
    (h_p : Live self p := by vlive) (h_b : Live self b := by vlive) (h_r : Live self r := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.intro.eq_body
  vrunP

theorem relation {rows Δ} {self out : native.Verifier} {rel : native.Relation} {a : Std.U32} {b : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.relation self rel a b).eval (Twin.Body.Kernel.native.Verifier.relation self rel a b).entry q = Result.ok ((res, out), rest))
    (h_a : Live self a := by vlive) (h_b : Live self b := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.relation.eq_body
  vrunP

theorem decides {rows Δ} {self out : native.Verifier} {l : native.Logic} {rel : native.Relation} {d : Std.U32} {op : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.decides self l rel d op).eval (Twin.Body.Kernel.native.Verifier.decides self l rel d op).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.decides.eq_body
  vrunP

theorem op_lam {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {op : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.op_lam self x f op).eval (Twin.Body.Kernel.native.Verifier.op_lam self x f op).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.op_lam.eq_body
  vrunP

theorem unfolds_to_fix {rows Δ} {self out : native.Verifier} {x : native.Fix} {f : native.Fuel} {op : Std.U32} {g_ : Std.U32} {body : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.unfolds_to_fix self x f op g_ body).eval (Twin.Body.Kernel.native.Verifier.unfolds_to_fix self x f op g_ body).entry q = Result.ok ((res, out), rest))
    (h_g_ : Live self g_ := by vlive) (h_body : Live self body := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.unfolds_to_fix.eq_body
  vrunP

theorem euclid_call {rows Δ} {self out : native.Verifier} {e : native.Euclid} {m : Std.U32} {n : Std.U32} {r : Std.U32} {h_ : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_call self e m n r h_).eval (Twin.Body.Kernel.native.Verifier.euclid_call self e m n r h_).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) (h_r : Live self r := by vlive) (h_h_ : Live self h_ := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.euclid_call.eq_body
  vrunP

theorem euclid_on_false {rows Δ} {self out : native.Verifier} {e : native.Euclid} {m : Std.U32} {n : Std.U32} {r : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_on_false self e m n r).eval (Twin.Body.Kernel.native.Verifier.euclid_on_false self e m n r).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) (h_r : Live self r := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.euclid_on_false.eq_body
  vrunP

theorem euclid_body {rows Δ} {self out : native.Verifier} {e : native.Euclid} {m : Std.U32} {n : Std.U32} {r : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_body self e m n r).eval (Twin.Body.Kernel.native.Verifier.euclid_body self e m n r).entry q = Result.ok ((res, out), rest))
    (h_m : Live self m := by vlive) (h_n : Live self n := by vlive) (h_r : Live self r := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.euclid_body.eq_body
  vrunP

theorem euclid_lam {rows Δ} {self out : native.Verifier} {e : native.Euclid} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_lam self e).eval (Twin.Body.Kernel.native.Verifier.euclid_lam self e).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.euclid_lam.eq_body
  vrunP

begin_verifier_frameP euclid_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {e : native.Euclid},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.euclid_schemas self e) =>
  intro rows Δ self e out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.euclid_schemas.eq_body

split_verifier_frameP euclid_schemas 8
split_verifier_frameP euclid_schemas 8
split_verifier_frameP euclid_schemas 8
split_verifier_frameP euclid_schemas 8
split_verifier_frameP euclid_schemas 8
split_verifier_frameP euclid_schemas 8

theorem euclid_schemas {rows Δ} {self out : native.Verifier} {e : native.Euclid} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.euclid_schemas self e).eval (Twin.Body.Kernel.native.Verifier.euclid_schemas self e).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP euclid_schemas

theorem mod_short {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mod_short self f l x y).eval (Twin.Body.Kernel.native.Verifier.mod_short self f l x y).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.mod_short.eq_body
  vrunP

theorem mod_fits {rows Δ} {self out : native.Verifier} {f : native.Fuel} {core1 : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mod_fits self f core1 x y).eval (Twin.Body.Kernel.native.Verifier.mod_fits self f core1 x y).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.mod_fits.eq_body
  vrunP

begin_verifier_frameP mod_branch_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.mod_branch_schemas self f l core1) =>
  intro rows Δ self f l core1 out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.mod_branch_schemas.eq_body

split_verifier_frameP mod_branch_schemas 8
split_verifier_frameP mod_branch_schemas 8
split_verifier_frameP mod_branch_schemas 8

theorem mod_branch_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mod_branch_schemas self f l core1).eval (Twin.Body.Kernel.native.Verifier.mod_branch_schemas self f l core1).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP mod_branch_schemas

theorem mod_branch {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mod_branch self f l core1 x y).eval (Twin.Body.Kernel.native.Verifier.mod_branch self f l core1 x y).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.mod_branch.eq_body
  vrunP

theorem impl.zero {rows Δ} {self out : native.Verifier} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.impl.zero self).eval (Twin.Body.Kernel.native.Verifier.impl.zero self).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.impl.zero.eq_body
  vrunP

theorem mod_unfold_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {core1 : Std.U32} {op : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.mod_unfold_schemas self f l core1 op).eval (Twin.Body.Kernel.native.Verifier.mod_unfold_schemas self f l core1 op).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.mod_unfold_schemas.eq_body
  vrunP

theorem fuel_context {rows Δ} {self out : native.Verifier} {f : native.Fuel} {res : Array (U32 × U32) 5#usize × Array U32 5#usize} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_context self f).eval (Twin.Body.Kernel.native.Verifier.fuel_context self f).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ VS rows Δ out ∧ (LiveCtx out res.1 ∧ LiveArr out res.2) := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_context.eq_body
  vrunP

theorem base_case {rows Δ} {self out : native.Verifier} {r : native.Recursion} {x : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.base_case self r x).eval (Twin.Body.Kernel.native.Verifier.base_case self r x).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.base_case.eq_body
  vrunP

theorem on_short {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {y : Std.U32} {x : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.on_short self f l r y x).eval (Twin.Body.Kernel.native.Verifier.on_short self f l r y x).entry q = Result.ok ((res, out), rest))
    (h_y : Live self y := by vlive) (h_x : Live self x := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.on_short.eq_body
  vrunP

theorem step {rows Δ} {self out : native.Verifier} {r : native.Recursion} {e : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.step self r e).eval (Twin.Body.Kernel.native.Verifier.step self r e).entry q = Result.ok ((res, out), rest))
    (h_e : Live self e := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.step.eq_body
  vrunP

theorem go {rows Δ} {self out : native.Verifier} {r : native.Recursion} {args : Array Std.U32 5#usize} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.go self r args).eval (Twin.Body.Kernel.native.Verifier.go self r args).entry q = Result.ok ((res, out), rest))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.go.eq_body
  vrunP

theorem on_fits {rows Δ} {self out : native.Verifier} {f : native.Fuel} {r : native.Recursion} {args : Array Std.U32 5#usize} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.on_fits self f r args).eval (Twin.Body.Kernel.native.Verifier.on_fits self f r args).entry q = Result.ok ((res, out), rest))
    (h_args : LiveArr self args := by vlive_arr) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.on_fits.eq_body
  vrunP

begin_verifier_frameP fuel_step_branch_schemas 8 :
    ∀ {rows Δ} {self : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion},
      SchemaFrame rows Δ self (Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas self f l r) =>
  intro rows Δ self f l r out res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas.eq_body

split_verifier_frameP fuel_step_branch_schemas 8
split_verifier_frameP fuel_step_branch_schemas 8
split_verifier_frameP fuel_step_branch_schemas 8
split_verifier_frameP fuel_step_branch_schemas 8
split_verifier_frameP fuel_step_branch_schemas 8

theorem fuel_step_branch_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas self f l r).eval (Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas self f l r).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP fuel_step_branch_schemas

theorem fuel_step_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_step_schemas self f l r).eval (Twin.Body.Kernel.native.Verifier.fuel_step_schemas self f l r).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_step_schemas.eq_body
  vrunP

theorem on_zero {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.on_zero self f l r x y).eval (Twin.Body.Kernel.native.Verifier.on_zero self f l r x y).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.on_zero.eq_body
  vrunP

theorem on_positive {rows Δ} {self out : native.Verifier} {f : native.Fuel} {r : native.Recursion} {x : Std.U32} {y : Std.U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.on_positive self f r x y).eval (Twin.Body.Kernel.native.Verifier.on_positive self f r x y).entry q = Result.ok ((res, out), rest))
    (h_x : Live self x := by vlive) (h_y : Live self y := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.Verifier.on_positive.eq_body
  vrunP

theorem fuel_entry_branch_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas self f l r).eval (Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas self f l r).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas.eq_body
  vrunP

theorem fuel_entry_schemas {rows Δ} {self out : native.Verifier} {f : native.Fuel} {l : native.Logic} {r : native.Recursion} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas self f l r).eval (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas self f l r).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_entry_schemas.eq_body
  vrunP

theorem succ_succ {rows Δ} {self out : native.Verifier} {op : Std.U32} {ty : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.succ_succ self op ty).eval (Twin.Body.Kernel.native.Verifier.succ_succ self op ty).entry q = Result.ok ((res, out), rest))
    (h_ty : Live self ty := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.succ_succ.eq_body
  vrunP

theorem ble {rows Δ} {self out : native.Verifier} {ble : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.ble self ble).eval (Twin.Body.Kernel.native.Verifier.ble self ble).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.ble.eq_body
  vrunP

theorem beq {rows Δ} {self out : native.Verifier} {beq : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.beq self beq).eval (Twin.Body.Kernel.native.Verifier.beq self beq).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.beq.eq_body
  vrunP

theorem base {rows Δ} {self out : native.Verifier} {op : Std.U32} {rhs : Option Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.base self op rhs).eval (Twin.Body.Kernel.native.Verifier.base self op rhs).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.base.eq_body
  vrunP

theorem shift_right {rows Δ} {self out : native.Verifier} {shr : Std.U32} {div : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.shift_right self shr div).eval (Twin.Body.Kernel.native.Verifier.shift_right self shr div).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.shift_right.eq_body
  vrunP

theorem shift_left {rows Δ} {self out : native.Verifier} {shl : Std.U32} {mul : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.shift_left self shl mul).eval (Twin.Body.Kernel.native.Verifier.shift_left self shl mul).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.shift_left.eq_body
  vrunP

theorem power {rows Δ} {self out : native.Verifier} {op : Std.U32} {step : Std.U32} {unit : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.power self op step unit).eval (Twin.Body.Kernel.native.Verifier.power self op step unit).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.power.eq_body
  vrunP

theorem sub {rows Δ} {self out : native.Verifier} {sub : Std.U32} {c : native.Closure} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.sub self sub c).eval (Twin.Body.Kernel.native.Verifier.sub self sub c).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.sub.eq_body
  vrunP

theorem add {rows Δ} {self out : native.Verifier} {add : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.add self add).eval (Twin.Body.Kernel.native.Verifier.add self add).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.add.eq_body
  vrunP

end Layered.Check.VFP
