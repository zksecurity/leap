namespace GrindAttrEmatchTest

-- 1. Equality modifiers: `=`, `=_`, `_=_` on Eq, Iff, HEq, and generalized variants
opaque f : Nat → Nat
opaque g : Nat → Nat
opaque h : Nat → Nat → Nat
opaque P : Nat → Prop
opaque Q : Nat → Prop
opaque R : Nat → Nat → Prop

axiom ax_f_eq (x : Nat) : f (f x) = f x
axiom ax_g_eq_rhs (x : Nat) : f x = g x
axiom ax_h_comm (x y : Nat) : h x y = h y x
axiom ax_p_iff (x : Nat) : P (f x) ↔ Q x
axiom ax_f_gen (x y : Nat) : x = y → f x = g y
axiom ax_g_gen_rhs (x y : Nat) : x = y → f y = g x
axiom ax_h_gen_both (x y : Nat) : x = f y → h x y = h y x
axiom ax_eq_bwd (x y : Nat) : P x → f x = g y

@[grind =]
theorem f_eq (x : Nat) : f (f x) = f x := ax_f_eq x

@[grind =_]
theorem g_eq_rhs (x : Nat) : f x = g x := ax_g_eq_rhs x

@[grind _=_]
theorem h_comm (x y : Nat) : h x y = h y x := ax_h_comm x y

@[grind =]
theorem p_iff (x : Nat) : P (f x) ↔ Q x := ax_p_iff x

@[grind = gen]
theorem f_gen (x y : Nat) : x = y → f x = g y := ax_f_gen x y

@[grind =_ gen]
theorem g_gen_rhs (x y : Nat) : x = y → f y = g x := ax_g_gen_rhs x y

@[grind _=_ gen]
theorem h_gen_both (x y : Nat) : x = f y → h x y = h y x := ax_h_gen_both x y

@[grind ←=]
theorem eq_bwd (x y : Nat) : P x → f x = g y := ax_eq_bwd x y

-- 2. Directional and default modifiers: `→`, `←`, `=>`, `<=`, `.`, `gen`, `grind!`
@[grind →]
axiom pq_fwd (x : Nat) : P x → Q x

@[grind ←]
axiom pq_bwd (x : Nat) : Q x → P (g x)

@[grind =>]
axiom lr_thm (x y : Nat) : P x → R x y → Q y

@[grind <=]
axiom rl_thm (x y : Nat) : Q y → R x y → P x

@[grind .]
axiom def_thm (x : Nat) : P (g (g x)) → Q (g x)

@[grind . gen]
axiom def_gen_thm (x y : Nat) : x = y → P (f x) → Q y

@[grind ← gen]
axiom bwd_gen_thm (x y : Nat) : x = g y → P (h x y)

@[grind gen]
axiom bare_gen_thm (x y : Nat) : x = y → P (h x y)

@[grind! →]
axiom min_idx_fwd (x : Nat) : P (f (g x)) → Q x

@[grind! ←]
axiom min_idx_bwd (x : Nat) : Q x → P (f (g x))

-- 3. Definitions with equation lemmas (`@[grind =]` and bare `@[grind]`)
@[grind =]
def myDouble (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => myDouble n + 2

@[grind]
def myAdd1 (n : Nat) : Nat := n + 1

-- 4. Inductive predicates (`@[grind intro]`, bare `@[grind]`, ground pattern) and cases
inductive MyEven : Nat → Prop where
  | zero : MyEven 0
  | step : MyEven n → MyEven (n + 2)

attribute [grind intro] MyEven

inductive MyRel : Nat → Nat → Prop where
  | base : MyRel x x
  | step : MyRel x y → MyRel x (y + 1)

attribute [grind] MyRel

inductive MyPair where
  | mk : Nat → Nat → MyPair

attribute [grind cases eager] MyPair

inductive MyList where
  | nil : MyList
  | cons : Nat → MyList → MyList

attribute [grind cases] MyList

-- Inductive constructor with a proof field: its auto-generated `sizeOf_spec` gets `@[grind =]`
-- while `realizations_off` blocks realizing `.congr_simp` on the constructor.
inductive ProofBox (x y : Nat) : Type where
  | empty : ProofBox x y
  | eqProof : x = y → ProofBox x y

-- 5. Injective attribute (`@[grind inj]`)
opaque injFn : Nat → Nat
opaque injFn2 : Nat → Nat → Nat

@[grind inj]
axiom injFn_inj : Function.Injective injFn

@[grind inj]
axiom injFn2_inj (a : Nat) : Function.Injective (injFn2 a)

-- 6. Symbol priorities affecting multi-pattern selection
opaque spLow : Nat → Nat → Prop
opaque spHigh : Nat → Nat → Prop
opaque spDef : Nat → Nat → Prop

attribute [grind symbol low] spLow
attribute [grind symbol high] spHigh

@[grind →]
axiom sym_prio_thm {x y : Nat} : spLow x y → spHigh x x → spDef x y → spDef y x

-- 7. Offset patterns (`n + 1`, `Nat.succ n`)
opaque offF : Nat → Nat
axiom ax_offF (n : Nat) : offF (n + 1) = offF n

@[grind =]
theorem off_succ (n : Nat) : offF (n + 1) = offF n := ax_offF n

-- 8. Support arguments (typeclass instances, outParam, type formers)
class HasTag (α : Type) (β : outParam Type) where
  tag : α → β

@[grind =]
theorem tag_id {α β : Type} [HasTag α β] (x : α) : HasTag.tag (β := β) x = HasTag.tag x := rfl

-- 9. Ext, FunCC, Norm, Unfold
@[ext]
structure Box where
  val : Nat

attribute [grind ext] Box
attribute [grind funCC] f

@[grind norm]
theorem box_val_mk (n : Nat) : (Box.mk n).val = n := rfl

@[grind unfold]
def boxPlus (a b : Nat) : Nat := a + b

-- 10. Scoped, local, `lia`, and `backward.grind.inferPattern`
namespace ScopedNs
opaque scF : Nat → Nat
axiom ax_scF_idem (x : Nat) : scF (scF x) = scF x
axiom ax_scF_local (x : Nat) : scF x = x

@[scoped grind =]
theorem scF_idem (x : Nat) : scF (scF x) = scF x := ax_scF_idem x

@[local grind =]
theorem scF_local (x : Nat) : scF x = x := ax_scF_local x
end ScopedNs

@[lia =]
theorem lia_f_eq (x : Nat) : f x = f x := rfl

set_option backward.grind.inferPattern true in
@[grind]
axiom old_infer_thm (x : Nat) : P (f x) → Q (f x)

-- 11. End-to-end `by grind` tests exercising natively-registered rules
theorem test_grind_eq (x : Nat) : f (f (f x)) = f x := by grind

theorem test_grind_def : myDouble 2 = 4 ∧ myAdd1 3 = 4 := by grind

theorem test_grind_fwd (x : Nat) (h1 : P x) : Q x := by grind

theorem test_grind_intro : MyEven 2 := by grind

theorem test_grind_inj (x y : Nat) (h1 : injFn x = injFn y) : x = y := by grind

theorem test_grind_offset (n : Nat) : offF (n + 2) = offF n := by grind

theorem test_grind_scoped (x : Nat) :
    let _ := x
    ScopedNs.scF (ScopedNs.scF x) = ScopedNs.scF x := by
  open ScopedNs in grind

-- 12. Error parity checks (`#guard_msgs`)
axiom ax_P (x : Nat) : P x
axiom ax_no_sym (x : Nat) : x = f x
axiom ax_uncovered (x y : Nat) : f x = f y

/--
error: the modifier `usr` is only relevant in parameters for `grind only`
-/
#guard_msgs in
@[grind usr]
theorem bad_usr (x : Nat) : f x = f x := rfl

/--
error: redundant modifier `!` in `grind` attribute
-/
#guard_msgs in
@[grind! =]
theorem bad_min_eq (x : Nat) : f x = f x := rfl

/--
error: `[grind =]` attribute can only be applied to equational theorems or function definitions
-/
#guard_msgs in
@[grind =]
axiom bad_axiom_eq (x : Nat) : f x = f x

/--
error: `myAdd1` is a definition, you must only use the left-hand side for extracting patterns
-/
#guard_msgs in
attribute [grind =_] myAdd1

/--
error: `myAdd1` is a definition, you must only use the left-hand side for extracting patterns
-/
#guard_msgs in
attribute [grind _=_] myAdd1

/--
error: invalid E-matching equality theorem, conclusion must be an equality
  P x
-/
#guard_msgs in
@[grind =]
theorem bad_non_eq (x : Nat) : P x := ax_P x

/--
error: invalid pattern, (non-forbidden) application expected
  #0
-/
#guard_msgs in
@[grind =]
theorem bad_no_sym (x : Nat) : x = f x := ax_no_sym x

/--
error: invalid pattern(s) for `bad_uncovered`
  [f #1]
the following theorem parameters cannot be instantiated:
  y : Nat
-/
#guard_msgs in
@[grind =]
theorem bad_uncovered (x y : Nat) : f x = f y := ax_uncovered x y

/--
error: invalid `[grind inj]` theorem, resulting type is not of the form `Function.Injective <fun>`
  P x
-/
#guard_msgs in
@[grind inj]
theorem bad_inj (x : Nat) : P x := ax_P x

/--
error: invalid `[grind cases eager]`, `MyList` is not a non-recursive inductive datatype or an alias for one
-/
#guard_msgs in
attribute [grind cases eager] MyList

/--
error: invalid `[grind ext]`, `f` is neither tagged with `[ext]` nor is a structure
-/
#guard_msgs in
attribute [grind ext] f

/--
error: symbol priorities must be set using the default `[grind]` attribute
-/
#guard_msgs in
attribute [lia symbol 100] f

-- 8. Regression cases: over-applied head, local-instance normalization, non-binder def unfolding,
-- exponentiation threshold in `evalNat`, and non-proposition `[grind inj]`.
axiom ax_overapplied (x : Nat) : (if x = 0 then f else g) (g x) = 0
/--
error: `@[grind .] theorem overapplied_head` failed to find patterns, consider using different options or the `grind_pattern` command
-/
#guard_msgs in
@[grind .]
theorem overapplied_head (x : Nat) : (if x = 0 then f else g) (g x) = 0 := ax_overapplied x

class NormCls (α : Type) where
  op : α → α
opaque PCls {α : Type} [NormCls α] : α → Prop
axiom ax_norm_cls_id {α : Type} [NormCls α] (x : α) : NormCls.op (NormCls.op x) = NormCls.op x
@[grind norm]
theorem norm_cls_simp {α : Type} [NormCls α] (x : α) : NormCls.op (NormCls.op x) = NormCls.op x := ax_norm_cls_id x
axiom ax_uses_norm_cls {α : Type} [NormCls α] (x : α) : PCls (NormCls.op (NormCls.op x))
@[grind .]
theorem uses_norm_cls {α : Type} [NormCls α] (x : α) : PCls (NormCls.op (NormCls.op x)) := ax_uses_norm_cls x

def MyEq (a b : Nat) : Prop := a = b
axiom ax_my_eq (x : Nat) : MyEq (f x) (g x)
/--
error: invalid E-matching equality theorem, conclusion must be an equality
  MyEq (f x) (g x)
-/
#guard_msgs in
@[grind =]
theorem my_eq_thm (x : Nat) : MyEq (f x) (g x) := ax_my_eq x

axiom ax_big_exp (x : Nat) : f (x + 2 ^ 300) = g x
/--
warning: exponent 300 exceeds the threshold 256, exponentiation operation was not evaluated, use `set_option exponentiation.threshold <num>` to set a new threshold
-/
#guard_msgs in
@[grind =]
theorem big_exp_pattern (x : Nat) : f (x + 2 ^ 300) = g x := ax_big_exp x

def nonPropVal : Nat := 0
/--
error: invalid `grind` theorem `nonPropVal`, type is not a proposition
-/
#guard_msgs in
attribute [grind inj] nonPropVal

-- 13. Lean 4.37 deprecated automation-attribute checks (`checkDeprecatedAutomationAttr`):
-- guarded by a deprecated symbol (silent) vs unguarded (warns) for `@[grind =]`,
-- `attribute [grind =]`, and `@[grind inj]`.
@[deprecated "old" (since := "2025-01-01")]
opaque depF : Nat → Nat
@[deprecated "old" (since := "2025-01-01")]
opaque depInjF : Nat → Nat

set_option linter.deprecated false in
axiom ax_depF_eq (x : Nat) : depF (depF x) = depF x
set_option linter.deprecated false in
axiom ax_depInjF : Function.Injective depInjF

#guard_msgs in
@[deprecated "old" (since := "2025-01-01"), grind =]
theorem dep_thm_about_dep (x : Nat) : depF (depF x) = depF x := ax_depF_eq x

/--
warning: `GrindAttrEmatchTest.dep_thm_no_dep_sym` is deprecated, but the `[grind]` attribute lets automation use it without a deprecation warning

Hint: Remove the attribute:
  @[deprecated "old" (since := "2025-01-01"),̵ ̵g̵r̵i̵n̵d̵ ̵=̵]

Note: Removing the attribute may break proofs that rely on it. If it needs to be kept for now, this warning can be disabled with `set_option linter.deprecated.automationAttr false in`
-/
#guard_msgs in
@[deprecated "old" (since := "2025-01-01"), grind =]
theorem dep_thm_no_dep_sym (x : Nat) : f (f x) = f x := ax_f_eq x

@[deprecated "old" (since := "2025-01-01")]
theorem dep_thm_about_dep_attr (x : Nat) : depF (depF x) = depF x := ax_depF_eq x

#guard_msgs in
attribute [grind =] dep_thm_about_dep_attr

@[deprecated "old" (since := "2025-01-01")]
theorem dep_thm_no_dep_sym_attr (x : Nat) : f (f x) = f x := ax_f_eq x

/--
warning: `GrindAttrEmatchTest.dep_thm_no_dep_sym_attr` is deprecated, but the `[grind]` attribute lets automation use it without a deprecation warning

Hint: Remove the attribute:
  a̵t̵t̵r̵i̵b̵u̵t̵e̵ ̵[̵g̵r̵i̵n̵d̵ ̵=̵]̵ ̵d̵e̵p̵_̵t̵h̵m̵_̵n̵o̵_̵d̵e̵p̵_̵s̵y̵m̵_̵a̵t̵t̵r̵

Note: Removing the attribute may break proofs that rely on it. If it needs to be kept for now, this warning can be disabled with `set_option linter.deprecated.automationAttr false in`
-/
#guard_msgs in
attribute [grind =] dep_thm_no_dep_sym_attr

#guard_msgs in
@[deprecated "old" (since := "2025-01-01"), grind inj]
theorem dep_inj_guarded : Function.Injective depInjF := ax_depInjF

/--
warning: `GrindAttrEmatchTest.dep_inj_unguarded` is deprecated, but the `[grind]` attribute lets automation use it without a deprecation warning

Hint: Remove the attribute:
  @[deprecated "old" (since := "2025-01-01"),̵ ̵g̵r̵i̵n̵d̵ ̵i̵n̵j̵]

Note: Removing the attribute may break proofs that rely on it. If it needs to be kept for now, this warning can be disabled with `set_option linter.deprecated.automationAttr false in`
-/
#guard_msgs in
@[deprecated "old" (since := "2025-01-01"), grind inj]
theorem dep_inj_unguarded : Function.Injective injFn := injFn_inj

end GrindAttrEmatchTest
