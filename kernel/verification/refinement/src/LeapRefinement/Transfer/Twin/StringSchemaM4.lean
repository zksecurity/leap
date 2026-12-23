module

public import LeapRefinement.Transfer.Twin.FixedInputReplay
public import LeapRefinement.Transfer.Twin.NbeStringSchemaClosures
public import LeapRefinement.Transfer.Twin.ParseInstallM4
public import LeapRefinement.Terms.Store

/-! Source replay for the byte-array/string schema checks and declaration literal dependencies. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

/-- Replay the canonical byte-array schema check using the environment's declaration map. -/
theorem nbe.string_schema.byte_array_src {ev : env.Environment} {t : term.Terms}
    {known : nbe.Known} {out : Bool} {q rest : Cursor pureSignature} {o : Option InputId}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (levelArgs : ArenaWF t.scope.level_args) (levels : ArenaWF t.u.levels)
    (declMap : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.byte_array t ev known).eval
      (Twin.Body.Kernel.nbe.string_schema.byte_array t ev known).entry q = ok (out, rest)) :
    nbe.string_schema.byte_array t ev known = ok out :=
  nbe.string_schema.byte_array_flat_src packed.base extra.base levelArgs.base levels.base declMap legal run

/-- A legal run of the canonical byte-array-package check gives the source's schema decision. -/
theorem nbe.canonical_byte_array_package_src {ev : env.Environment} {t : term.Terms}
    {known : nbe.Known} {out : Bool} {q rest : Cursor pureSignature} {o : Option InputId}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (levelArgs : ArenaWF t.scope.level_args) (levels : ArenaWF t.u.levels)
    (declMap : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.canonical_byte_array_package t ev known).eval
      (Twin.Body.Kernel.nbe.canonical_byte_array_package t ev known).entry q = ok (out, rest)) :
    nbe.canonical_byte_array_package t ev known = ok out := by
  rw [Twin.Body.Kernel.nbe.canonical_byte_array_package.eq_body] at run
  rw [nbe.canonical_byte_array_package.eq_def]
  exact nbe.string_schema.byte_array_src packed extra levelArgs levels declMap legal run

/-- Replay the canonical string check using the environment's declaration map. -/
theorem nbe.string_schema.supported_src {ev : env.Environment} {t : term.Terms}
    {known : nbe.Known} {out : Bool} {q rest : Cursor pureSignature} {o : Option InputId}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (levelArgs : ArenaWF t.scope.level_args) (levels : ArenaWF t.u.levels)
    (declMap : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.supported t ev known).eval
      (Twin.Body.Kernel.nbe.string_schema.supported t ev known).entry q = ok (out, rest)) :
    nbe.string_schema.supported t ev known = ok out :=
  nbe.string_schema.supported_flat_src packed.base extra.base levelArgs.base levels.base declMap legal run

/-- A legal run of the canonical string-package check gives the source's schema decision. -/
theorem nbe.canonical_string_package_src {ev : env.Environment} {t : term.Terms}
    {known : nbe.Known} {out : Bool} {q rest : Cursor pureSignature} {o : Option InputId}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (levelArgs : ArenaWF t.scope.level_args) (levels : ArenaWF t.u.levels)
    (declMap : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.canonical_string_package t ev known).eval
      (Twin.Body.Kernel.nbe.canonical_string_package t ev known).entry q = ok (out, rest)) :
    nbe.canonical_string_package t ev known = ok out := by
  rw [Twin.Body.Kernel.nbe.canonical_string_package.eq_body] at run
  rw [nbe.canonical_string_package.eq_def]
  exact nbe.string_schema.supported_src packed extra levelArgs levels declMap legal run

theorem nbe.Known.resolved_byte_array_literal_support_src {s : parse.Input}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : nbe.Known}
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Known.resolved.i339938490.LeapRefinement.Host.Twin.Bodies.L014_1 s).eval
      (Twin.Body.Kernel.nbe.Known.resolved.i339938490.LeapRefinement.Host.Twin.Bodies.L014_1 s).entry q =
        ok (out, rest)) :
    nbe.Known.resolved
      parse.Input.byte_array_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32 s =
        ok out := by
  rw [Twin.Body.Kernel.nbe.Known.resolved.i339938490.LeapRefinement.Host.Twin.Bodies.L014_1.eq_body] at run
  rw [nbe.Known.resolved.eq_def]
  simp only [parse.Input.byte_array_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_def]
  iterate 20
    obtain ⟨nm, mid, lookup, run⟩ := body_bind_ok run
    rw [Twin.Body.Kernel.parse.Input.byte_array_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_body] at lookup
    rw [parse.views.Input.spelling_src
      (fun _ hm => by cases Result.ok_injective hm; exact nameMap)
      (fun _ hm => by cases Result.ok_injective hm; exact declMap) closures legal lookup, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ lookup
    replace legal := allReplies_suffix (pre ▸ legal)
  exact (body_lift_ok run).1

theorem nbe.Known.resolved_string_literal_support_src {s : parse.Input}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : nbe.Known}
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Known.resolved.i881570441.LeapRefinement.Host.Twin.Bodies.L015_0 s).eval
      (Twin.Body.Kernel.nbe.Known.resolved.i881570441.LeapRefinement.Host.Twin.Bodies.L015_0 s).entry q =
        ok (out, rest)) :
    nbe.Known.resolved
      parse.Input.string_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32 s =
        ok out := by
  rw [Twin.Body.Kernel.nbe.Known.resolved.i881570441.LeapRefinement.Host.Twin.Bodies.L015_0.eq_body] at run
  rw [nbe.Known.resolved.eq_def]
  simp only [parse.Input.string_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_def]
  iterate 20
    obtain ⟨nm, mid, lookup, run⟩ := body_bind_ok run
    rw [Twin.Body.Kernel.parse.Input.string_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_body] at lookup
    rw [parse.views.Input.spelling_src
      (fun _ hm => by cases Result.ok_injective hm; exact nameMap)
      (fun _ hm => by cases Result.ok_injective hm; exact declMap) closures legal lookup, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ lookup
    replace legal := allReplies_suffix (pre ▸ legal)
  exact (body_lift_ok run).1

/-- Resume a declaration's byte-array literal support check with the same result and input state. -/
theorem parse.Input.byte_array_literal_support_src {s out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.byte_array_literal_support s).eval
      (Twin.Body.Kernel.parse.Input.byte_array_literal_support s).entry q = ok ((r, out), rest)) :
    s.byte_array_literal_support = ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.byte_array_literal_support.eq_body] at run
  rw [parse.Input.byte_array_literal_support.eq_def]
  by_cases cached : s.byte_array_package = true
  · rw [ite_eq_left cached]
    exact (body_lift_ok ((body_dite_pos cached).symm.trans run)).1
  rw [ite_eq_right cached]
  replace run := (body_dite_neg cached).symm.trans run
  obtain ⟨_, spellings, run⟩ := body_bind_lift_ok run
  rw [spellings, bind_ok]
  obtain ⟨deps, mid, scan, run⟩ := body_bind_ok run
  rw [parse.Input.literal_dependencies_src nameMap declMap closures names legal scan, bind_ok]
  cases deps with
  | Err err => exact (body_lift_ok run).1
  | Ok _ =>
    obtain ⟨_, pre⟩ := body_prefix _ _ scan
    have legalScan := allReplies_suffix (pre ▸ legal)
    obtain ⟨known, midKey, lookups, run⟩ := body_bind_ok run
    have knownEq := nbe.Known.resolved_byte_array_literal_support_src nameMap declMap closures legalScan lookups
    dsimp only
    rw [knownEq, bind_ok]
    obtain ⟨_, preKey⟩ := body_prefix _ _ lookups
    have legalKey := allReplies_suffix (preKey ▸ legalScan)
    obtain ⟨_, _, validate, run⟩ := body_bind_ok run
    rw [nbe.canonical_byte_array_package_src packed extra levelArgs levels declMap legalKey validate, bind_ok]
    exact (body_lift_ok run).1

/-- Resume a declaration's string literal support check with the same result and input state. -/
theorem parse.Input.string_literal_support_src {s out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.string_literal_support s).eval
      (Twin.Body.Kernel.parse.Input.string_literal_support s).entry q = ok ((r, out), rest)) :
    s.string_literal_support = ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.string_literal_support.eq_body] at run
  rw [parse.Input.string_literal_support.eq_def]
  by_cases cached : s.string_package = true
  · rw [ite_eq_left cached]
    exact (body_lift_ok ((body_dite_pos cached).symm.trans run)).1
  rw [ite_eq_right cached]
  replace run := (body_dite_neg cached).symm.trans run
  obtain ⟨_, spellings, run⟩ := body_bind_lift_ok run
  rw [spellings, bind_ok]
  obtain ⟨deps, mid, scan, run⟩ := body_bind_ok run
  rw [parse.Input.literal_dependencies_src nameMap declMap closures names legal scan, bind_ok]
  cases deps with
  | Err err => exact (body_lift_ok run).1
  | Ok _ =>
    obtain ⟨_, pre⟩ := body_prefix _ _ scan
    have legalScan := allReplies_suffix (pre ▸ legal)
    obtain ⟨known, midKey, lookups, run⟩ := body_bind_ok run
    have knownEq := nbe.Known.resolved_string_literal_support_src nameMap declMap closures legalScan lookups
    dsimp only
    rw [knownEq, bind_ok]
    obtain ⟨_, preKey⟩ := body_prefix _ _ lookups
    have legalKey := allReplies_suffix (preKey ▸ legalScan)
    obtain ⟨_, _, validate, run⟩ := body_bind_ok run
    rw [nbe.canonical_string_package_src packed extra levelArgs levels declMap legalKey validate, bind_ok]
    exact (body_lift_ok run).1

private theorem byte_array_literal_support_frame {s out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : s.byte_array_literal_support = ok (r, out)) :
    out.t = s.t ∧ out.env = s.env ∧ out.views = s.views := by
  unfold parse.Input.byte_array_literal_support at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨deps, _, h⟩ := bind_eq_ok h
    cases deps with
    | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl, rfl⟩
    | Ok _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | true => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl, rfl⟩
      | false =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl, rfl⟩

private abbrev StringLiteralSeen :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev StringLiteralVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

-- The loop keeps the input's terms, environment and views while checking literal packages.
theorem parse.Input.check_literal_packages_loop_src {s : parse.Input}
    {todo : alloc.vec.Vec U32}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_literal_packages_loop todo s seen).eval
      (Twin.Body.Kernel.parse.Input.check_literal_packages_loop todo s seen).entry q = ok (r, rest)) :
    parse.Input.check_literal_packages_loop todo s seen = ok r := by
  rw [Twin.Body.Kernel.parse.Input.check_literal_packages_loop.eq_body] at run
  let spec (_ : Unit) (p : alloc.vec.Vec U32 × parse.Input × StringLiteralSeen)
      (cursor : Cursor pureSignature) (out : Sum parse.Input (StringLiteralVerdict × parse.Input))
      (tail : Cursor pureSignature) :=
    (∃ pre, cursor = pre ++ tail) ∧ (p.2.1.t = s.t ∧ p.2.1.env = s.env ∧ p.2.1.views = s.views →
      AllReplies (LegalReply pureClosures o) cursor →
        parse.Input.check_literal_packages_loop p.1 p.2.1 p.2.2 = ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (todo, s, seen) q r rest run).2 ⟨rfl, rfl, rfl⟩ legal
  intro _ ⟨todo, input, seen⟩ calls ih cursor out tail run
  refine ⟨member_prefix (fun i a b c d run => (ih i a b c d run).1) _ _ run, ?_⟩
  intro ⟨ht, henv, hviews⟩ legal
  dsimp only at ht henv hviews run ⊢
  rw [parse.Input.check_literal_packages_loop.eq_def]
  obtain ⟨⟨next, todo⟩, pop, run⟩ := bind_lift_ok run
  rw [pop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some e =>
    dsimp only
    obtain ⟨⟨fresh, seen⟩, insert, run⟩ := bind_lift_ok run
    rw [insert, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases new : fresh = true
    · rw [ite_eq_left new]
      replace run := (evalWith_dite_pos new).symm.trans run
      obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
      have storeEq : store = input.t.scope := (Result.ok_injective derefRun).symm
      subst store
      rw [derefRun, bind_ok]
      obtain ⟨node, mid, inspect, run⟩ := bind_body_ok run
      rw [scope_backend.Storage.view_node_src (ht ▸ packed) (ht ▸ extra) legal inspect, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases node
      all_goals dsimp only at run ⊢
      all_goals obtain ⟨step, midStep, stepRun, run⟩ := MBody.evalWith_bind_ok run
      case Str =>
        obtain ⟨⟨verdict, next⟩, _, check, stepRun⟩ := bind_body_ok stepRun
        rw [parse.Input.string_literal_support_src (ht ▸ packed) (ht ▸ extra) (ht ▸ levelArgs)
          (ht ▸ levels) (henv ▸ names) (henv ▸ nameMap) (henv ▸ declMap) (hviews ▸ closures)
          legal check, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok stepRun
        cases Result.ok_injective stepEq
        obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
        cases Result.ok_injective hs2
        obtain ⟨s3, hs3, run⟩ := bind_lift_ok run
        cases Result.ok_injective hs3
        simp only [bind_ok]
        exact (MBody.evalWith_lift_ok run).1
      case ByteArray =>
        obtain ⟨⟨verdict, next⟩, midCheck, check, stepRun⟩ := bind_body_ok stepRun
        have hba := parse.Input.byte_array_literal_support_src (ht ▸ packed) (ht ▸ extra)
          (ht ▸ levelArgs) (ht ▸ levels) (henv ▸ names) (henv ▸ nameMap) (henv ▸ declMap)
          (hviews ▸ closures) legal check
        have ⟨ht', henv', hviews'⟩ := byte_array_literal_support_frame hba
        obtain ⟨_, preCheck⟩ := body_prefix _ _ check
        have legalCheck := allReplies_suffix (preCheck ▸ legal)
        rw [hba, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok stepRun
        cases verdict with
        | Ok _ =>
          cases Result.ok_injective stepEq
          obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
          cases Result.ok_injective hs2
          obtain ⟨s3, hs3, run⟩ := bind_lift_ok run
          cases Result.ok_injective hs3
          simp only [bind_ok]
          exact (ih () (todo, next, seen) _ _ _ (MBody.evalWith_call_ok run)).2
            ⟨ht'.trans ht, henv'.trans henv, hviews'.trans hviews⟩ legalCheck
        | Err _ =>
          cases Result.ok_injective stepEq
          obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
          cases Result.ok_injective hs2
          obtain ⟨s3, hs3, run⟩ := bind_lift_ok run
          cases Result.ok_injective hs3
          simp only [bind_ok]
          exact (MBody.evalWith_lift_ok run).1
      case App | Lam | Pi =>
        obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok stepRun
        rw [stepEq, bind_ok]
        cases Result.ok_injective stepEq
        dsimp only at run ⊢
        obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
        rw [hs2, bind_ok]
        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2
        obtain ⟨s3, hs3, run⟩ := bind_lift_ok run
        cases Result.ok_injective hs3
        simp only [bind_ok]
        exact (ih () (_, input, seen) _ _ _ (MBody.evalWith_call_ok run)).2 ⟨ht, henv, hviews⟩ legal
      case Let =>
        obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok stepRun
        rw [stepEq, bind_ok]
        obtain ⟨_, _, stepEq⟩ := bind_eq_ok stepEq
        obtain ⟨_, _, stepEq⟩ := bind_eq_ok stepEq
        obtain ⟨_, _, stepEq⟩ := bind_eq_ok stepEq
        cases Result.ok_injective stepEq
        obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
        cases Result.ok_injective hs2
        obtain ⟨s3, hs3, run⟩ := bind_lift_ok run
        cases Result.ok_injective hs3
        simp only [bind_ok]
        exact (ih () (_, input, seen) _ _ _ (MBody.evalWith_call_ok run)).2 ⟨ht, henv, hviews⟩ legal
      case Proj =>
        obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok stepRun
        rw [stepEq, bind_ok]
        obtain ⟨_, _, stepEq⟩ := bind_eq_ok stepEq
        cases Result.ok_injective stepEq
        obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
        cases Result.ok_injective hs2
        obtain ⟨s3, hs3, run⟩ := bind_lift_ok run
        cases Result.ok_injective hs3
        simp only [bind_ok]
        exact (ih () (_, input, seen) _ _ _ (MBody.evalWith_call_ok run)).2 ⟨ht, henv, hviews⟩ legal
      all_goals
        obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok stepRun
        rw [stepEq, bind_ok]
        cases Result.ok_injective stepEq
        obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
        cases Result.ok_injective hs2
        obtain ⟨s3, hs3, run⟩ := bind_lift_ok run
        cases Result.ok_injective hs3
        simp only [bind_ok]
        exact (ih () (todo, input, seen) _ _ _ (MBody.evalWith_call_ok run)).2 ⟨ht, henv, hviews⟩ legal
    · rw [ite_eq_right new]
      exact (ih () (todo, input, seen) _ _ _
        (MBody.evalWith_call_ok ((evalWith_dite_neg new).symm.trans run))).2 ⟨ht, henv, hviews⟩ legal

/-- On legal replies the term traversal and its literal-package checks return the source result. -/
theorem parse.Input.check_literal_packages_src {s out : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_literal_packages s root).eval
      (Twin.Body.Kernel.parse.Input.check_literal_packages s root).entry q = ok ((r, out), rest)) :
    s.check_literal_packages root = ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.check_literal_packages.eq_body] at run
  rw [parse.Input.check_literal_packages.eq_def]
  by_cases cached : s.string_package = true
  · rw [ite_eq_left cached]
    exact (body_lift_ok ((body_dite_pos cached).symm.trans run)).1
  rw [ite_eq_right cached]
  replace run := (body_dite_neg cached).symm.trans run
  obtain ⟨seen, seenEq, run⟩ := body_bind_lift_ok run
  obtain ⟨slice, sliceEq, run⟩ := body_bind_lift_ok run
  obtain ⟨loopRes, _, loopRun, run⟩ := body_bind_ok run
  rw [seenEq, bind_ok, sliceEq, bind_ok]
  dsimp only
  rw [parse.Input.check_literal_packages_loop_src packed extra levelArgs levels names
    nameMap declMap closures legal loopRun, bind_ok]
  exact (body_lift_ok run).1

end Leap.Host.Transfer
