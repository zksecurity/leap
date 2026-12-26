import Model.ProofParts
import LeapRefinement.Fixpoint
import Layered.Check.VerifierCalls
import SessionTheory.ListLemmas
import Layered.Stateful.Marks
import Layered.Stateful.HostBridge
import Layered.Check.QueryRead
import Layered.Check.QueryReclose
import Layered.Check.CtorFieldsWF
import Layered.Check.RowNodesCongr
import Layered.Session.DeclsCut
import Layered.Check.StageLit
import Model.Module.Rename
import Layered.Check.QueryRetry
import Layered.Check.Instantiate
import Layered.Check.PooledVerdicts
import Layered.Check.RawReaders
import Layered.Stateful.CallFrames
import Layered.Session.ValidateMap
import Layered.Check.VerifierNatRows

/-!
# Milestone 3 simulation blueprint: queries and inspections (`parse/query.rs`, `parse.rs`)

Decomposes the three query entry points (`whnf_under`, `infer_under`, `is_def_eq_under`) and the
read-only inspections (`get_decl`, `get_level`, `get_node`) into routine lemmas over `Rep`,
`RepFailed`, `Model.Step`, and `Model.Answers`:
- `check_literal_packages` preservation of `Rep` (including `LiteralAdmission` when either package flag
  flips from `false` to `true`);
- `live_known` + `pooled_verdicts` establishing `HolderOK` and `KnownNamesIn` for the query store;
- `parse.query.open` opening `n` λ/let binders and preserving `EnginePhysOK` + `TermsPrefix`;
- `parse.query.check_levels` guaranteeing universe-parameter membership;
- `parse.query.answer` physical frame (on `Ok` and `Err`);
- `parse.query.Input.query_loop0_loop0` on-demand native-verdict loop (combining `answer` with
  the verifier run frame and `rep_phys_after_refused_query`);
- `get_decl`, `get_level`, and `get_node`.

The entry points `whnf_under`, `infer_under` and `is_def_eq_under` run `flush` first; their
simulation theorems are in `Layered.Stateful.Flush`. `query` refuses invalid or duplicate parameters
and free locals (`parse/query.rs`) before `check_literal_packages`, which gives `ps.Nodup`, the
parameter denotations and closedness on the `Ok` path.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Sim Layered.Stateful.HostBridge

namespace Layered.Stateful

/-! ### Query pre-checks and store setup -/

section

open Layered.Session

/-- The table lookup key is the name stored in the declaration, including constructor rows. -/
def NamedDecls (ev : env.Environment) : Prop :=
  ∀ n d, lookupDeclInMap ev.decls n = Result.ok (some d) → d.name = n

theorem namedDecls_of_rows {ev : env.Environment} {rows : U32 → Option env.Decl} (h : EnvRows ev rows) :
    NamedDecls ev := by
  intro n d hit
  exact h.names n d (Result.ok_injective ((h.map n).symm.trans hit))

/-- ASCII literal spelling matches the joined byte vector of the corresponding model name. -/
theorem lit_bv_eq (str : String) (nm : Model.Name)
    (hlen : str.length ≤ 1000) (hascii : ∀ c ∈ str.toList, c.toNat < 128)
    (hbytes : str.toList.map Char.toNat = joinBytes nm) :
    bv (toStr str) = joinBytes nm := by
  unfold bv
  rw [toStr_ascii (lit_fits str hlen) hascii, hbytes]

private theorem admitted_spelling {s : parse.Input} {slots : List (Option U32)}
    (hnt : NameTablesOK s.env)
    (hsup : ∀ slot ∈ slots, ∃ h d, slot = some h ∧ lookupDeclInMap s.env.decls h = Result.ok (some d) ∧
      d.unsafe_ = false ∧ d.«partial» = false) :
    ∀ (nm : Model.Name) (str : String) (slot : Option U32) (idx : Nat),
    synthetic.SPELLINGS.val[idx]? = some (toStr str) →
    slot ∈ slots →
    parse.views.Input.spelling s (toStr str) = Result.ok slot →
    nm ∈ strLitNames → str = nm.toStringWithSep "." false →
    ∃ text h d, SpellingText text ∧ arenaCell s.env.names h.val = some text ∧
      parse.views.Input.spelling s text = Result.ok (some h) ∧
      lookupDeclInMap s.env.decls h = Result.ok (some d) ∧
      d.unsafe_ = false ∧ d.«partial» = false ∧ DenotesName s h nm := by
  intro nm str slot idx hspIdx hslot hsp hmem hstr
  have hfix := strLit_fixed nm hmem
  have hbv : bv (toStr str) = joinBytes nm := hstr.symm ▸ bv_strLit hmem
  obtain ⟨hplain, hne⟩ := Layered.Session.fixed_plain nm hfix
  obtain ⟨h, d, rfl, hdecl, hu, hp⟩ := hsup slot hslot
  have hlookup := (spelling_some_parts hsp).1
  have hcell : arenaCell s.env.names h.val = some (toStr str) :=
    hnt.2.2.2.2.2.1 (toStr str) h hlookup
  exact ⟨toStr str, h, d, ⟨idx, hspIdx⟩, hcell, hsp, hdecl, hu, hp,
    display_denotes hnt hplain hne hcell hbv⟩

theorem byte_array_literal_support_admitted {s out : parse.Input}
    (hnt : NameTablesOK s.env) (named : NamedDecls s.env)
    (hfalse : s.byte_array_package = false)
    (hcall : parse.Input.byte_array_literal_support s = .ok (.Ok (), out)) :
    ByteArrayPackageAdmitted s := by
  unfold parse.Input.byte_array_literal_support at hcall
  rw [hfalse] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hcall
  obtain ⟨r, hr, hcall⟩ := bind_eq_ok hcall
  cases r with
  | Err _ => cases Result.ok_injective hcall
  | Ok u =>
    cases u
    obtain ⟨kn, hkn, hcall⟩ := bind_eq_ok hcall
    obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨_, -, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
    | true =>
      have hsup := byteSchema_supported_safe (t := s.t) (kn := kn) named hb
      unfold nbe.Known.resolved at hkn
      simp only [parse.Input.byte_array_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call] at hkn
      obtain ⟨o0, ho0, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o1, ho1, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o2, ho2, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o3, ho3, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o4, ho4, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o5, ho5, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o6, ho6, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o7, ho7, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o8, ho8, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o9, ho9, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o10, ho10, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o11, ho11, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o12, ho12, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o13, ho13, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o14, ho14, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o15, ho15, hkn⟩ := bind_eq_ok hkn
      iterate 4 obtain ⟨_, _, hkn⟩ := bind_eq_ok hkn
      have hknEq := Result.ok_injective hkn
      subst hknEq
      have finish := admitted_spelling (s := s) hnt hsup
      intro nm hnm
      simp only [Model.byteArrayLitNames, Leap.SessionTheory.byteArrayLiteralNames, List.mem_cons,
        List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish `ByteArray "ByteArray" o2 6 (by rw [spellings_val]; rfl) (by simp) ho2 (by decide) rfl
      · exact finish `ByteArray.mk "ByteArray.mk" o3 7 (by rw [spellings_val]; rfl) (by simp) ho3 (by decide) rfl
      · exact finish `Array "Array" o0 1 (by rw [spellings_val]; rfl) (by simp) ho0 (by decide) rfl
      · exact finish `Array.mk "Array.mk" o1 2 (by rw [spellings_val]; rfl) (by simp) ho1 (by decide) rfl
      · exact finish `UInt8 "UInt8" o4 24 (by rw [spellings_val]; rfl) (by simp) ho4 (by decide) rfl
      · exact finish `UInt8.ofNat "UInt8.ofNat" o5 25 (by rw [spellings_val]; rfl) (by simp) ho5 (by decide) rfl
      · exact finish `List "List" o13 12 (by rw [spellings_val]; rfl) (by simp) ho13 (by decide) rfl
      · exact finish `List.nil "List.nil" o14 14 (by rw [spellings_val]; rfl) (by simp) ho14 (by decide) rfl
      · exact finish `List.cons "List.cons" o15 13 (by rw [spellings_val]; rfl) (by simp) ho15 (by decide) rfl
      · exact finish `Nat "Nat" o6 15 (by rw [spellings_val]; rfl) (by simp) ho6 (by decide) rfl
      · exact finish `Nat.zero "Nat.zero" o7 17 (by rw [spellings_val]; rfl) (by simp) ho7 (by decide) rfl
      · exact finish `Nat.succ "Nat.succ" o8 16 (by rw [spellings_val]; rfl) (by simp) ho8 (by decide) rfl

theorem string_literal_support_admitted {s out : parse.Input}
    (hnt : NameTablesOK s.env) (named : NamedDecls s.env)
    (hfalse : s.string_package = false)
    (hcall : parse.Input.string_literal_support s = .ok (.Ok (), out)) :
    StringPackageAdmitted s := by
  unfold parse.Input.string_literal_support at hcall
  rw [hfalse] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hcall
  obtain ⟨r, hr, hcall⟩ := bind_eq_ok hcall
  cases r with
  | Err _ => cases Result.ok_injective hcall
  | Ok u =>
    cases u
    obtain ⟨kn, hkn, hcall⟩ := bind_eq_ok hcall
    obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨_, -, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
    | true =>
      have hsup := strSchema_supported_safe (t := s.t) (kn := kn) named hb
      unfold nbe.Known.resolved at hkn
      simp only [parse.Input.string_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call] at hkn
      obtain ⟨o0, ho0, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o1, ho1, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o2, ho2, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o3, ho3, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o4, ho4, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o5, ho5, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o6, ho6, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o7, ho7, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o8, ho8, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o9, ho9, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o10, ho10, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o11, ho11, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o12, ho12, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o13, ho13, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o14, ho14, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o15, ho15, hkn⟩ := bind_eq_ok hkn
      iterate 4 obtain ⟨_, _, hkn⟩ := bind_eq_ok hkn
      have hknEq := Result.ok_injective hkn
      subst hknEq
      have finish := admitted_spelling (s := s) hnt hsup
      intro nm hnm
      simp only [Model.strLitNames, Leap.SessionTheory.stringLiteralNames, List.mem_cons,
        List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish `String "String" o9 21 (by rw [spellings_val]; rfl) (by simp) ho9 (by decide) rfl
      · exact finish `String.ofList "String.ofList" o10 22 (by rw [spellings_val]; rfl) (by simp) ho10 (by decide) rfl
      · exact finish `Char "Char" o11 8 (by rw [spellings_val]; rfl) (by simp) ho11 (by decide) rfl
      · exact finish `Char.ofNat "Char.ofNat" o12 9 (by rw [spellings_val]; rfl) (by simp) ho12 (by decide) rfl
      · exact finish `List "List" o13 12 (by rw [spellings_val]; rfl) (by simp) ho13 (by decide) rfl
      · exact finish `List.nil "List.nil" o14 14 (by rw [spellings_val]; rfl) (by simp) ho14 (by decide) rfl
      · exact finish `List.cons "List.cons" o15 13 (by rw [spellings_val]; rfl) (by simp) ho15 (by decide) rfl
      · exact finish `Nat "Nat" o6 15 (by rw [spellings_val]; rfl) (by simp) ho6 (by decide) rfl
      · exact finish `Nat.zero "Nat.zero" o7 17 (by rw [spellings_val]; rfl) (by simp) ho7 (by decide) rfl
      · exact finish `Nat.succ "Nat.succ" o8 16 (by rw [spellings_val]; rfl) (by simp) ho8 (by decide) rfl
      · exact finish `ByteArray "ByteArray" o2 6 (by rw [spellings_val]; rfl) (by simp) ho2 (by decide) rfl
      · exact finish `ByteArray.mk "ByteArray.mk" o3 7 (by rw [spellings_val]; rfl) (by simp) ho3 (by decide) rfl
      · exact finish `Array "Array" o0 1 (by rw [spellings_val]; rfl) (by simp) ho0 (by decide) rfl
      · exact finish `Array.mk "Array.mk" o1 2 (by rw [spellings_val]; rfl) (by simp) ho1 (by decide) rfl
      · exact finish `UInt8 "UInt8" o4 24 (by rw [spellings_val]; rfl) (by simp) ho4 (by decide) rfl
      · exact finish `UInt8.ofNat "UInt8.ofNat" o5 25 (by rw [spellings_val]; rfl) (by simp) ho5 (by decide) rfl

/-- Enabling a package requires a fresh check unless it was already cached. -/
def PackageRise (s : parse.Input) (flags : Bool × Bool) : Prop :=
  ∀ pkg : LiteralPackage, NamedDecls s.env → pkg.flag flags = true →
    pkg.flag (packageFlags s) = true ∨ LiteralPackageAdmitted s pkg.names

def PackageMono (before after : Bool × Bool) : Prop :=
  ∀ pkg : LiteralPackage, pkg.flag before = true → pkg.flag after = true

private theorem byte_support_status {s out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : s.byte_array_literal_support = .ok (r, out)) :
    (r = .Ok () ↔ out.byte_array_package = true) ∧
      (s.byte_array_package = true → out.byte_array_package = true) ∧
      (r ≠ .Ok () → out = s) := by
    have hr := h
    unfold parse.Input.byte_array_literal_support at hr
    unwind hr
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
      refine ⟨?_, ?_, ?_⟩
      · constructor <;> intro hx <;> first | assumption | rfl | contradiction
      · intro hx; first | exact hx | rfl
      · intro hx; first | rfl | exact absurd rfl hx

theorem byte_support_progress {s out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env)
    (h : s.byte_array_literal_support = .ok (r, out)) :
    PackageRise s (packageFlags out) ∧ PackageMono (packageFlags s) (packageFlags out) ∧
    (r = .Ok () → out.byte_array_package = true) ∧ (r ≠ .Ok () → out = s) := by
  have status := byte_support_status h
  obtain ⟨b, rfl⟩ := byte_array_literal_support_package h
  refine ⟨?_, ?_, status.1.mp, status.2.2⟩
  · intro pkg named flag
    cases pkg with
    | str => exact Or.inl flag
    | byteArray =>
      cases hs : s.byte_array_package with
      | true => exact Or.inl hs
      | false =>
        cases status.1.mpr flag
        exact Or.inr (byte_array_literal_support_admitted tables named hs h)
  · intro pkg
    cases pkg with
    | str => exact id
    | byteArray => exact status.2.1

theorem string_support_progress {s out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env)
    (h : s.string_literal_support = .ok (r, out)) :
    PackageRise s (packageFlags out) ∧ PackageMono (packageFlags s) (packageFlags out) ∧
    (r = .Ok () → out.string_package = true) ∧ (r ≠ .Ok () → out = s) := by
  have status : (r = .Ok () → out.string_package = true) ∧ (r ≠ .Ok () → out = s) ∧
      (out = s ∨ (r = .Ok () ∧ s.string_package = false ∧ packageFlags out = (true, true))) := by
    have hr := h
    unfold parse.Input.string_literal_support at hr
    unwind hr
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
      refine ⟨?_, ?_, ?_⟩
      · intro hx; first | assumption | rfl | contradiction
      · intro hx; first | rfl | exact absurd rfl hx
      · first | exact Or.inl rfl | exact Or.inr ⟨rfl, by simp_all, rfl⟩
  refine ⟨?_, ?_, status.1, status.2.1⟩
  · intro pkg named flag
    rcases status.2.2 with same | ⟨rfl, hs, _⟩
    · exact Or.inl (same ▸ flag)
    · have adm := string_literal_support_admitted tables named hs h
      right
      cases pkg with
      | str => exact adm
      | byteArray => exact fun nm m => adm nm (byteArrayLit_strLit _ m)
  · intro pkg enabled
    rcases status.2.2 with same | ⟨_, _, both⟩
    · rwa [same]
    · rw [both]; cases pkg <;> rfl

theorem byte_support_receipt {s out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env) (cached : CachedPackages s.env (packageFlags s))
    (h : s.byte_array_literal_support = .ok (r, out)) :
    out = { s with byte_array_package := out.byte_array_package } ∧
    CachedPackages s.env (packageFlags out) ∧
    PackageRise s (packageFlags out) ∧ PackageMono (packageFlags s) (packageFlags out) := by
  obtain ⟨rise, mono, _, fail⟩ := byte_support_progress tables h
  obtain ⟨b, rfl⟩ := byte_array_literal_support_package h
  refine ⟨rfl, ?_, rise, mono⟩
  by_cases hr : r = .Ok ()
  · subst r
    exact ⟨cached.1, fun _ => byte_support_spelled tables cached.2 h⟩
  · rw [fail hr]; exact cached

theorem string_support_receipt {s out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env) (cached : CachedPackages s.env (packageFlags s))
    (h : s.string_literal_support = .ok (r, out)) :
    out = { s with byte_array_package := out.byte_array_package, string_package := out.string_package } ∧
    CachedPackages s.env (packageFlags out) ∧
    PackageRise s (packageFlags out) ∧ PackageMono (packageFlags s) (packageFlags out) ∧
    (r = .Ok () → out.string_package = true) := by
  obtain ⟨rise, mono, success, fail⟩ := string_support_progress tables h
  obtain ⟨_, _, same⟩ := string_literal_support_package h
  refine ⟨by rw [same], ?_, rise, mono, success⟩
  by_cases hr : r = .Ok ()
  · subst r
    have spelled := string_support_spelled tables cached.1 h
    exact ⟨fun _ => spelled, fun _ nm m => spelled nm (byteArrayLit_strLit _ m)⟩
  · rw [fail hr]; exact cached

/-- A byte literal can update the cache and continue the walk. A string check ends the walk. -/
theorem check_literal_walk :
    ∀ (todo : alloc.vec.Vec U32) (s : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_literal_packages_loop todo s seen = .ok out →
      NameTablesOK s.env → CachedPackages s.env (packageFlags s) →
      litOut out = { s with
        byte_array_package := (litOut out).byte_array_package,
        string_package := (litOut out).string_package } ∧
      CachedPackages s.env (packageFlags (litOut out)) ∧
      PackageRise s (packageFlags (litOut out)) ∧
      PackageMono (packageFlags s) (packageFlags (litOut out)) ∧
      (match out with
       | .inl _ => True
       | .inr (r, out) => r = .Ok () → out.string_package = true) := by
  partial_induct parse.Input.check_literal_packages_loop
  intro loop ih todo s seen out h tables cached
  have stringStep {r mid} (hr : parse.Input.string_literal_support s = .ok (r, mid)) :=
    string_support_receipt tables cached hr
  have byteStep {r mid} (hr : parse.Input.byte_array_literal_support s = .ok (r, mid)) :=
    byte_support_receipt tables cached hr
  unwind h using [stringStep, byteStep]
  all_goals first
    | exact ih _ _ _ _ h tables cached
    | (cases Result.ok_injective h; exact ⟨rfl, cached, fun _ _ f => Or.inl f, fun _ => id, trivial⟩)
    | (cases Result.ok_injective h; assumption)
    | (obtain ⟨same, ready, rise, mono⟩ := byteStep ‹_›
       have more := ih _ _ _ _ h
       rw [same] at more ready rise mono
       obtain ⟨frame, cachedOut, next, nextMono, success⟩ := more tables ready
       refine ⟨frame, cachedOut, ?_, fun pkg h0 => nextMono pkg (mono pkg h0), success⟩
       intro pkg named enabled
       exact (next pkg named enabled).elim (rise pkg named) Or.inr)
    | (obtain ⟨same, ready, rise, mono⟩ := byteStep ‹_›
       cases Result.ok_injective h
       rw [same] at ready rise mono ⊢
       exact ⟨rfl, ready, rise, mono, by intro hr; cases hr⟩)

private theorem rep_package_flags {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (flags : Bool × Bool) (hrep : Rep s k g ctr)
    (cached : CachedPackages s.env flags)
    (admitted : ∀ pkg : LiteralPackage, pkg.flag flags = true → LiteralPackageAdmitted s pkg.names)
    (mono : PackageMono (packageFlags s) flags) :
    Rep { s with byte_array_package := flags.1, string_package := flags.2 } k g ctr := by
  let out := { s with byte_array_package := flags.1, string_package := flags.2 }
  have hx : ArenasExtend s out := ArenasExtend.refl s
  have fp : FingerprintsAgree s out := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun n d h => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact h⟩
  obtain ⟨hfalse, kfalse, phys, rows, marks, caches, jobs⟩ := hrep
  refine ⟨hfalse, kfalse, ?_, ?_, ?_, ?_, ?_⟩
  · reframe_rep phys with [hx, fp]
  · reframe_rep rows with [hx, fp]
  · reframe_rep marks with [hx, fp]
  · have lit : LiteralAdmission out := ⟨cached.1, cached.2, caches.literals.memo⟩
    have spOK : LiteralPackagesOK out := fun pkg =>
      ⟨fun hf => by
        intro nm hnm
        obtain ⟨text, h, d, hst, hcell, hspell, hdecl, hu, hp, hden⟩ := admitted pkg hf nm hnm
        exact ⟨text, h, d, hst, hcell, hspell, hdecl, hu, hp, hden⟩,
       fun e x hdep hcell => mono pkg ((caches.literalPackagesSafe pkg).2 e x hdep hcell)⟩
    have natVis : NatLiteralVisibleOK out := caches.natLitVisible
    have fp' : FingerprintsValidFor out out.fingerprints :=
      caches.fingerprints.mono fp
    reframe_rep caches with [hx, lit, spOK, natVis, fp']
  · reframe_rep jobs with [hx, fp]

private theorem closedClean_literal {N : Nat → Option expr_ast.Node} {F : U32 → Prop}
    {bytes : Prop} {kind : LiteralFamily}
    (closed : ClosedClean N (NodeClean [] True False bytes) F) {e : U32}
    (lit : Layered.Check.CTermHasLiteral (fun u => N u.val) e kind) (seen : F e) :
    match (generalizing := false) kind with | .str => False | .byteArray => bytes := by
  have atNode {u : U32} {nd : expr_ast.Node} (found : N u.val = some nd) (hu : F u) :
      NodeClean [] True False bytes nd ∧ ∀ c ∈ nodeChildren nd, F c := by
    obtain ⟨other, cell, clean, children⟩ := closed u hu
    cases Option.some.inj (cell.symm.trans found)
    exact ⟨clean, children⟩
  induction lit with
  | str h | byteArray h => exact (atNode h seen).1
  | projRecv h _ ih | appL h _ ih | appR h _ ih | lamDom h _ ih | lamBody h _ ih
  | piDom h _ ih | piBody h _ ih | letTy h _ ih | letVal h _ ih | letBody h _ ih =>
    exact ih ((atNode h seen).2 _ (by simp [nodeChildren]))

private theorem check_literal_walk_clean {out : parse.Input} :
    ∀ (todo : alloc.vec.Vec U32) (s : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      parse.Input.check_literal_packages_loop todo s seen = .ok (.inl out) →
      TermStoreOK s.t.u.levels s.t.scope →
      WalkOK (termCell s.t.scope) (NodeClean [] True False (s.byte_array_package = true)) seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (termCell s.t.scope) (NodeClean [] True False (out.byte_array_package = true)) F := by
  partial_induct parse.Input.check_literal_packages_loop
  intro loop ih todo s seen h hw inv
  peel h as ⟨popped, hpop⟩
  obtain ⟨head, rest⟩ := popped
  rcases vec_pop_spec hpop with ⟨rfl, htodo⟩ | ⟨expr, rfl, htodo⟩
  · cases Sum.inl.inj (Result.ok_injective h)
    refine ⟨SetMem seen, fun _ hx => hx, by simp [htodo], ?_⟩
    intro x hx
    obtain ⟨nd, hc, hgood, children⟩ := inv x hx
    exact ⟨nd, hc, hgood, fun c hc => (children c hc).resolve_right (by simp [htodo])⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    peel h as ⟨inserted, hins⟩
    obtain ⟨fresh, seen1⟩ := inserted
    have hm := hashset_insert_mem _ _ _ lawfulEq_u32 hins
    have advance {next : alloc.vec.Vec U32} {self : parse.Input} (terms : self.t = s.t)
        (mono : s.byte_array_package = true → self.byte_array_package = true)
        (restPending : ∀ x ∈ rest.val, x ∈ next.val)
        (newNode : ∃ nd, termCell s.t.scope expr.val = some nd ∧ NodeClean [] True False (self.byte_array_package = true) nd ∧
          ∀ c ∈ nodeChildren nd, SetMem seen1 c ∨ c ∈ next.val)
        (step : loop next self seen1 = .ok (.inl out)) :
        ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
          ClosedClean (termCell s.t.scope) (NodeClean [] True False (out.byte_array_package = true)) F := by
      have oldSeen (x : U32) (hx : SetMem seen x) : SetMem seen1 x := (hm.2.2 x).2 (.inr hx)
      have oldPending (x : U32) (hx : x ∈ todo.val) : SetMem seen1 x ∨ x ∈ next.val := by
        rw [htodo, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun h => .inr (restPending x h)) (fun h => .inl ((hm.2.2 x).2 (.inl h)))
      have inv' : WalkOK (termCell s.t.scope) (NodeClean [] True False (self.byte_array_package = true)) seen1 next.val := by
        intro x hx
        rcases (hm.2.2 x).1 hx with rfl | hx
        · exact newNode
        · obtain ⟨nd, hc, hg, kids⟩ := inv x hx
          refine ⟨nd, hc, ?_, fun c hc => (kids c hc).elim (fun hs => .inl (oldSeen c hs)) (oldPending c)⟩
          cases nd <;> first | exact hg | exact mono hg
      obtain ⟨F, visited, pending, closed⟩ := ih _ _ _ step (by rw [terms]; exact hw) (by rw [terms]; exact inv')
      rw [terms] at closed
      exact ⟨F, fun x hx => visited x (oldSeen x hx),
        fun x hx => (oldPending x hx).elim (visited x) (pending x), closed⟩
    cases fresh
    · apply advance rfl id (fun _ hx => hx) _ h
      obtain ⟨nd, hc, hg, kids⟩ := inv expr (hm.2.1 rfl)
      refine ⟨nd, hc, hg, fun c hc => ?_⟩
      rcases kids c hc with hs | hp
      · exact .inl ((hm.2.2 c).2 (.inr hs))
      · rw [htodo, List.mem_append, List.mem_singleton] at hp
        exact hp.elim Or.inr (fun hc => .inl ((hm.2.2 c).2 (.inl hc)))
    · simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
      obtain ⟨view, hv, h⟩ := bind_eq_ok h
      have hex : ∃ nd, termCell s.t.scope expr.val = some nd := by
        unfold scope_backend.Storage.view_node at hv
        simp only [lift, bind_ok] at hv
        obtain ⟨p, hp, _⟩ := bind_eq_ok hv
        have hcell := hw.store.packed.arenaCell_of_packed_uncached hp
        rw [Layered.Terms.cast_usize_val] at hcell
        obtain ⟨raw, hraw⟩ := hw.decodes expr (hw.store.packed.some_lt hcell)
        exact rawTermDenotes_cell hraw
      obtain ⟨nd, hcell⟩ := hex
      have viewOK := view_node_cell hw.store.packed hw.store.extra hv hcell
      have visit {next : alloc.vec.Vec U32} (clean : NodeClean [] True False (s.byte_array_package = true) nd)
          (hnext : next.val = rest.val ++ nodeChildren nd)
          (step : loop next s seen1 = .ok (.inl out)) :=
        advance rfl id (fun x hx => hnext ▸ List.mem_append_left _ hx)
          ⟨nd, hcell, clean, fun c hc => .inr (hnext ▸ List.mem_append_right _ hc)⟩ step
      cases view <;> simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at viewOK h
      case App | Lam | Pi =>
        subst nd
        peel h as ⟨v1, hv1⟩
        peel h as ⟨v2, hv2⟩
        exact visit trivial (by rw [Leap.Refinement.Models.vec_push_val hv2, Leap.Refinement.Models.vec_push_val hv1]; simp [nodeChildren, List.append_assoc]) h
      case Let =>
        subst nd
        peel h as ⟨v1, hv1⟩
        peel h as ⟨v2, hv2⟩
        peel h as ⟨v3, hv3⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        exact visit trivial (by rw [Leap.Refinement.Models.vec_push_val hv3, Leap.Refinement.Models.vec_push_val hv2, Leap.Refinement.Models.vec_push_val hv1]; simp [nodeChildren, List.append_assoc]) h
      case Proj =>
        subst nd
        peel h as ⟨v1, hv1⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        exact visit (by simp [NodeClean]) (by rw [Leap.Refinement.Models.vec_push_val hv1]; simp [nodeChildren]) h
      case Bound | Free | «Sort» =>
        subst nd
        exact visit trivial (by simp [nodeChildren]) h
      case Const =>
        obtain ⟨_, _, _, _, _, _, rfl, _⟩ := viewOK
        exact visit (by simp [NodeClean]) (by simp [nodeChildren]) h
      case Nat =>
        obtain ⟨_, rfl⟩ := viewOK
        exact visit trivial (by simp [nodeChildren]) h
      case ByteArray =>
        obtain ⟨_, rfl⟩ := viewOK
        peel h as ⟨p, hp⟩
        obtain ⟨r, input⟩ := p
        obtain ⟨bytes, rfl⟩ := byte_array_literal_support_package hp
        cases r <;> simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        · have enabled := (byte_support_status hp).1.mp rfl
          exact advance (next := rest) (self := {s with byte_array_package := bytes}) rfl
            (fun _ => enabled) (fun _ hx => hx)
            ⟨_, hcell, enabled, by simp [nodeChildren]⟩ h
        · cases Result.ok_injective h
      case Str =>
        peel h as ⟨p, hp⟩
        obtain ⟨r, input⟩ := p
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h

/-- Only the two literal package flags can change. Success covers every reachable string and byte array. -/
theorem check_literal_packages_flag {s s' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env) (terms : TermStoreOK s.t.u.levels s.t.scope)
    (named : NamedDecls s.env) (cached : CachedPackages s.env (packageFlags s))
    (admitted : ∀ pkg : LiteralPackage, pkg.flag (packageFlags s) = true → LiteralPackageAdmitted s pkg.names)
    (hcall : parse.Input.check_literal_packages s e = .ok (r, s')) :
    s' = { s with byte_array_package := s'.byte_array_package, string_package := s'.string_package } ∧
    CachedPackages s.env (packageFlags s') ∧
    (∀ pkg : LiteralPackage, pkg.flag (packageFlags s') = true → LiteralPackageAdmitted s pkg.names) ∧
    PackageMono (packageFlags s) (packageFlags s') ∧
    (r = .Ok () → Layered.Check.CTermHasLiteral (fun u => termCell s.t.scope u.val) e .str →
      s'.string_package = true) ∧
    (r = .Ok () → Layered.Check.CTermHasLiteral (fun u => termCell s.t.scope u.val) e .byteArray →
      s'.string_package = true ∨ s'.byte_array_package = true) := by
  unfold parse.Input.check_literal_packages at hcall
  by_cases hs : s.string_package = true
  · simp only [hs, ↓reduceIte] at hcall
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨rfl, cached, admitted, fun _ => id, fun _ _ => hs, fun _ _ => .inl hs⟩
  · simp only [ite_eq_right hs, lift, bind_ok] at hcall
    obtain ⟨seen, hseen, hcall⟩ := bind_eq_ok hcall
    obtain ⟨out, hout, hcall⟩ := bind_eq_ok hcall
    obtain ⟨same, ready, adm, mono, accepted⟩ :=
      check_literal_walk _ _ _ _ hout tables cached
    cases out with
    | inl input =>
      simp only [litOut] at same ready adm mono
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      refine ⟨same, ready, fun pkg f => (adm pkg named f).elim (admitted pkg) id, mono, ?_⟩
      have empty : ∀ x, ¬ SetMem seen x := by
        simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
          std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hseen
        unwind hseen
        (cases Result.ok_injective hseen; simp [SetMem, KernelModel.FiniteMap.empty])
      obtain ⟨F, _, pending, closed⟩ := check_literal_walk_clean _ _ _ hout terms
        (fun x hx => absurd hx (empty x))
      have root := pending e (by change e ∈ [e]; simp)
      exact ⟨fun _ h => False.elim (closedClean_literal closed h root),
        fun _ h => .inr (closedClean_literal closed h root)⟩
    | inr result =>
      obtain ⟨verdict, input⟩ := result
      simp only [litOut] at same ready adm mono
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨same, ready, fun pkg f => (adm pkg named f).elim (admitted pkg) id, mono,
        fun hr _ => accepted hr, fun hr _ => .inl (accepted hr)⟩

theorem check_literal_packages_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.check_literal_packages s e = .ok (r, s')) :
    Rep s' k g ctr ∧ s'.t = s.t ∧ s'.env = s.env ∧
    (r = .Ok () → Layered.Check.CTermHasLiteral (fun u => termCell s.t.scope u.val) e .str →
      s'.string_package = true) := by
  have ⟨_, _, phys, _, _, caches, _⟩ := hrep
  obtain ⟨same, ready, adm, mono, accepted, _⟩ :=
    check_literal_packages_flag phys.core.keys.tables phys.core.terms.store.terms
      (namedDecls_of_rows phys.core.envRows) caches.literals.packages (fun pkg => (caches.literalPackagesSafe pkg).1) hcall
  have framed := rep_package_flags (packageFlags s') hrep ready adm mono
  exact ⟨same.symm ▸ framed, by rw [same], by rw [same], accepted⟩

end

/-- `scope_backend.Storage.has_free_at` is preserved across any `TermArenasExtend` onto a
well-formed packed arena (transports the original-operand no-free guard across query retries). -/
theorem has_free_at_of_extends {s₁ s₂ : scope_backend.Storage} {e : U32} {b : Bool}
    (hw1 : ArenaWF s₁.packed) (hw2 : ArenaWF s₂.packed)
    (hx : TermArenasExtend s₁ s₂)
    (h : scope_backend.Storage.has_free_at s₁ e = .ok b) :
    scope_backend.Storage.has_free_at s₂ e = .ok b := by
  unfold scope_backend.Storage.has_free_at at h ⊢
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨pn, hpn, hf⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hcell : arenaCell s₂.packed (UScalar.cast .Usize e).val = some pn :=
    hx.packed _ _ (hw1.arenaCell_of_packed_uncached hpn)
  rw [hw2.packed_uncached_of_arenaCell hcell, bind_ok]
  exact hf

/-- `live_known` and `pooled_verdicts` produce a `Store` satisfying `StorePhysOK`, `HolderOK`,
and `KnownNamesIn` against `s.env` at `Context::LIVE`. -/
theorem query_store_setup {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {known : nbe.Known}
    {vs : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {st : nbe.Store}
    (hrep : Rep s k g ctr)
    (hknown : parse.Input.live_known s = .ok known)
    (hpool : parse.Input.pooled_verdicts s known = .ok vs)
    (hst : nbe.Store.with_verdicts known vs = .ok st) :
    StorePhysOK st s.t.scope s.env.names ∧
    HolderOK s.t s.env st.verdict_known st.native ∧
    KnownNamesIn known s.env.names := by
  obtain ⟨_, _, phys, _, _, caches, _⟩ := hrep
  obtain ⟨_, _, holder⟩ := query_store_verdicts caches.baseHolder
    (fun st hm => (caches.pool st hm).holder) hknown hpool hst
  refine ⟨storePhysOK_with_verdicts hst, holder, ?_⟩
  have resolutions := knownResolutions_of_live_known hknown
  have bound (n : U32) (hm : some n ∈ knownOptions known) : n.val < arenaLen s.env.names := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    have bound : i < (knownTexts.map toStr).length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simpa [knownOptions, knownTexts] using this
    obtain ⟨txt, htxt⟩ : ∃ txt, (knownTexts.map toStr)[i]? = some txt :=
      ⟨_, List.getElem?_eq_getElem bound⟩
    have read := resolutions i txt (some n) htxt hi
    rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at read
    obtain ⟨_, lookup, ret⟩ := bind_eq_ok read
    cases Result.ok_injective ret
    exact phys.core.keys.tables.1.some_lt (phys.core.keys.tables.2.2.2.2.2.1 _ _ lookup)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro n h <;> exact bound n (by simp [knownOptions, h])

/-! ### `open`, `check_levels`, `answer`, and the query retry loop (`query_loop0_loop0`) -/

private theorem query_local_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ty out : U32} {value : Option U32}
    (phys : EnginePhysOK rows ck.en) (hTy : ty.val < termLen ck.en.t.scope)
    (hVal : ∀ v, value = some v → v.val < termLen ck.en.t.scope)
    (run : check.Checker.local ck ty value none = .ok (out, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ out.val < termLen ck'.en.t.scope := by
  obtain ⟨after, hPrefix, _, bound⟩ := checker_local_terms_phys_frame phys.terms hTy hVal run
  refine ⟨⟨after, ?_⟩, hPrefix, bound⟩
  unfold check.Checker.local at run
  peel run as ⟨pushed, hPush⟩
  obtain ⟨id, en⟩ := pushed
  unfold nbe.Engine.push_local at hPush
  peel hPush as ⟨step, hStep⟩
  peel hPush as ⟨step, hStep⟩
  peel hPush as ⟨step, hStep⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hPush)
  peel run as ⟨node, hNode⟩
  obtain ⟨v, t⟩ := node
  have hNames := (terms_node_phys_frame (nd := .Free _) phys.terms.terms phys.names.tNames trivial hNode).2.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨hNames, phys.names.storeNames, phys.names.envRows, phys.names.envNames, phys.names.keys,
    phys.names.known, phys.names.ctxNames, phys.names.params, phys.names.failureNames⟩

private theorem query_subst_frame {rows : U32 → Option env.Decl} {ck : check.Checker} {t : term.Terms}
    {e out : U32} {locals : alloc.vec.Vec U32}
    (phys : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (hl : ∀ x ∈ locals.val, x.val < termLen ck.en.t.scope)
    (run : term.Terms.subst_many ck.en.t e (alloc.vec.Vec.deref locals) = .ok (out, t)) :
    EnginePhysOK rows { ck.en with t := t } ∧ TermsPrefix ck.en.t t ∧ out.val < termLen t.scope := by
  obtain ⟨ht, hn, hpre, hbound⟩ := terms_subst_many_phys_frame phys.terms.terms phys.names.tNames he
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hl) run
  exact ⟨⟨phys.terms.withTerms ht hpre, phys.names.withTerms hn⟩, hpre, hbound⟩

private theorem query_prefix_bound {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hp : EnginePhysOK rows en) (hp' : EnginePhysOK rows en') (hx : TermsPrefix en.t en'.t)
    {e : U32} (he : e.val < termLen en.t.scope) : e.val < termLen en'.t.scope :=
  Nat.lt_of_lt_of_le he (termLen_le_of_prefix hp.terms.terms.store.terms.store hp'.terms.terms.store.terms.store hx)

private theorem query_view_child_bound {L : verified_arena.Arena level_ast.Univ}
    {sc : scope_backend.Storage} {e : U32} {node : expr_ast.Node}
    (hok : TermStoreOK L sc) (he : e.val < termLen sc) (hc : termCell sc e.val = some node)
    {child : U32} (hm : child ∈ nodeChildren node) : child.val < termLen sc := by
  obtain ⟨_, raw⟩ := hok.decodes e he
  obtain ⟨_, hchild⟩ := Layered.Check.RawTermDenotes.child_raw raw hc hm
  obtain ⟨_, hit⟩ := rawTermDenotes_cell hchild
  exact termCell_some_lt hok.store.packed hit

private theorem query_open_push_frame {rows : U32 → Option env.Decl} {ck after : check.Checker}
    {locals vars : alloc.vec.Vec U32} {q : Usize} {x body : U32}
    (hp : EnginePhysOK rows ck.en) (hl : ∀ x ∈ locals.val, x.val < termLen ck.en.t.scope)
    (hq : q = 0#usize) (hp' : EnginePhysOK rows after.en)
    (hx : TermsPrefix ck.en.t after.en.t) (hbody : body.val < termLen ck.en.t.scope)
    (hNew : x.val < termLen after.en.t.scope) (hPush : alloc.vec.Vec.push locals x = .ok vars) :
    EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
    vars.val.length = locals.val.length + (if q = 0#usize then 1 else 0) ∧
    (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope := by
  refine ⟨hp', hx, by simp [Leap.Refinement.Models.vec_push_val hPush, hq], ?_, query_prefix_bound hp hp' hx hbody⟩
  intro y hy
  rw [Leap.Refinement.Models.vec_push_val hPush, List.mem_append, List.mem_singleton] at hy
  exact hy.elim (fun h => query_prefix_bound hp hp' hx (hl y h)) (fun eq => eq ▸ hNew)

open scoped Model.ProofParts

start_proof query_open_inner_frame {rows : U32 → Option env.Decl} (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
      EnginePhysOK rows ck.en →
      e.val < termLen ck.en.t.scope →
      (∀ x ∈ locals.val, x.val < termLen ck.en.t.scope) →
      match out with
      | .inl (_, after) => EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t
      | .inr (after, vars, body) =>
        EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
        vars.val.length = locals.val.length + (if q = 0#usize then n.val - i.val else 0) ∧
        (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h hp he hl
  by_cases hlt : i < n
  case neg =>
    simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    have hge : n.val ≤ i.val := Nat.le_of_not_gt hlt
    exact ⟨hp, TermsPrefix.refl _, by simp [Nat.sub_eq_zero_of_le hge], hl, he⟩
  simp only [hlt, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨step, hstep, h⟩ := bind_eq_ok h
  suffices result :
    match step with
    | .inr (_, after) => after = ck
    | .inl (after, vars, body) =>
      EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
      vars.val.length = locals.val.length + (if q = 0#usize then 1 else 0) ∧
      (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope by
    cases step with
    | inr err =>
      obtain ⟨msg, after⟩ := err
      change after = ck at result
      subst after
      cases Result.ok_injective h
      exact ⟨hp, TermsPrefix.refl _⟩
    | inl success =>
      obtain ⟨after, vars, body⟩ := success
      obtain ⟨hp', hx, hlen, hl', hb⟩ := result
      have hi := Leap.Refinement.Models.usize_wrapping_succ_val i (show i.val < n.val from hlt) (by scalar_tac)
      have recur := ih _ _ _ _ _ h hp' hb hl'
      cases out with
      | inl err => exact ⟨recur.1, hx.trans recur.2⟩
      | inr success =>
        obtain ⟨post, postVars, postBody⟩ := success
        refine ⟨recur.1, hx.trans recur.2.1, ?_, recur.2.2.2⟩
        rw [recur.2.2.1, hlen]
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte, hi]
          have hi_lt : i.val < n.val := hlt
          omega
        · simp [hq]
  have viewOK := view_node_spec hp.terms.terms.store.terms.store.packed hp.terms.terms.store.terms.store.extra hv
  have childBound {nd : expr_ast.Node} (hc : termCell ck.en.t.scope e.val = some nd)
      {child : U32} (hm : child ∈ nodeChildren nd) : child.val < termLen ck.en.t.scope :=
    query_view_child_bound hp.terms.terms.store.terms he hc hm
  guard_hyp viewOK : _
  guard_hyp childBound : _

resume_proof query_open_inner_frame := by
  cases view
  case Bound | Free | «Sort» | Const | App | Pi | Proj | Nat | Str | ByteArray =>
    iterate 6 peel hstep as ⟨discard, _hDiscard⟩
    cases Result.ok_injective hstep
    rfl
  case' Let ty value body =>
    guard_hyp viewOK : termCell ck.en.t.scope e.val = some (.Let ty value body)
  case' Lam ty body =>
    guard_hyp viewOK : termCell ck.en.t.scope e.val = some (.Lam ty body)

resume_proof query_open_inner_frame := by
  have ht := childBound viewOK (child := ty) (by simp [nodeChildren])
  have hb := childBound viewOK (child := body) (by simp [nodeChildren])
  by_cases hq : q = 0#usize
  · simp only [hq, ↓reduceIte] at hstep
    peel hstep as ⟨sub, hSub⟩
    obtain ⟨ty', t⟩ := sub
    peel hstep as ⟨loc, hLoc⟩
    obtain ⟨x, after⟩ := loc
    peel hstep as ⟨vars, hPush⟩
    cases Result.ok_injective hstep
    obtain ⟨hs, pre, bound⟩ := query_subst_frame hp ht hl hSub
    obtain ⟨hAfter, pre', hNew⟩ := query_local_frame hs bound (by simp) hLoc
    exact query_open_push_frame hp hl hq hAfter (pre.trans pre') hb hNew hPush
  · simp only [hq, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at hstep
    cases Result.ok_injective hstep
    exact ⟨hp, TermsPrefix.refl _, by simp [hq], hl, hb⟩

finish_proof query_open_inner_frame := by
  have ht := childBound viewOK (child := ty) (by simp [nodeChildren])
  have hv := childBound viewOK (child := value) (by simp [nodeChildren])
  have hb := childBound viewOK (child := body) (by simp [nodeChildren])
  by_cases hq : q = 0#usize
  · simp only [hq, ↓reduceIte] at hstep
    peel hstep as ⟨subTy, hSubTy⟩
    obtain ⟨ty', t⟩ := subTy
    peel hstep as ⟨subVal, hSubVal⟩
    obtain ⟨v', t'⟩ := subVal
    peel hstep as ⟨loc, hLoc⟩
    obtain ⟨x, after⟩ := loc
    peel hstep as ⟨vars, hPush⟩
    cases Result.ok_injective hstep
    obtain ⟨p1, pre1, ht'⟩ := query_subst_frame hp ht hl hSubTy
    obtain ⟨p2, pre2, hv'⟩ := query_subst_frame (ck := { ck with en := { ck.en with t := t } }) p1
      (query_prefix_bound hp p1 pre1 hv)
      (fun v hm => query_prefix_bound hp p1 pre1 (hl v hm)) hSubVal
    obtain ⟨hAfter, pre3, hNew⟩ := query_local_frame (ck := { ck with en := { ck.en with t := t' } })
      (value := some v') p2 (query_prefix_bound p1 p2 pre2 ht')
      (fun v h => Option.some.inj h ▸ hv') hLoc
    exact query_open_push_frame hp hl hq hAfter ((pre1.trans pre2).trans pre3) hb hNew hPush
  · simp only [hq, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at hstep
    cases Result.ok_injective hstep
    exact ⟨hp, TermsPrefix.refl _, by simp [hq], hl, hb⟩


private theorem query_open_outer_frame {rows : U32 → Option env.Decl} (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter ck n locals bodies = .ok out →
      EnginePhysOK rows ck.en →
      (∀ e ∈ iter.iter.slice.val.drop iter.iter.i, e.val < termLen ck.en.t.scope) →
      (∀ x ∈ locals.val, x.val < termLen ck.en.t.scope) →
      (∀ x ∈ bodies.val, x.val < termLen ck.en.t.scope) →
      EnginePhysOK rows out.2.en ∧ TermsPrefix ck.en.t out.2.en.t ∧
      (∀ vars es, out.1 = .Ok (vars, es) →
        vars.val.length = locals.val.length +
          (if iter.count = 0#usize ∧ iter.iter.i < iter.iter.slice.val.length then n.val else 0) ∧
        es.val.length = bodies.val.length + (iter.iter.slice.val.length - iter.iter.i) ∧
        (∀ x ∈ vars.val, x.val < termLen out.2.en.t.scope) ∧
        (∀ x ∈ es.val, x.val < termLen out.2.en.t.scope)) := by
  partial_induct parse.query.open_loop0
  intro loop ih iter ck locals bodies out h hp hes hl hb
  peel h as ⟨step, hStep⟩
  obtain ⟨head, next⟩ := step
  rcases Layered.Nbe.Physical.enumerate_next_cases hStep with ⟨hend, rfl⟩ | ⟨hi, rfl, hslice, hindex, hcount⟩
  · cases Result.ok_injective h
    refine ⟨hp, TermsPrefix.refl _, ?_⟩
    intro vars es heq
    cases heq
    have hn : ¬ iter.iter.i < iter.iter.slice.val.length := by omega
    exact ⟨by simp [hn], by simp [Nat.sub_eq_zero_of_le hend], hl, hb⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    peel h as ⟨opened, hop⟩
    have hd := List.drop_eq_getElem_cons hi
    have he := hes _ (by rw [hd]; exact List.mem_cons_self ..)
    have frame := query_open_inner_frame n iter.count _ _ _ _ _ hop hp he hl
    cases opened with
    | inl err =>
      obtain ⟨msg, after⟩ := err
      cases Result.ok_injective h
      exact ⟨frame.1, frame.2, fun _ _ heq => by cases heq⟩
    | inr success =>
      obtain ⟨after, vars, body⟩ := success
      obtain ⟨hp', hx, hlen, hl', hbody⟩ := frame
      peel h as ⟨sub, hSub⟩
      obtain ⟨outBody, t⟩ := sub
      obtain ⟨hp'', hx', hOutBody⟩ := query_subst_frame hp' hbody hl' hSub
      peel h as ⟨bodies', hPush⟩
      have hpre := hx.trans hx'
      have hes' : ∀ e ∈ next.iter.slice.val.drop next.iter.i, e.val < termLen t.scope := by
        intro e hm
        rw [hslice, hindex] at hm
        exact query_prefix_bound hp hp'' hpre (hes e (by rw [hd]; exact List.mem_cons_of_mem _ hm))
      have hNewBodies : ∀ e ∈ bodies'.val, e.val < termLen t.scope := by
        intro e hm
        rw [Leap.Refinement.Models.vec_push_val hPush, List.mem_append, List.mem_singleton] at hm
        exact hm.elim (fun h => query_prefix_bound hp hp'' hpre (hb e h)) (fun eq => eq ▸ hOutBody)
      obtain ⟨hpOut, hxOut, hOut⟩ := ih _ _ _ _ _ h hp'' hes'
        (fun x hx => query_prefix_bound hp' hp'' hx' (hl' x hx)) hNewBodies
      refine ⟨hpOut, hpre.trans hxOut, fun xs es rr => ?_⟩
      obtain ⟨hvars, hbs, hxVars, hxBodies⟩ := hOut xs es rr
      have hNotZero : next.count ≠ 0#usize := by
        intro eq
        rw [eq] at hcount
        have hZero : (0#usize : Usize).val = 0 := rfl
        omega
      refine ⟨?_, ?_, hxVars, hxBodies⟩
      · rw [hvars, hlen]
        have hZero : (0#usize : Usize).val = 0 := rfl
        simp [hNotZero, hi, hZero]
      · rw [hbs, Leap.Refinement.Models.vec_push_val hPush, hslice, hindex]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        omega

/-- `parse.query.open` opens `n` λ/let binders from `es` into `ck`, preserving `EnginePhysOK` and
`TermsPrefix` on both `Ok` and `Err`, with all returned locals and bodies in range of `ck'.en.t`. On an empty `es`
nothing is opened, whatever `n`. -/
theorem query_open_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {es : Slice U32} {n : Usize}
    {r : core.result.Result ((alloc.vec.Vec U32) × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hes : ∀ e ∈ es.val, e.val < termLen ck.en.t.scope)
    (hcall : parse.query.open ck es n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ locals bodies, r = .Ok (locals, bodies) →
      locals.val.length = (if es.val.isEmpty then 0 else n.val) ∧ bodies.val.length = es.val.length ∧
      (∀ v ∈ locals.val, v.val < termLen ck'.en.t.scope) ∧
      (∀ b ∈ bodies.val, b.val < termLen ck'.en.t.scope)) := by
  unfold parse.query.open at hcall
  peel hcall as ⟨it, hit⟩
  peel hcall as ⟨en, hen⟩
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hen
  cases Result.ok_injective hen
  have he := query_open_outer_frame n _ _ _ _ _ hcall hp (by simpa using hes) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new])
  refine ⟨he.1, he.2.1, fun locals bodies eq => ?_⟩
  obtain ⟨hl, hb, hvb, hbb⟩ := he.2.2 locals bodies eq
  refine ⟨?_, ?_, hvb, hbb⟩
  · cases eh : es.val <;> simpa [alloc.vec.Vec.new, eh] using hl
  · simpa [alloc.vec.Vec.new] using hb

/-- Decode a physical handle to the unique model name it denotes, when defined. -/
noncomputable def queryDecodeName (s : parse.Input) (n : U32) : Option Model.Name := by
  classical
  exact if h : ∃ nm, DenotesName s n nm then some (Classical.choose h) else none

/-- A denoted name is the result of decoding its handle. -/
theorem queryDecodeName_of {s : parse.Input} {n : U32} {nm : Model.Name}
    (h : DenotesName s n nm) : queryDecodeName s n = some nm := by
  classical
  unfold queryDecodeName
  split
  · rename_i hex
    exact congrArg some ((Classical.choose_spec hex).functional h)
  · rename_i hn
    exact (hn ⟨nm, h⟩).elim

/-- Read a denoted universe level in an engine over the same term store. -/
theorem queryLevelTree {s : parse.Input} {en : nbe.Engine} (ht : en.t = s.t)
    {l : U32} {u : Model.ULevel} (h : DenotesLevel s l u) :
    PhysLevelTree (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) l u := by
  have cell {p : U32} {raw : level_ast.Univ} (hc : arenaCell s.t.u.levels p.val = some raw) :
      srcLevelsOfWorld (engineWorld en) p.val = some raw := by
    rw [srcLevelsOfWorld_u32]
    change arenaCell en.t.u.levels p.val = some raw
    rwa [ht]
  induction h with
  | zero hc => exact .zero (cell hc)
  | param hc hn => exact .param (cell hc) (queryDecodeName_of hn)
  | succ hc _ ih => exact .succ (cell hc) ih
  | max hc _ _ ih1 ih2 => exact .max (cell hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (cell hc) ih1 ih2

/-- Read a denoted term in an engine over the same term store. -/
theorem queryTermTree {s : parse.Input} {en : nbe.Engine} (ht : en.t = s.t)
    {e : U32} {tm : Model.Term} (h : DenotesTerm s e tm) :
    PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e tm := by
  have cell {p : U32} {raw : expr_ast.Node} (hc : termCell s.t.scope p.val = some raw) :
      nodesOfWorld (engineWorld en) p.val = some raw := by
    rw [nodesOfWorld_u32]
    change termCell en.t.scope p.val = some raw
    rwa [ht]
  induction h with
  | bound hc => exact .bound (cell hc)
  | free hc => exact .free (cell hc)
  | sort hc hl => exact .sort (cell hc) (queryLevelTree ht hl)
  | const hc hn hls => exact .const (cell hc) (queryDecodeName_of hn) (hls.imp fun _ _ h => queryLevelTree ht h)
  | app hc _ _ ih1 ih2 => exact .app (cell hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (cell hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (cell hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (cell hc) ih1 ih2 ih3
  | proj hc hn _ ih => exact .proj (cell hc) (queryDecodeName_of hn) ih
  | natLit hc => exact .natLit (cell hc)
  | strLit hc => exact .strLit (cell hc)
  | byteArrayLit hc => exact .byteArrayLit (cell hc)

/-- `parse.query.check_levels` succeeds only when every universe parameter occurring in the denoted
term `tm` of `root` belongs to the query's parameter list `ps`. Route: `Check.check_levels_sound`, whose
`StoreOK`/`LevelArenaWF` premises come from `htp`. -/
theorem query_check_levels_sound {s : parse.Input} {ck : check.Checker} {root : U32}
    {ps : List Model.Name} {tm : Model.Term}
    (hckT : ck.en.t = s.t) (htp : TermsPhysOK s.t)
    (hps : List.Forall₂ (DenotesName s) ck.en.params.val ps)
    (hroot : DenotesTerm s root tm)
    (hcall : parse.query.check_levels ck root = .ok (.Ok ())) :
    tm.LevelsIn ps := by
  have scope := check_levels_sound (by rw [hckT]; exact htp.store) (by rw [hckT]; exact htp.levels) hcall
  exact physTermTree_levelsIn (hps.imp fun _ _ h => queryDecodeName_of h) (queryTermTree hckT hroot) scope

/-- `parse.query.answer` preserves `EnginePhysOK` and `TermsPrefix` on both `Ok` and `Err`, and
returns an in-range expression handle on `.Ok (.Term res)`. -/
theorem query_answer_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {q : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < termLen ck.en.t.scope
      | .DefEq a b => a.val < termLen ck.en.t.scope ∧ b.val < termLen ck.en.t.scope)
    (hcall : parse.query.answer ck q n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok (.Term res) → res.val < termLen ck'.en.t.scope) := by
  have ofIndex {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
      (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = .ok x) :
      x ∈ v.val := List.mem_of_getElem? (vec_index_usize_val read)
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at hcall
  case DefEq a b =>
    peel hcall as ⟨opened, openRun⟩
    obtain ⟨opened, ck1⟩ := opened
    obtain ⟨hp1, pre1, bounds⟩ := query_open_phys_frame hp
      (by
        intro x mem
        change x ∈ [a, b] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact hq.1
        · cases List.mem_singleton.mp mem
          exact hq.2) openRun
    cases opened with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨hp1, pre1, (fun _ eq => by cases eq)⟩
    | Ok value =>
      obtain ⟨locals, bodies⟩ := value
      peel hcall as ⟨a', readA⟩
      peel hcall as ⟨b', readB⟩
      peel hcall as ⟨answer, defeq⟩
      obtain ⟨answer, ck2⟩ := answer
      obtain ⟨hp2, pre2, _⟩ := checker_defeq_phys_frame hp1 defeq
      cases answer <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall) <;>
        exact ⟨hp2, pre1.trans pre2, (fun _ eq => by cases eq)⟩
  all_goals
    peel hcall as ⟨opened, openRun⟩
    obtain ⟨opened, ck1⟩ := opened
    obtain ⟨hp1, pre1, bounds⟩ := query_open_phys_frame hp
      (by
        intro x mem
        change x ∈ [_] at mem
        cases List.mem_singleton.mp mem
        exact hq) openRun
    cases opened with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨hp1, pre1, (fun _ eq => by cases eq)⟩
    | Ok value =>
      obtain ⟨locals, bodies⟩ := value
      obtain ⟨_, _, localsIn, bodiesIn⟩ := bounds locals bodies rfl
      peel hcall as ⟨body, readBody⟩
      peel hcall as ⟨answer, answerRun⟩
      obtain ⟨answer, ck2⟩ := answer
      have framed := by
        first
        | exact checker_reduce_phys_frame hp1 (bodiesIn _ (ofIndex readBody)) answerRun
        | exact checker_infer_phys_frame hp1 answerRun
      obtain ⟨hp2, pre2, answerIn, _⟩ := framed
      have pre12 := pre1.trans pre2
      cases answer with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨hp2, pre12, (fun _ eq => by cases eq)⟩
      | Ok v =>
        peel hcall as ⟨levels, checkLevels⟩
        cases levels with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨hp2, pre12, (fun _ eq => by cases eq)⟩
        | Ok _ =>
          peel hcall as ⟨empty, isEmpty⟩
          split at hcall
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨hp2, pre12, (fun _ eq => by cases eq; exact answerIn _ rfl)⟩
          · peel hcall as ⟨out, bind⟩
            obtain ⟨result, ck3⟩ := out
            obtain ⟨hp3, pre3, inRange⟩ := checker_bind_phys_frame (vars := alloc.vec.Vec.deref locals) hp2
              (fun u mem => lt_of_lt_of_le (localsIn u (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using mem))
                (termLen_le_of_prefix hp1.terms.terms.store.terms.store hp2.terms.terms.store.terms.store pre2))
              (answerIn v rfl) bind
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨hp3, pre12.trans pre3, (fun _ eq => by cases eq; exact inRange)⟩

section QueryRows

open Layered.Nbe Layered.Session Layered.Stateful.Native Model.Native
open Metalean CategoryTheory
open Metalean.Checker.Value (punitEnv)

/-- Minimal safe-row view of an environment table needed by query soundness:
`envRows` plus completeness and soundness on `Model.logical k.entries`.
Constructed from `FlushInput` + `SafeRowsFor` along the query loop route. -/
structure QuerySafeRows (s : parse.Input) (k : Model.K) (g : RepGhost) : Prop where
  envRows : EnvRows s.env g.rows
  complete : ∀ r ∈ Model.logical k.entries, ∃ h raw, g.rows h = some raw ∧ DenotesRow s raw r
  sound : ∀ h raw, g.rows h = some raw → raw.unsafe_ = false → raw.«partial» = false →
    ∃ r ∈ Model.logical k.entries, DenotesRow s raw r

/-- Every successful name decoding has a physical denotation. -/
theorem queryDecodeName_denotes {s : parse.Input} {h : U32} {nm : Model.Name}
    (read : queryDecodeName s h = some nm) : DenotesName s h nm := by
  classical
  unfold queryDecodeName at read
  split at read
  · rename_i hex
    cases Option.some.inj read
    exact Classical.choose_spec hex
  · cases read

/-- Couple a denoted declaration to its model row in the engine world. -/
theorem queryRowCoupled {s : parse.Input} {en : nbe.Engine} (ht : en.t = s.t)
    {raw : env.Decl} {r : Model.Row} (den : DenotesRow s raw r) :
    PhysRowCoupled (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      (queryDecodeName s) (declInfo raw) r := by
  have kind := den.kind
  have params := den.params.imp fun _ _ h => queryDecodeName_of h
  have ty := queryTermTree ht den.type
  have hu := den.unsafeEq
  have hp := den.partialEq
  cases rawKind : raw.kind <;> cases modelKind : r.kind <;>
    rw [rawKind, modelKind] at kind <;> simp only [DenotesKind] at kind
  all_goals
    refine ⟨params, ty, hu, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try (simp only [declInfo, rawKind, modelKind, reduceCtorEq,
        false_implies, forall_const, implies_true, iff_self]; done)
  case Definition.definition.refine_3 =>
    intro v h eq
    simp only [declInfo, rawKind] at eq
    cases eq
    exact ⟨_, _, modelKind, queryTermTree ht kind.1⟩
  case Definition.definition.refine_4 =>
    intro v h eq
    rw [modelKind] at eq
    cases eq
    exact ⟨_, _, rawKind, queryTermTree ht kind.1⟩
  case Inductive.former.refine_5 =>
    intro np ni ctors rec nst as_ res idx imp isK proj eta large eq
    simp only [declInfo, rawKind] at eq
    cases eq
    obtain ⟨hNp, hNi, hCs, hRec, hNst, hAs, hRes, hIdx, hImp, hK, hProj, hEta, hLarge⟩ := kind
    refine ⟨_, _, _, _, ?_, hCs.imp (fun _ _ h => queryDecodeName_of h),
      hAs.imp (fun _ _ h => queryDecodeName_of h), queryLevelTree ht hRes, queryLevelTree ht hIdx⟩
    simpa only [hNp, hNi, hRec, hNst, hImp, hK, hProj, hEta, hLarge] using modelKind
  case Constructor.ctor.refine_6 =>
    intro ind np nf eq
    simp only [declInfo, rawKind] at eq
    cases eq
    exact ⟨_, by simpa only [kind.2.1, kind.2.2] using modelKind, queryDecodeName_of kind.1⟩
  case Constructor.ctor.refine_7 =>
    intro ind np nf eq
    rw [modelKind] at eq
    cases eq
    exact ⟨_, _, _, rawKind, queryDecodeName_of kind.1, kind.2⟩
  case Recursor.recursor.refine_8 =>
    intro np ni nm nmin rules k ind eq
    simp only [declInfo, rawKind] at eq
    cases eq
    obtain ⟨hNp, hNi, hNm, hNmin, hRules, hK, hInd⟩ := kind
    refine ⟨_, _, ?_, queryDecodeName_of hInd, hRules.imp fun _ _ h =>
      ⟨queryDecodeName_of h.1, h.2.1, queryTermTree ht h.2.2⟩⟩
    simpa only [hNp, hNi, hNm, hNmin, hK] using modelKind
  case Quot.quotient.refine_9 =>
    intro str eq
    simp only [declInfo, rawKind] at eq
    cases eq
    refine ⟨_, _, _, modelKind, ?_⟩
    unfold quotKindOfStr? at kind
    split at kind <;> cases kind <;> simp

/-- A declaration in a well-formed engine has closed type, value and rule bodies. -/
theorem queryRowsNoFree {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hEnv : EnvOK en.t en.env en.context rows) {h : U32} {d : Layered.Nbe.DeclInfo}
    (hit : (engineWorld en).decl h = some d) :
    Layered.Nbe.NoFree (engineWorld en).node d.ty ∧
      (∀ val hints, d.kind = .Definition val hints → Layered.Nbe.NoFree (engineWorld en).node val) ∧
      (∀ np ni nm nmin rules k ind r', d.kind = .Recursor np ni nm nmin rules k ind →
        r' ∈ rules.val → Layered.Nbe.NoFree (engineWorld en).node r'.rhs) := by
  obtain ⟨raw, hraw, rfl⟩ := engineWorld_decl_some hEnv.table hit
  exact ⟨Layered.Check.TermClosed.noFree (hEnv.tyClosed h raw hraw),
    fun v hs hk => Layered.Check.TermClosed.noFree (hEnv.valueClosed h raw v hs hraw hk).toTermClosed,
    fun np ni nm nmin rules k ind r hk hr =>
      Layered.Check.TermClosed.noFree (hEnv.rhsClosed h raw np ni nm nmin rules k ind r hraw hk hr)⟩

/-- An engine level read agrees with evaluation over its source arena. -/
theorem queryLevelsAgree {en : nbe.Engine} {l : U32} {u : Layered.Nbe.Lvl}
    (read : (engineWorld en).level l = some u) : Layered.Nbe.RawUnivEval (srcLevelsOfWorld (engineWorld en)) l u := by
  have cell {p : U32} {raw : level_ast.Univ} (hit : arenaCell en.t.u.levels p.val = some raw) :
      srcLevelsOfWorld (engineWorld en) p.val = some raw := (srcLevelsOfWorld_u32 _ _).trans hit
  have eval := engineWorld_level.mp read
  clear read
  induction eval with
  | zero h => exact .zero (cell h)
  | param h => exact .param (cell h)
  | succ h _ ih => exact .succ (cell h) ih
  | max h _ _ ih1 ih2 => exact .max (cell h) ih1 ih2
  | imax h _ _ ih1 ih2 => exact .imax (cell h) ih1 ih2

/-- The five reserved slots are safe whenever their spelling resolutions are safe. -/
theorem knownReservedSafe {W : Layered.Nbe.World} {gen : Layered.Nbe.GenContextC}
    (knownEq : Layered.Nbe.GenKnownMatch W gen)
    (reserved : ∀ {sp : Model.Name}, sp ∈ fixedSpellings →
      toStr (sp.toStringWithSep "." false) ∈ reservedTexts →
      ∀ {h d}, gen.resolve sp = some h → W.decl h = some d → d.Safe) :
    (∀ n d, W.known.nat = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.nat_zero = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.nat_succ = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.bool_true = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.bool_false = some n → W.decl n = some d → d.Safe) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ hk hd => reserved (sp := `Nat) (by decide) (by change toStr "Nat" ∈ reservedTexts; simp [reservedTexts]) (knownEq.nat.symm.trans hk) hd
  · exact fun _ _ hk hd => reserved (sp := `Nat.zero) (by decide) (by change toStr "Nat.zero" ∈ reservedTexts; simp [reservedTexts]) (knownEq.nat_zero.symm.trans hk) hd
  · exact fun _ _ hk hd => reserved (sp := `Nat.succ) (by decide) (by change toStr "Nat.succ" ∈ reservedTexts; simp [reservedTexts]) (knownEq.nat_succ.symm.trans hk) hd
  · exact fun _ _ hk hd => reserved (sp := `Bool.true) (by decide) (by change toStr "Bool.true" ∈ reservedTexts; simp [reservedTexts]) (knownEq.bool_true.symm.trans hk) hd
  · exact fun _ _ hk hd => reserved (sp := `Bool.false) (by decide) (by change toStr "Bool.false" ∈ reservedTexts; simp [reservedTexts]) (knownEq.bool_false.symm.trans hk) hd

/-- Expression denotation depends on level cells only at handles representable by the checker. -/
theorem queryExprDenotesLevels {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {src₀ src₁ : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} (hS : ∀ l : U32, src₁ l.val = src₀ l.val)
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes src₀ ps hnodup Ξ φ e t) :
    ExprDenotes E K B nodes src₁ ps hnodup Ξ φ e t := by
  have levels {l : U32} {u : Level ps.length} (h : UnivDenotes src₀ ps hnodup l u) :
      UnivDenotes src₁ ps hnodup l u := by
    obtain ⟨r, hr, hden⟩ := h
    exact ⟨r, rawUnivDenotes_congr_u32 hS hr, hden⟩
  induction h with
  | bound hlt hc => exact .bound hlt hc
  | free hc hφ => exact .free hc hφ
  | sort hc hu => exact .sort hc (levels hu)
  | const hc hres hco hus hden => exact .const hc hres hco (hus.imp fun _ _ h => levels h) hden
  | app hc _ _ ih1 ih2 => exact .app hc ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam hc ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi hc ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE hc ih1 ih2 ih3
  | natLit hc hlit => exact .natLit hc hlit
  | strLit hc hlit => exact .strLit hc hlit
  | byteArrayLit hc hlit => exact .byteArrayLit hc hlit
  | proj hc hres hco hdec hcu hlt hf _ hty hst hgp ih =>
    exact .proj hc hres hco hdec hcu hlt hf ih hty hst hgp

private theorem queryRowWithCells {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node}
    {src : Nat → Option level_ast.Univ}
    (hN : ∀ u : U32, nodes u.val = L.nodes u.val)
    (hGrow : ∀ i nd, L.nodes i = some nd → nodes i = some nd)
    (hS : ∀ u : U32, src u.val = L.srcLevels u.val)
    {d : DeclInfo} {occ : Occurrence} (row : RowReadsAsC L d occ) :
    RowReadsAsC { L with nodes := nodes, srcLevels := src } d occ := by
  obtain ⟨rc, nd, ty, u, coord, read, proj, typed, den, body, former, ctor, recursor, quot⟩ := row
  refine ⟨rc, nd, ty, u, coord, queryExprDenotesLevels hS (read.mono_nodes hGrow),
    proj.mono_nodes hGrow, typed, den, ?_, ?_, ?_, ?_, quot⟩
  · intro v hints shape safe
    obtain ⟨vt, read, proj, typing, eq⟩ := body v hints shape safe
    exact ⟨vt, queryExprDenotesLevels hS (read.mono_nodes hGrow), proj.mono_nodes hGrow, typing, eq⟩
  · intro np ni ctors rec nst all res idx imp isK proj eta large shape
    obtain ⟨ι, η, ss, dec, co, decor, pn, ins, alls, ctors, noRec, exchange, pred, projOK, etaOK, ul, eq, ev, den⟩ :=
      former np ni ctors rec nst all res idx imp isK proj eta large shape
    exact ⟨ι, η, ss, dec, co, decor, pn, ins, alls, ctors, noRec, exchange, pred, projOK, etaOK, ul, eq,
      rawUnivEval_congr_u32 hS ev, den⟩
  · intro ind np nf shape
    obtain ⟨ι, η, ss, c, oi, coord, resolves, ico, p, f, tele⟩ := ctor ind np nf shape
    refine ⟨ι, η, ss, c, oi, coord, resolves, ico, p, f, fun hz hc hi dec hdec => ?_⟩
    obtain ⟨eq, hTele⟩ := tele hz hc hi dec hdec
    exact ⟨eq, writtenCtorTele_of_nodes (fun h => by simp only [Layered.Session.nodesV, Layered.Session.index, hN h]) hTele⟩
  · intro np ni nm nmin rules k ind shape
    obtain ⟨ι, η, ss, dec, oi, len, co, decor, resolves, ico, p, i, m, mm, K, rule⟩ :=
      recursor np ni nm nmin rules k ind shape
    refine ⟨ι, η, ss, dec, oi, len, co, decor, resolves, ico, p, i, m, mm, K, ?_⟩
    intro _ _ r mem
    obtain ⟨c, oc, rhs, fields, resolve, ctorCoord, read, proj, type, eq⟩ := rule r mem
    exact ⟨c, oc, rhs, fields, resolve, ctorCoord,
      queryExprDenotesLevels hS (read.mono_nodes hGrow), proj.mono_nodes hGrow, type, eq⟩

/-- Transport world agreement to an extending node arena and matching level cells at checker handles. -/
theorem queryAgreeWithCells {W : Layered.Nbe.World} {gen : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node} {src : Nat → Option level_ast.Univ}
    (agree : WorldAgreesC W gen K L)
    (hN : ∀ u : U32, nodes u.val = L.nodes u.val)
    (hGrow : ∀ i nd, L.nodes i = some nd → nodes i = some nd)
    (hS : ∀ u : U32, src u.val = L.srcLevels u.val) :
    WorldAgreesC W gen K { L with nodes := nodes, srcLevels := src } :=
  { declSound := fun n d occ read eq => queryRowWithCells hN hGrow hS (agree.declSound n d occ read eq)
    resolveSafe := agree.resolveSafe
    resolvesSafeFoot := agree.resolvesSafeFoot
    spellingsAgree := agree.spellingsAgree
    knownMatch := agree.knownMatch
    nodesAgree := fun e nd h => (hN e).trans (agree.nodesAgree e nd h)
    nodesAgreeInv := fun e nd h => agree.nodesAgreeInv e nd ((hN e).symm.trans h)
    ctorCoordKind := agree.ctorCoordKind
    srcLevelsAgree := fun l u h => (hS l).trans (agree.srcLevelsAgree l u h)
    levelsAgree := fun l u h => rawUnivEval_congr_u32 hS (agree.levelsAgree l u h)
    reservedBuiltins := agree.reservedBuiltins
    nativeSound := agree.nativeSound
    byteOpSound := agree.byteOpSound
    strProjSound := agree.strProjSound
    propProjMotiveOK := agree.propProjMotiveOK }

/-- Reserved safety at the world read off a pass's terms. -/
theorem _root_.Layered.Check.QueryState.nat {rows : U32 → Option env.Decl} {ev : env.Environment} {kn : nbe.Known}
    {t : term.Terms} {s : nbe.Store} (st : QueryState rows ev kn t s)
    (hK : nbe.Known.new ev synthetic.Context.LIVE = Result.ok kn) :
    ∀ m, (staticWorld t ev synthetic.Context.LIVE kn).authorized m →
      Layered.Nbe.Physical.NatReservedOK (staticWorld t ev synthetic.Context.LIVE kn) := by
  intro m auth
  exact auth.natReservedOK st.env (knownOK_live hK)

end QueryRows

section QueryBacking

local macro "query_key_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  simp_all only [NamesKey.of, NamesKey.mk.injEq, and_self]))

private theorem queryReduceKey {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.reduce ck e = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.reduce at run
  wind_using run [engine_eval_term_keeps_key, engine_weak_head_keeps_key, engine_read_back_keeps_key]
  all_goals query_key_return run

private theorem queryInferKey {ck ck' : check.Checker} {e : U32} {checked : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.infer ck e checked = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.infer at run
  wind_using run [engine_infer_term_keeps_key, engine_read_back_keeps_key]
  all_goals query_key_return run

private theorem queryDefEqKey {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (run : check.Checker.defeq ck a b = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.defeq at run
  wind_using run [engine_eval_term_keeps_key, engine_types_agree_keeps_key]
  all_goals query_key_return run

private theorem queryCheckerLocalKey {ck ck' : check.Checker} {ty e : U32} {value binder : Option U32}
    (run : check.Checker.local ck ty value binder = .ok (e, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.local nbe.Engine.push_local at run
  wind_using run []
  all_goals query_key_return run

private def queryOpenInnerChecker :
    (error_ast.Error error.Diagnostic × check.Checker) ⊕ (check.Checker × alloc.vec.Vec U32 × U32) →
      check.Checker
  | .inl out => out.2
  | .inr out => out.1

private theorem queryOpenInnerKey (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) (out),
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
        NamesKey.of (queryOpenInnerChecker out).en = NamesKey.of ck.en := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h
  by_cases inRange : i < n
  · simp only [inRange, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨node, readNode, h⟩ := bind_eq_ok h
    obtain ⟨step, call, h⟩ := bind_eq_ok h
    have backing : (match step with | .inl out => NamesKey.of out.1.en | .inr out => NamesKey.of out.2.en) =
        NamesKey.of ck.en := by
      cases node
      case Lam ty body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          have kept := queryCheckerLocalKey addLocal
          exact kept
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          rfl
      case Let ty rhs body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨sub, substValue⟩
          obtain ⟨value, t1⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          have kept := queryCheckerLocalKey addLocal
          exact kept
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          rfl
      all_goals
        iterate 6 peel call as ⟨discard, _ignored⟩
        cases Result.ok_injective call
        rfl
    cases step with
    | inl state =>
      obtain ⟨ck1, ls, body⟩ := state
      exact (ih ck1 ls body _ out h).trans backing
    | inr err =>
      cases Result.ok_injective h
      exact backing
  · simp only [inRange, ↓reduceIte] at h
    cases Result.ok_injective h
    rfl

private theorem queryOpenKey {ck ck' : check.Checker} {args : Slice U32} {n : Usize} {r}
    (run : parse.query.open ck args n = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  have outer (n : Usize) :
      ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
        (locals bodies : alloc.vec.Vec U32) (out),
        parse.query.open_loop0 iter ck n locals bodies = .ok out → NamesKey.of out.2.en = NamesKey.of ck.en := by
    partial_induct parse.query.open_loop0
    intro loop ih iter ck locals bodies out h
    peel h as ⟨read, _ignored⟩
    obtain ⟨next, iter'⟩ := read
    cases next with
    | none =>
      cases Result.ok_injective h
      rfl
    | some index =>
      obtain ⟨q, id⟩ := index
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      peel h as ⟨step, inner⟩
      have innerBacking := queryOpenInnerKey n q ck locals id _ step inner
      cases step with
      | inl err =>
        obtain ⟨_, _⟩ := err
        cases Result.ok_injective h
        exact innerBacking
      | inr state =>
        obtain ⟨ck1, ls, t⟩ := state
        peel h as ⟨built, subst⟩
        obtain ⟨e, terms⟩ := built
        peel h as ⟨bs, _ignored⟩
        exact (ih iter' { ck1 with en := { ck1.en with t := terms } } ls bs out h).trans innerBacking
  unfold parse.query.open at run
  peel run as ⟨i, _ignored⟩
  peel run as ⟨it, _ignored⟩
  exact outer n it ck _ _ _ run

private theorem queryBindKey {ck ck' : check.Checker} {args : Slice U32} {b w : U32} {useLam : Bool}
    (run : check.Checker.bind ck args b useLam = .ok (w, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.bind at run
  obtain ⟨first, -, run⟩ := bind_eq_ok run
  obtain ⟨last, -, run⟩ := bind_eq_ok run
  obtain ⟨branch, front, run⟩ := bind_eq_ok run
  cases branch with
  | inl _ =>
    obtain ⟨iter, -, run⟩ := bind_eq_ok run
    obtain ⟨rev, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨t, body⟩, -, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    rfl
  | inr out =>
    cases Result.ok_injective run
    cases first with
    | none => cases Result.ok_injective front
    | some first =>
      obtain ⟨mid, step, front⟩ := bind_eq_ok front
      cases mid with
      | inl _ => cases Result.ok_injective front
      | inr got =>
        cases Result.ok_injective front
        cases last with
        | none => cases Result.ok_injective step
        | some last =>
          obtain ⟨consecutive, -, step⟩ := bind_eq_ok step
          cases consecutive with
          | false => cases Result.ok_injective step
          | true =>
            simp only [↓reduceIte] at step
            wind_using step []
            cases Result.ok_injective step
            rfl

private theorem queryAnswerKey {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (run : parse.query.answer ck q n = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at run <;>
    wind_using run [queryOpenKey, queryReduceKey, queryInferKey, queryDefEqKey, queryBindKey]
  all_goals query_key_return run

private theorem queryBackingRefl (t : term.Terms) : TermsBackingKept t t := by
  simp [TermsBackingKept]

/-! Universe substitution and rebinding update term caches and append to the arenas. -/

private def UniverseBacking (a : verified_arena.Arena level_ast.Univ)
    (h : verified_interner.Interner level_ast.Univ U32) (b : verified_arena.Arena level_ast.Univ)
    (k : verified_interner.Interner level_ast.Univ U32) : Prop :=
  b.leases = a.leases ∧ b.base = a.base ∧ k.leases = h.leases ∧ k.base.flat = h.base.flat

private theorem UniverseBacking.refl (a : verified_arena.Arena level_ast.Univ)
    (h : verified_interner.Interner level_ast.Univ U32) : UniverseBacking a h a h :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem UniverseBacking.trans {a b c : verified_arena.Arena level_ast.Univ}
    {h j k : verified_interner.Interner level_ast.Univ U32}
    (ab : UniverseBacking a h b j) (bc : UniverseBacking b j c k) : UniverseBacking a h c k := by
  obtain ⟨a1, a2, a3, a4⟩ := ab
  obtain ⟨b1, b2, b3, b4⟩ := bc
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩

private theorem terms_backing_of_universes {t t' : term.Terms}
    (keep : UniverseBacking t.u.levels t.u.map t'.u.levels t'.u.map)
    (scope : t'.scope = t.scope) :
    TermsBackingKept t t' ∧ Layered.Session.TermsFlatBasesKept t t' := by
  obtain ⟨levelLease, levelBase, mapLease, mapFlat⟩ := keep
  refine ⟨?_, ?_⟩
  · simp [TermsBackingKept, scope, levelLease, levelBase, mapLease, mapFlat]
  · exact ⟨congrArg (·.packed.base.flat) scope, congrArg (·.extra.base.flat) scope,
      congrArg (·.level_args.base.flat) scope, congrArg (·.wide_masks.base.flat) scope,
      congrArg (·.nats.base.flat) scope, congrArg (·.strs.base.flat) scope,
      congrArg (·.byte_arrays.base.flat) scope, congrArg (·.free_bounds.base.flat) scope, congrArg storage.Base.flat levelBase, mapFlat⟩

private theorem level_intern_universe_backing {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (call : verified_level_store.intern a m n = .ok (o, a', m')) :
    UniverseBacking a m a' m' := by
  obtain ⟨aLeases, aBase, mLeases, _⟩ := level_intern_backing call
  exact ⟨aLeases, aBase, mLeases, Layered.Session.level_store_intern_flat call⟩

private theorem backing_of_store_eq {a b : term.Terms}
    (scope : b.scope = a.scope) (levels : b.u = a.u) : TermsBackingKept a b := by
  simp [TermsBackingKept, scope, levels]

open Lean Elab Tactic Meta in
private def chainTermFrame (frame same trans : Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let type := (← instantiateMVars (← goal.getType)).consumeMData
  unless type.getAppFn == frame && type.getAppNumArgs == 2 do
    throwError "expected a term backing goal, got {type}"
  let #[src, dst] := type.getAppArgs | throwError "expected endpoints"
  let mut facts := #[]
  for d in ← getLCtx do
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.getAppFn == frame && ty.getAppNumArgs == 2 then
      let args := ty.getAppArgs
      facts := facts.push (args[0]!, args[1]!, d.toExpr)
  let bridge (a b : Expr) : MetaM (Option Expr) := do
    let ascope ← mkAppM ``term.Terms.scope #[a]
    let bscope ← mkAppM ``term.Terms.scope #[b]
    let au ← mkAppM ``term.Terms.u #[a]
    let bu ← mkAppM ``term.Terms.u #[b]
    let sameScope ← withReducible (isDefEq ascope bscope)
    let sameUniverses ← withReducible (isDefEq au bu)
    if sameScope && sameUniverses then
      return some (← mkAppOptM' same #[some a, some b,
        some (← mkEqRefl ascope), some (← mkEqRefl au)])
    return none
  let rec search (src : Expr) (used : Array Expr) (fuel : Nat) : MetaM (Option Expr) := do
    if let some proof ← bridge src dst then return some proof
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      for (a, b, step) in facts do
        if !used.contains step then
          if let some head ← bridge src a then
            if let some tail ← search b (used.push step) fuel then
              let middle ← mkAppM' trans #[head, step]
              return some (← mkAppM' trans #[middle, tail])
      return none
  let some proof ← search src #[] facts.size | throwError "the recorded calls do not connect {src} to {dst}"
  goal.assign proof
  replaceMainGoal []

open Lean Elab Tactic Meta in
local elab "chain_term_backing" : tactic =>
  chainTermFrame (mkConst ``TermsBackingKept) (mkConst ``backing_of_store_eq)
    (mkConst ``TermsBackingKept.trans)

local macro "term_backing_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  chain_term_backing))

private theorem max_level_backing {a h x y o b k} (call : verified_level_store.make_max a h x y = Result.ok (o, b, k)) :
    UniverseBacking a h b k := by
  unfold verified_level_store.make_max at call
  repeat' split at call
  all_goals first | exact level_intern_universe_backing call | cases Result.ok_injective call; exact UniverseBacking.refl _ _

private theorem imax_level_backing {a h x y o b k} (call : verified_level_store.make_imax a h x y = Result.ok (o, b, k)) :
    UniverseBacking a h b k := by
  unfold verified_level_store.make_imax at call
  repeat' split at call
  all_goals try (cases Result.ok_injective call; exact UniverseBacking.refl _ _)
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · exact max_level_backing call
  · exact level_intern_universe_backing call

private theorem level_substitute_backing (ps us : Slice U32) : ∀ a h i out,
    verified_level_subst.substitute a h i ps us = Result.ok out → UniverseBacking a h out.2.1 out.2.2 := by
  partial_induct verified_level_subst.substitute
  intro sub ih a h i out call
  rcases out with ⟨o, b, k⟩
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨node, _, call⟩ := bind_eq_ok call
  obtain ⟨path, choose, call⟩ := bind_eq_ok call
  cases node with
  | Zero => cases Result.ok_injective choose; cases Result.ok_injective call; exact UniverseBacking.refl _ _
  | Param n =>
    obtain ⟨v, _, choose⟩ := bind_eq_ok choose
    cases v <;> cases Result.ok_injective choose <;> cases Result.ok_injective call <;> exact UniverseBacking.refl _ _
  | Succ j =>
    obtain ⟨⟨idx, a1, h1⟩, left, choose⟩ := bind_eq_ok choose
    cases idx with
    | none => cases Result.ok_injective choose; cases Result.ok_injective call; exact ih _ _ _ _ left
    | some v =>
      obtain ⟨⟨_, _, _⟩, intern, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases Result.ok_injective call
      exact (ih _ _ _ _ left).trans (level_intern_universe_backing intern)
  | Max x y | IMax x y =>
    cases Result.ok_injective choose
    obtain ⟨⟨v, a1, h1⟩, left, call⟩ := bind_eq_ok call
    have first := ih _ _ _ _ left
    cases v with
    | none => cases Result.ok_injective call; exact first
    | some u =>
      obtain ⟨⟨w, a2, h2⟩, right, call⟩ := bind_eq_ok call
      have both := first.trans (ih _ _ _ _ right)
      cases w with
      | none => cases Result.ok_injective call; exact both
      | some v => first | exact both.trans (max_level_backing call) | exact both.trans (imax_level_backing call)

/-- Substituting a level preserves the term scope, leases and exact flat bases. -/
theorem terms_subst_level_packed_backing {t b : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.subst_level t e ps us = .ok (i, b)) :
    b.scope = t.scope ∧ TermsBackingKept t b ∧ Layered.Session.TermsFlatBasesKept t b := by
  unfold term.Terms.subst_level at call
  obtain ⟨⟨_, _⟩, sub, call⟩ := bind_eq_ok call
  unfold term.Universes.subst_level at sub
  dsimp only at sub
  split at sub
  · obtain ⟨⟨_, _, _⟩, run, sub⟩ := bind_eq_ok sub
    obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    cases Result.ok_injective sub
    cases Result.ok_injective call
    exact ⟨rfl, terms_backing_of_universes (level_substitute_backing _ _ _ _ _ _ run) rfl⟩
  · obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    exact (fail_not_ok sub).elim

private theorem subst_level_backing' {t : term.Terms} {e : U32} {ps us : Slice U32} {r : U32 × term.Terms}
    (call : term.Terms.subst_level t e ps us = Result.ok r) : TermsBackingKept t r.2 :=
  (terms_subst_level_packed_backing (i := r.1) call).2.1

private theorem subst_levels_loop_backing (ps us : Slice U32) :
    ∀ iter t v (out : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t v = Result.ok out →
      TermsBackingKept t out.1 := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t v out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact queryBackingRefl _
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    exact (terms_subst_level_packed_backing sub).2.1.trans (ih next t' v' out call)

private theorem subst_levels_backing {t : term.Terms} {ls ps us : Slice U32}
    {r : expr_ast.universe_args.UniverseArgs × term.Terms}
    (call : term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok r) : TermsBackingKept t r.2 := by
  unfold term.Terms.instantiate_levels.subst_levels at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨t1, v1⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact subst_levels_loop_backing ps us iter t _ (t1, v1) loop

private theorem term_node_arena_backing' {t : term.Terms} {nd : expr_ast.Node} {r : U32 × term.Terms}
    (call : term.Terms.node t nd = Result.ok r) : TermsBackingKept t r.2 :=
  (terms_node_backing (e := r.1) call).2

private theorem instantiate_go_backing (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = Result.ok out →
      TermsBackingKept t out.2.1 := by
  partial_induct term.Terms.instantiate_levels.go
  intro go ih t e cache out h
  obtain ⟨store, -, h⟩ := bind_eq_ok h
  obtain ⟨poly, -, h⟩ := bind_eq_ok h
  cases poly with
  | false =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨hit, -, h⟩ := bind_eq_ok h
    cases hit with
    | some result =>
      cases Result.ok_injective h
      exact queryBackingRefl _
    | none =>
      obtain ⟨store, -, h⟩ := bind_eq_ok h
      obtain ⟨view, -, h⟩ := bind_eq_ok h
      obtain ⟨step, branch, h⟩ := bind_eq_ok h
      suffices front : TermsBackingKept t
          (match step with | .inl x => x.1 | .inr x => x.2.1) by
        cases step with
        | inr result =>
          cases Result.ok_injective h
          exact front
        | inl result =>
          obtain ⟨u, cache, node⟩ := result
          unwind h using [term_node_arena_backing']
          all_goals term_backing_return h
      cases view
      all_goals
        unwind branch using [subst_level_backing', subst_levels_backing]
      all_goals steps_with (ih _ _ _ _)
      all_goals term_backing_return branch

private theorem instantiate_go_backing' {t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstMap}
    {out : U32 × term.Terms × InstMap}
    (call : term.Terms.instantiate_levels.go t e ps us cache = Result.ok out) : TermsBackingKept t out.2.1 :=
  instantiate_go_backing ps us t e cache out call

theorem terms_instantiate_levels_backing {a b : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.instantiate_levels a e ps us = Result.ok (i, b)) :
    TermsBackingKept a b := by
  unfold term.Terms.instantiate_levels at call
  wind_using call [instantiate_go_backing']
  all_goals term_backing_return call



private theorem bind_loop0_backing {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {o4 : Option inductive.Gadgets} {lambda : Bool}
    {first last first1 last1 lo : U32} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out) →
      TermsBackingKept t out.1 := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some i =>
    obtain ⟨locals, read, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at read
    cases Result.ok_injective read
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, ty'⟩, openDomain, h⟩ := bind_eq_ok h
    have domainBacking : TermsBackingKept t t1 := by
      split at openDomain
      · obtain ⟨⟨e, terms⟩, abstract, openDomain⟩ := bind_eq_ok openDomain
        cases Result.ok_injective openDomain
        exact terms_abstract_range_backing abstract
      · cases Result.ok_injective openDomain
        exact queryBackingRefl _
    obtain ⟨nd, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
    exact domainBacking.trans ((terms_node_backing built).2.trans (ih h))

private theorem bind_loop1_backing {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {lambda : Bool} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 body lambda = Result.ok out) →
      TermsBackingKept t out.1 := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some var =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    cases nv with
    | Free index =>
      obtain ⟨⟨abstracted, t1⟩, abstract, h⟩ := bind_eq_ok h
      have opened : term.Terms.abstract_free t body index 0#u32 = .ok (abstracted, t1) := by
        unfold term.Terms.abstract_free
        exact abstract
      simp only [nbe.Engine.impl.locals, lift, bind_ok] at h
      obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨nd, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
      exact (terms_abstract_free_backing opened).trans ((terms_node_backing built).2.trans (ih h))
    | _ => simp at h

theorem checker_bind_backing {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  unfold check.Checker.bind at h
  simp only [lift, bind_ok] at h
  unwind h
  all_goals steps_with bind_loop0_backing
  all_goals steps_with bind_loop1_backing
  all_goals steps_with (fun h => terms_abstract_range_backing h)
  all_goals term_backing_return h

/-- A relation on terms preserved by each write used during readback and diagnostics. -/
structure CheckerTermFrame (keeps : term.Terms → term.Terms → Prop) : Prop where
  sameStores : ∀ {a b : term.Terms}, b.scope = a.scope → b.u = a.u → keeps a b
  trans : ∀ {a b c}, keeps a b → keeps b c → keeps a c
  node : ∀ {t : term.Terms} {node : expr_ast.Node} {out : U32 × term.Terms},
    term.Terms.node t node = .ok out → keeps t out.2
  level : ∀ {t : term.Terms} {node : level_ast.Univ} {out : U32 × term.Terms},
    term.Terms.level t node = .ok out → keeps t out.2
  instantiate : ∀ {t t' : term.Terms} {e i : U32} {ps us : Slice U32},
    term.Terms.instantiate_levels t e ps us = .ok (i, t') → keeps t t'
  substMany : ∀ {t t' : term.Terms} {e i : U32} {vs : Slice U32},
    term.Terms.subst_many t e vs = .ok (i, t') → keeps t t'

private theorem CheckerTermFrame.refl {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) (t : term.Terms) : keeps t t := laws.sameStores rfl rfl

private theorem CheckerTermFrame.of_eq {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {a b : term.Terms} (same : b = a) : keeps a b := by
  subst b
  exact laws.refl a

theorem checkerBackingFrame : CheckerTermFrame TermsBackingKept where
  sameStores := backing_of_store_eq
  trans := TermsBackingKept.trans
  node := fun run => (terms_node_backing run).2
  level := fun run => (terms_level_backing run).2
  instantiate := terms_instantiate_levels_backing
  substMany := terms_subst_many_backing

/-- A relation on terms preserved by `check.Checker.bind`. `bind` abstracts the bound locals out of
the body with `abstract_range`/`abstract_free` and builds binder nodes: it writes only the scope
store and leaves the universes unchanged. -/
def CheckerBindFrame (keeps : term.Terms → term.Terms → Prop) : Prop :=
  ∀ {ck : check.Checker} {vars : Slice U32} {body : U32} {lam : Bool} {out : U32 × check.Checker},
    check.Checker.bind ck vars body lam = .ok out → keeps ck.en.t out.2.en.t

private theorem CheckerBindFrame.step {keeps : term.Terms → term.Terms → Prop}
    (binds : CheckerBindFrame keeps) {ck : check.Checker} {vars : Slice U32} {body : U32} {lam : Bool}
    {out : U32 × check.Checker} (h : check.Checker.bind ck vars body lam = .ok out) :
    keeps ck.en.t out.2.en.t :=
  binds h

private theorem checkerBindBacking : CheckerBindFrame TermsBackingKept :=
  fun h => checker_bind_backing (res := _) h

open Lean Elab Tactic Meta in
local elab "chain_checker_term_frame" frame:ident laws:ident : tactic => do
  let rel := (← getFVarFromUserName frame.getId)
  let law := (← getFVarFromUserName laws.getId)
  chainTermFrame rel (← mkAppM ``CheckerTermFrame.sameStores #[law])
    (← mkAppM ``CheckerTermFrame.trans #[law])

section DiagnosticFrame
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)

include laws in
theorem checkerExportLevelFrame :
    ∀ (e : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level e l = .ok out → keeps e.t out.2.t := by
  partial_induct nbe.Engine.export_level
  intro go ih e l out run
  peel run as ⟨u, _ignored⟩
  cases u with
  | Zero | Param _ =>
    peel run as ⟨out', step⟩
    obtain ⟨l', t⟩ := out'
    cases Result.ok_injective run
    exact laws.level step
  | Succ _ =>
    peel run as ⟨out', recurse⟩
    obtain ⟨l', en⟩ := out'
    peel run as ⟨done, step⟩
    obtain ⟨l'', t⟩ := done
    cases Result.ok_injective run
    exact laws.trans (ih _ _ _ recurse) (laws.level step)
  | Max _ _ | IMax _ _ =>
    peel run as ⟨out', left⟩
    obtain ⟨l', en⟩ := out'
    peel run as ⟨out'', right⟩
    obtain ⟨l'', en'⟩ := out''
    peel run as ⟨done, step⟩
    obtain ⟨l''', t⟩ := done
    cases Result.ok_injective run
    exact laws.trans (laws.trans (ih _ _ _ left) (ih _ _ _ right)) (laws.level step)

include laws in
private theorem checkerQuoteExportLevelsFrame (v : nbe.V) (head : nbe.Head) (sp n : U32)
    (l : nbe.List) (c : nbe.Class) (sp1 n1 : U32) (l1 : nbe.List)
    (env : env.Environment) (ctx : synthetic.Context) :
    ∀ (iter : core.ops.range.Range Usize) (en : nbe.Engine) (levels : alloc.vec.Vec U32)
      (out : nbe.Engine × alloc.vec.Vec U32),
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en head sp n l c sp1 n1 l1 levels env ctx = .ok out → keeps en.t out.1.t := by
  partial_induct nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
  intro loop ih iter en levels out h
  peel h as ⟨next, _ignored⟩
  obtain ⟨o, iter'⟩ := next
  cases o with
  | none =>
    cases Result.ok_injective h
    exact laws.refl _
  | some i =>
    peel h as ⟨level, _ignored⟩
    peel h as ⟨exported, hexport⟩
    obtain ⟨l', en'⟩ := exported
    peel h as ⟨entry, _ignored⟩
    obtain ⟨_, back⟩ := entry
    exact laws.trans (checkerExportLevelFrame laws _ _ _ hexport) (ih iter' en' (back l') out h)

private theorem queryLamDomainTerms {en out : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.lam_domain en v = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.lam_domain.eq_functions] at call
  terms_from_core call

private theorem queryApplyTerms {en out : nbe.Engine} {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.apply en f x = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.apply.eq_functions] at call
  terms_from_core call

private theorem queryApplySpineTerms {en out : nbe.Engine} {f : nbe.V} {sp : U32} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.apply_spine en f sp = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.apply_spine.eq_functions] at call
  terms_from_core call

private theorem queryInstantiateTerms {en out : nbe.Engine} {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.instantiate en f x = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.instantiate.eq_functions] at call
  terms_from_core call

private theorem queryFreshTerms {en out : nbe.Engine} {level : U32} {ty idx : nbe.V}
    (call : nbe.Engine.fresh en level ty = .ok (idx, out)) : out.t = en.t := by
  obtain ⟨_, _, rfl, _⟩ := fresh_store_fields call
  rfl

private theorem queryFailStrTerms {en out : nbe.Engine} {msg : Str} {f : nbe.Fail}
    (call : nbe.Engine.fail_str en msg = .ok (f, out)) : out.t = en.t := by
  unfold nbe.Engine.fail_str at call
  unwind call
  cases Result.ok_injective call
  rfl

private theorem queryFailDepthTerms {en out : nbe.Engine} {f : nbe.Fail}
    (call : nbe.Engine.fail_depth_limit en = .ok (f, out)) : out.t = en.t := by
  unfold nbe.Engine.fail_depth_limit at call
  unwind call
  cases Result.ok_injective call
  rfl

private theorem queryBinderFailureTerms {en out : nbe.Engine} {d : nbe.V} {f : nbe.Fail}
    (call : nbe.diagnostic.Engine.binder_failure en d = .ok (f, out)) : out.t = en.t := by
  unfold nbe.diagnostic.Engine.binder_failure at call
  unwind call
  all_goals
    cases Result.ok_injective call
    rfl

open Leap.Refinement.Fixpoint

private abbrev QuoteBackingResult := core.result.Result U32 nbe.Fail × nbe.Engine

private def quoteSpineOutput : (nbe.Engine × U32) ⊕ QuoteBackingResult → nbe.Engine
  | .inl out => out.1
  | .inr out => out.2

-- The mutual frame unfolds each readback branch and the spine loop.
local macro "finish_query_quote_binder " laws:ident v:ident h:ident ihQuote:ident ihBody:ident : tactic => `(tactic| (
  peel $h:ident as ⟨domain, hdomain⟩
  obtain ⟨r, en1⟩ := domain
  have dBack := ($laws:ident).of_eq (queryLamDomainTerms hdomain)
  cases r with
  | Err _ =>
    cases Result.ok_injective $h:ident
    exact dBack
  | Ok dom =>
    peel $h:ident as ⟨quoted, hquote⟩
    obtain ⟨r, en2⟩ := quoted
    have qBack := ($laws:ident).trans dBack ($ihQuote:ident en1 dom (r, en2) hquote)
    cases r with
    | Err _ =>
      cases Result.ok_injective $h:ident
      exact qBack
    | Ok domExpr =>
      peel $h:ident as ⟨fresh, hfresh⟩
      obtain ⟨x, en3⟩ := fresh
      peel $h:ident as ⟨quotedBody, hbody⟩
      obtain ⟨r, en4⟩ := quotedBody
      have bodyBack := $ihBody:ident _ $v:ident x (r, en4) hbody
      have bBack := ($laws:ident).trans (($laws:ident).trans qBack (($laws:ident).of_eq (queryFreshTerms hfresh))) bodyBack
      cases r with
      | Err _ =>
        peel $h:ident as ⟨failed, hfail⟩
        obtain ⟨f, en5⟩ := failed
        cases Result.ok_injective $h:ident
        have kept := queryBinderFailureTerms hfail
        exact ($laws:ident).trans bBack (($laws:ident).of_eq kept)
      | Ok bodyExpr =>
        peel $h:ident as ⟨view', _ignored⟩
        peel $h:ident as ⟨val', _ignored⟩
        cases val' <;>
          (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at $h:ident
           peel $h:ident as ⟨built, hnode⟩
           obtain ⟨e, t⟩ := built
           cases Result.ok_injective $h:ident
           exact ($laws:ident).trans bBack (($laws:ident).node hnode))))

-- The mutual frame unfolds each readback branch and the spine loop.
start_proof quote_terms_frame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) :
    ∀ en v out, nbe.Engine.quote en v = .ok out → keeps en.t out.2.t := by
  guard_hyp laws : _
  let Q : (nbe.Engine → nbe.V → Result QuoteBackingResult) → Prop :=
    fun f => ∀ en v out, f en v = .ok out → keeps en.t out.2.t
  let C : (nbe.Engine.quote.closure → nbe.Engine → Result QuoteBackingResult) → Prop :=
    fun f => ∀ v en out, f v en = .ok out → keeps en.t out.2.t
  let B : (nbe.Engine → nbe.V → nbe.V → Result QuoteBackingResult) → Prop :=
    fun f => ∀ en v x out, f en v x = .ok out → keeps en.t out.2.t
  let L : (core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result ((nbe.Engine × U32) ⊕ QuoteBackingResult)) → Prop :=
    fun f => ∀ iter en e start out, f iter en e start = .ok out → keeps en.t (quoteSpineOutput out).t
  refine nbe.Engine.quote.fixpoint_induct Q C B L
    (by unfold Q; admissible_call_eq_ok) (by unfold C; admissible_call_eq_ok)
    (by unfold B; admissible_call_eq_ok) (by unfold L; admissible_call_eq_ok) ?_ ?_ ?_ ?_

resume_proof quote_terms_frame := by
  intro en v out h
  unfold nbe.Engine.guarded at h
  simp only [lift, bind_ok] at h
  split at h
  · peel h as ⟨failure, hfail⟩
    obtain ⟨f, en'⟩ := failure
    cases Result.ok_injective h
    have kept := queryFailDepthTerms hfail
    exact laws.of_eq kept
  · peel h as ⟨called, hcall⟩
    obtain ⟨r, en'⟩ := called
    cases Result.ok_injective h
    have kept := ih v _ (r, en') hcall
    exact kept

resume_proof quote_terms_frame := by
  rename_i ihQuote ihBody
  have ihLoop := ih
  clear ih
  intro v en out h
  guard_hyp ihQuote : _
  guard_hyp ihBody : _
  guard_hyp ihLoop : _
  peel h as ⟨view, _ignored⟩
  peel h as ⟨val, _ignored⟩
  cases val
  case «Sort» l =>
    peel h as ⟨exported, hexport⟩
    obtain ⟨l', en'⟩ := exported
    peel h as ⟨built, hnode⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective h
    exact laws.trans (checkerExportLevelFrame laws _ _ _ hexport) (laws.node hnode)
  case Nat n =>
    peel h as ⟨a, _ignored⟩
    peel h as ⟨built, hnode⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective h
    exact (laws.node hnode)
  case ByteArray =>
    peel h as ⟨a, _ignored⟩
    peel h as ⟨built, hnode⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective h
    exact laws.node hnode
  case Str e =>
    cases Result.ok_injective h
    exact laws.of_eq rfl
  case Unused =>
    peel h as ⟨failed, hfail⟩
    obtain ⟨f, en'⟩ := failed
    cases Result.ok_injective h
    exact laws.of_eq (queryFailStrTerms hfail)
  case' Neutral head sp =>
    guard_hyp h : _

resume_proof quote_terms_frame := by
  obtain ⟨step, hstep, h⟩ := bind_eq_ok h
  suffices stepBacking : match step with
      | .inl (en', _, _, _) => keeps en.t en'.t
      | .inr pair => keeps en.t pair.2.t by
    cases step with
    | inr pair =>
      cases Result.ok_injective h
      exact stepBacking
    | inl state =>
      obtain ⟨en', head', sp', e⟩ := state
      peel h as ⟨spine, _ignored⟩
      peel h as ⟨result, hloop⟩
      have hresult := ihLoop _ en' e spine.start result hloop
      cases result with
      | inl finished =>
        obtain ⟨en'', e'⟩ := finished
        cases Result.ok_injective h
        exact laws.trans stepBacking hresult
      | inr pair =>
        cases Result.ok_injective h
        exact laws.trans stepBacking hresult
  cases head
  case Var level ty =>
    simp only at hstep
    peel hstep as ⟨branch, hbranch⟩
    · peel hstep as ⟨failed, hfail⟩
      obtain ⟨f, en'⟩ := failed
      cases Result.ok_injective hstep
      exact laws.of_eq (queryFailStrTerms hfail)
    · peel hstep as ⟨built, hnode⟩
      obtain ⟨e, t⟩ := built
      cases Result.ok_injective hstep
      exact (laws.node hnode)
  case Local id =>
    peel hstep as ⟨li, _ignored⟩
    peel hstep as ⟨built, hnode⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective hstep
    exact (laws.node hnode)
  case Let val0 _ =>
    peel hstep as ⟨applied, happ⟩
    obtain ⟨r, en'⟩ := applied
    have kept : en'.t = en.t := queryApplySpineTerms happ
    cases r with
    | Err _ =>
      cases Result.ok_injective hstep
      exact laws.of_eq kept
    | Ok v' =>
      peel hstep as ⟨quoted, hquote⟩
      cases Result.ok_injective hstep
      exact laws.trans (laws.of_eq kept) (ihQuote en' v' quoted hquote)
  case Proj n i base =>
    peel hstep as ⟨quoted, hquote⟩
    obtain ⟨r, en'⟩ := quoted
    have hq := ihQuote en base (r, en') hquote
    cases r with
    | Err _ =>
      cases Result.ok_injective hstep
      exact hq
    | Ok e =>
      peel hstep as ⟨built, hnode⟩
      obtain ⟨e', t⟩ := built
      cases Result.ok_injective hstep
      exact laws.trans hq (laws.node hnode)
  case Stuck f =>
    peel hstep as ⟨quoted, hquote⟩
    obtain ⟨r, en'⟩ := quoted
    have hq := ihQuote en f (r, en') hquote
    cases r with
    | Err _ =>
      cases Result.ok_injective hstep
      exact hq
    | Ok e =>
      cases Result.ok_injective hstep
      exact hq

resume_proof quote_terms_frame := by
  peel hstep as ⟨view', _ignored⟩
  peel hstep as ⟨slice, _ignored⟩
  peel hstep as ⟨levels, _ignored⟩
  peel hstep as ⟨exported, hexport⟩
  obtain ⟨en', levels'⟩ := exported
  have backing := checkerQuoteExportLevelsFrame laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hexport
  peel hstep as ⟨built, hconst⟩
  obtain ⟨e, t⟩ := built
  cases Result.ok_injective hstep
  unfold term.Terms.constant at hconst
  peel hconst as ⟨args, _ignored⟩
  exact laws.trans backing (laws.node hconst)

resume_proof quote_terms_frame := by
  finish_query_quote_binder laws v h ihQuote ihBody

resume_proof quote_terms_frame := by
  finish_query_quote_binder laws v h ihQuote ihBody

resume_proof quote_terms_frame := by
  finish_query_quote_binder laws v h ihQuote ihBody

resume_proof quote_terms_frame := by
  intro en v x out h
  peel h as ⟨view, _ignored⟩
  peel h as ⟨val, _ignored⟩
  cases val <;>
    (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
     peel h as ⟨called, hcall⟩
     obtain ⟨r, en'⟩ := called
     have kept : en'.t = en.t := by first | exact queryApplyTerms hcall | exact queryInstantiateTerms hcall
     cases r with
     | Err _ =>
       cases Result.ok_injective h
       exact laws.of_eq kept
     | Ok v' => exact laws.trans (laws.of_eq kept) (ih en' v' out h))

finish_proof quote_terms_frame := by
  rename_i ihQuote
  have ihLoop := ih
  clear ih
  intro iter en e start out h
  peel h as ⟨next, _ignored⟩
  obtain ⟨o, iter'⟩ := next
  cases o with
  | none =>
    cases Result.ok_injective h
    exact laws.of_eq rfl
  | some i =>
    peel h as ⟨arg, _ignored⟩
    peel h as ⟨quoted, hquote⟩
    obtain ⟨r, en'⟩ := quoted
    have hq := ihQuote en arg (r, en') hquote
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      exact hq
    | Ok a =>
      peel h as ⟨built, happ⟩
      obtain ⟨e', t⟩ := built
      exact laws.trans (laws.trans hq (laws.node happ)) (ihLoop iter' _ e' start out h)

end DiagnosticFrame

theorem queryExportLevelBacking :
    ∀ (e : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level e l = .ok out → TermsBackingKept e.t out.2.t :=
  checkerExportLevelFrame checkerBackingFrame

private theorem quote_terms_backing :
    ∀ en v out, nbe.Engine.quote en v = .ok out → TermsBackingKept en.t out.2.t :=
  quote_terms_frame checkerBackingFrame

private theorem queryBackingOfEqual {a b : term.Terms} (eq : b = a) : TermsBackingKept a b :=
  checkerBackingFrame.of_eq eq

private theorem queryPushLocalTerms {en en' : nbe.Engine} {ty i : U32} {value : Option U32}
    (call : nbe.Engine.push_local en ty value = .ok (i, en')) :
    en'.t = en.t := by
  unfold nbe.Engine.push_local at call
  unwind call
  cases Result.ok_injective call
  rfl

theorem checkerLocalFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {ty : U32}
    {value binder : Option U32} {out : U32 × check.Checker}
    (run : check.Checker.local ck ty value binder = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.local at run
  peel run as ⟨step, pushed⟩
  obtain ⟨i, en⟩ := step
  have eq := queryPushLocalTerms pushed
  cases binder
  · peel run as ⟨built, node⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective run
    exact eq ▸ laws.node node
  · peel run as ⟨locals, _ignored⟩
    peel run as ⟨built, node⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective run
    exact eq ▸ laws.node node

theorem queryCheckerLocalBacking {ck ck' : check.Checker} {ty e : U32} {value binder : Option U32}
    (run : check.Checker.local ck ty value binder = .ok (e, ck')) : TermsBackingKept ck.en.t ck'.en.t :=
  checkerLocalFrame checkerBackingFrame run

private theorem queryOpenInnerBacking (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) (out),
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
        TermsBackingKept ck.en.t (queryOpenInnerChecker out).en.t := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h
  by_cases inRange : i < n
  · simp only [inRange, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨node, readNode, h⟩ := bind_eq_ok h
    obtain ⟨step, call, h⟩ := bind_eq_ok h
    have backing : TermsBackingKept ck.en.t (match step with | .inl out => out.1.en.t | .inr out => out.2.en.t) := by
      cases node
      case Lam ty body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          exact (terms_subst_many_backing substType).trans (queryCheckerLocalBacking addLocal)
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          exact queryBackingRefl _
      case Let ty rhs body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨sub, substValue⟩
          obtain ⟨value, t1⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          exact ((terms_subst_many_backing substType).trans (terms_subst_many_backing substValue)).trans
            (queryCheckerLocalBacking addLocal)
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          exact queryBackingRefl _
      all_goals
        iterate 6 peel call as ⟨discard, _ignored⟩
        cases Result.ok_injective call
        exact queryBackingRefl _
    cases step with
    | inl state =>
      obtain ⟨ck1, ls, body⟩ := state
      exact backing.trans (ih ck1 ls body _ out h)
    | inr err =>
      cases Result.ok_injective h
      exact backing
  · simp only [inRange, ↓reduceIte] at h
    cases Result.ok_injective h
    exact queryBackingRefl _

private theorem queryOpenBacking {ck ck' : check.Checker} {args : Slice U32} {n : Usize} {r}
    (run : parse.query.open ck args n = .ok (r, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  have outer (n : Usize) :
      ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
        (locals bodies : alloc.vec.Vec U32) (out),
        parse.query.open_loop0 iter ck n locals bodies = .ok out → TermsBackingKept ck.en.t out.2.en.t := by
    partial_induct parse.query.open_loop0
    intro loop ih iter ck locals bodies out h
    peel h as ⟨read, _ignored⟩
    obtain ⟨next, iter'⟩ := read
    cases next with
    | none =>
      cases Result.ok_injective h
      exact queryBackingRefl _
    | some index =>
      obtain ⟨q, id⟩ := index
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      peel h as ⟨step, inner⟩
      have innerBacking := queryOpenInnerBacking n q ck locals id _ step inner
      cases step with
      | inl err =>
        obtain ⟨_, _⟩ := err
        cases Result.ok_injective h
        exact innerBacking
      | inr state =>
        obtain ⟨ck1, ls, t⟩ := state
        peel h as ⟨built, subst⟩
        obtain ⟨e, terms⟩ := built
        peel h as ⟨bs, _ignored⟩
        exact (innerBacking.trans (terms_subst_many_backing subst)).trans
          (ih iter' { ck1 with en := { ck1.en with t := terms } } ls bs out h)
  unfold parse.query.open at run
  peel run as ⟨i, _ignored⟩
  peel run as ⟨it, _ignored⟩
  exact outer n it ck _ _ _ run

private theorem queryLookupTerms {en en' : nbe.Engine} {envId : nbe.EnvId} {i : U32}
    {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.lookup en envId i = .ok (r, en')) : en'.t = en.t :=
  (nbe.Engine.lookup.terms_kept _ _ _ _ h).2

private theorem queryExactVarsTerms {en en' : nbe.Engine} {envId : nbe.EnvId}
    (h : nbe.Engine.exact_vars en envId false = .ok en') : en'.t = en.t :=
  (nbe.Engine.exact_vars.terms_kept _ _ _ _ h)

private abbrev QueryLevelIter := core.slice.iter.IterMut U32

section DiagnosticFrame
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)

include laws in
private theorem queryDiagnosticExport (i e len : U32) (vars : alloc.vec.Vec U32)
    (mentioned : Usize) (values : alloc.vec.Vec U32) (subst : U32)
    (params : alloc.sync.Arc (Slice U32)) (i1 : U32)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev : env.Environment) (ctx : synthetic.Context)
    (packed' : Slice scope_backend.PackedNode) (extra' : Slice (Array U32 2#usize))
    (declMeta' : Slice env.DeclMeta) (ev' : env.Environment) (ctx' : synthetic.Context) :
    ∀ (it : QueryLevelIter) back en out,
      nbe.diagnostic.diagnostic_expr_loop0_loop0 it back en i e len vars mentioned values
        subst params i1 packed extra declMeta ev ctx packed' extra' declMeta' ev' ctx' = .ok out →
      keeps en.t out.1.t := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0_loop0
  intro loop ih it back en out h
  peel h as ⟨step, stepRun⟩
  unfold core.slice.iter.IteratorIterMut.next at stepRun
  split at stepRun
  · cases Result.ok_injective stepRun
    peel h as ⟨exported, exportRun⟩
    obtain ⟨_, en'⟩ := exported
    exact laws.trans (checkerExportLevelFrame laws _ _ _ exportRun) (ih _ _ en' out h)
  · cases Result.ok_injective stepRun
    cases Result.ok_injective h
    exact laws.refl _

private def queryDiagExprOutput :
    (U32 × nbe.Engine) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine ×
      core.iter.adapters.rev.Rev (core.ops.range.Range U32) ×
      (core.iter.adapters.rev.Rev (core.ops.range.Range U32) →
        core.iter.adapters.rev.Rev (core.ops.range.Range U32))) → nbe.Engine
  | .inl out => out.2
  | .inr out => out.2.1

include laws in
private theorem queryDiagnosticExprLoop (envId e len : U32) (vars : alloc.vec.Vec U32)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ iter en mentioned values out,
      nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len vars mentioned values
        packed extra declMeta ev ctx = .ok out → keeps en.t (queryDiagExprOutput out).t := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0
  intro loop ih iter en mentioned values out h
  peel h as ⟨step, _ignored⟩
  obtain ⟨o, iter'⟩ := step
  cases o with
  | none =>
    peel h as ⟨envNode, _ignored⟩
    obtain ⟨⟨en1, e1⟩, subst, h⟩ := bind_eq_ok h
    have backing : keeps en.t en1.t := by
      peel subst as ⟨branch, _ignored⟩
      · cases Result.ok_injective subst
        exact laws.refl _
      · iterate 5 peel subst as ⟨unused, _ignored⟩
        peel subst as ⟨iterator, iteratorRun⟩
        obtain ⟨it, set⟩ := iterator
        unfold MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
          core.slice.Slice.iter_mut at iteratorRun
        simp only [bind_ok] at iteratorRun
        cases Result.ok_injective iteratorRun
        peel subst as ⟨exported, exportedRun⟩
        obtain ⟨en2, it', set⟩ := exported
        have back := queryDiagnosticExport laws envId e len vars mentioned values envNode.subst _
          nbe.NONE packed extra declMeta ev ctx en.packed en.extra en.decl_meta en.env en.context
          _ _ _ _ exportedRun
        peel subst as ⟨inst, instRun⟩
        obtain ⟨e2, t⟩ := inst
        cases Result.ok_injective subst
        exact laws.trans back (laws.instantiate instRun)
    peel h as ⟨sub, subRun⟩
    obtain ⟨e2, t⟩ := sub
    cases Result.ok_injective h
    exact laws.trans backing (laws.substMany subRun)
  | some i =>
    obtain ⟨step, stepRun, h⟩ := bind_eq_ok h
    have backing : match step with
        | .inl _ => True
        | .inr (.inl (en', _, _, _)) => keeps en.t en'.t
        | .inr (.inr (r, en', _, _)) => keeps en.t en'.t := by
      peel stepRun as ⟨branch, _ignored⟩
      · peel stepRun as ⟨var, _ignored⟩
        peel stepRun as ⟨branch, _ignored⟩
        · peel stepRun as ⟨found, findRun⟩
          obtain ⟨r, en'⟩ := found
          have kept := queryLookupTerms findRun
          cases r with
          | Err _ =>
            cases Result.ok_injective stepRun
            exact laws.of_eq kept
          | Ok v =>
            peel stepRun as ⟨quoted, quoteRun⟩
            obtain ⟨r, en''⟩ := quoted
            have back := laws.trans (laws.of_eq kept) (quote_terms_frame laws _ _ _ quoteRun)
            cases r <;> (cases Result.ok_injective stepRun; exact back)
        · cases Result.ok_injective stepRun
          trivial
      · cases Result.ok_injective stepRun
        trivial
    obtain ⟨next, nextRun, h⟩ := bind_eq_ok h
    have back : match next with
        | .inl (en', _, _, _) => keeps en.t en'.t
        | .inr (_, en', _, _) => keeps en.t en'.t := by
      cases step with
      | inl iter'' =>
        peel nextRun as ⟨node, nodeRun⟩
        obtain ⟨id, t⟩ := node
        cases Result.ok_injective nextRun
        exact laws.node nodeRun
      | inr step =>
        cases Result.ok_injective nextRun
        cases next <;> exact backing
    cases next with
    | inr refused =>
      obtain ⟨r, en', rest, put⟩ := refused
      cases Result.ok_injective h
      exact back
    | inl state =>
      obtain ⟨en', mentioned', iter'', term⟩ := state
      peel h as ⟨values', _ignored⟩
      exact laws.trans back (ih iter'' en' mentioned' values' out h)

private theorem queryFailTerms {en en' : nbe.Engine} {T : Type} {convert : core.convert.Into T nbe.Failure} {f : T} {r : nbe.Fail}
    (h : nbe.Engine.fail convert en f = .ok (r, en')) : en'.t = en.t :=
  (nbe.Engine.fail.terms_kept convert _ _ _ h).2

include laws in
private theorem queryDiagnosticExprBacking {en : nbe.Engine} {envId : nbe.EnvId} {e : U32}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.diagnostic.diagnostic_expr en envId e = .ok out) :
    keeps en.t out.2.t := by
  unfold nbe.diagnostic.diagnostic_expr at h
  peel h as ⟨env, _ignored⟩
  peel h as ⟨en1, varsRun⟩
  have kept := queryExactVarsTerms varsRun
  iterate 4 peel h as ⟨unused, _ignored⟩
  peel h as ⟨branch, _ignored⟩
  · peel h as ⟨failed, failRun⟩
    obtain ⟨f, out⟩ := failed
    cases Result.ok_injective h
    exact laws.of_eq ((queryFailTerms failRun).trans kept)
  · peel h as ⟨iter, _ignored⟩
    peel h as ⟨step, stepRun⟩
    have back := laws.trans (laws.of_eq kept) (queryDiagnosticExprLoop laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ stepRun)
    cases step with
    | inl pair =>
      obtain ⟨e', en'⟩ := pair
      cases Result.ok_injective h
      exact back
    | inr pair =>
      obtain ⟨r, en', _, _⟩ := pair
      cases Result.ok_injective h
      exact back

include laws in
private theorem checkerQuoteFrame {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.Engine.quote en v = .ok out) : keeps en.t out.2.t :=
  quote_terms_frame laws _ _ _ h

include laws in
private theorem checkerAppFrame {t : term.Terms} {f a : U32}
    {out : U32 × term.Terms} (h : term.Terms.app t f a = .ok out) : keeps t out.2 := by
  unfold term.Terms.app at h
  exact laws.node h

local macro "checker_frame_return " h:ident frame:ident tr:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  first
  | exact CheckerTermFrame.refl $tr:ident _
  | chain_checker_term_frame $frame:ident $tr:ident))

include laws in
private theorem queryDiagnosticTermBacking {en : nbe.Engine} {expr : nbe.diagnostic.DiagnosticExpr}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.diagnostic.diagnostic_term en expr = .ok out) : keeps en.t out.2.t := by
  let quote := @checkerQuoteFrame keeps laws
  let app := @checkerAppFrame keeps laws
  let node := @CheckerTermFrame.node keeps laws
  unfold nbe.diagnostic.diagnostic_term at h
  cases expr <;> simp only at h
  all_goals
    first
    | exact quote h
    | exact queryDiagnosticExprBacking laws h
    | (unwind h using [quote, app, node]
       all_goals checker_frame_return h keeps laws)

private theorem queryTyValueTerms {en en' : nbe.Engine} {ty : nbe.Ty}
    {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.ty_value en ty = .ok (r, en')) : en'.t = en.t := by
  rw [nbe.Engine.ty_value.eq_def] at h
  cases ty with
  | Value _ =>
    cases Result.ok_injective h
    rfl
  | Term _ _ => exact engine_eval_terms_frame h

include laws in
private theorem queryTyValueBacking {en : nbe.Engine} {ty : nbe.Ty}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (h : nbe.Engine.ty_value en ty = .ok out) : keeps en.t out.2.t :=
  laws.of_eq (queryTyValueTerms (r := out.1) h)

private abbrev QueryDiagnosticResult := core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail

include laws in
private theorem queryBuildDiagnosticBacking {en : nbe.Engine} {kind : nbe.diagnostic.DiagnosticKind}
    {out : QueryDiagnosticResult × nbe.Engine}
    (h : nbe.diagnostic.build_diagnostic en kind = .ok out) :
    keeps en.t out.2.t := by
  let quote := @checkerQuoteFrame keeps laws
  let ty := @queryTyValueBacking keeps laws
  let expr := @queryDiagnosticExprBacking keeps laws
  let term := @queryDiagnosticTermBacking keeps laws
  unfold nbe.diagnostic.build_diagnostic at h
  cases kind <;> simp only at h <;>
    unwind h using [quote, ty, expr, term]
  all_goals checker_frame_return h keeps laws

private theorem queryRestoreDiagnosticTerms {en en' : nbe.Engine} {state : nbe.diagnostic.DiagnosticState}
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en state = .ok en') : en'.t = en.t := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h
  cases Result.ok_injective h
  rfl

private theorem querySourceBinderTerms {en en' : nbe.Engine} {source : U32} {r : nbe.Fail}
    (h : nbe.diagnostic.Engine.source_binder en source = .ok (r, en')) : en'.t = en.t :=
  (nbe.diagnostic.Engine.source_binder.terms_kept _ _ _ h).2

include laws in
private theorem queryBinderFailureBacking {en : nbe.Engine} {d : nbe.V}
    {out : nbe.Fail × nbe.Engine} (h : nbe.diagnostic.Engine.binder_failure en d = .ok out) :
    keeps en.t out.2.t :=
  laws.of_eq (queryBinderFailureTerms (f := out.1) h)

include laws in
private theorem querySourceBinderBacking {en : nbe.Engine} {source : U32}
    {out : nbe.Fail × nbe.Engine} (h : nbe.diagnostic.Engine.source_binder en source = .ok out) :
    keeps en.t out.2.t :=
  laws.of_eq (querySourceBinderTerms (r := out.1) h)

include laws in
private theorem queryExceptionBindersBacking (ds saved : nbe.diagnostic.DiagnosticState)
    (ev : env.Environment) (ctx : synthetic.Context)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev1 : env.Environment) (ctx1 : synthetic.Context)
    (packed' : Slice scope_backend.PackedNode) (extra' : Slice (Array U32 2#usize))
    (declMeta' : Slice env.DeclMeta) (ev2 : env.Environment) (ctx2 : synthetic.Context) :
    ∀ iter en r out,
      nbe.diagnostic.exception_loop0_loop0 iter en ds saved r ev ctx packed extra declMeta ev1 ctx1
        packed' extra' declMeta' ev2 ctx2 = .ok out → keeps en.t out.1.t := by
  partial_induct nbe.diagnostic.exception_loop0_loop0
  intro loop ih iter en r out h
  peel h as ⟨step, _ignored⟩
  obtain ⟨o, iter'⟩ := step
  cases o with
  | none =>
    cases Result.ok_injective h
    exact laws.refl _
  | some binder =>
    obtain ⟨state, domain, source⟩ := binder
    peel h as ⟨en1, restore⟩
    obtain ⟨⟨en2, r2⟩, stepRun, h⟩ := bind_eq_ok h
    have back : keeps en1.t en2.t := by
      let quote := @checkerQuoteFrame keeps laws
      let binder := @queryBinderFailureBacking keeps laws
      let source := @querySourceBinderBacking keeps laws
      cases r <;> simp only at stepRun <;>
        unwind stepRun using [quote, binder, source]
      all_goals checker_frame_return stepRun keeps laws
    exact laws.trans (laws.of_eq (queryRestoreDiagnosticTerms restore))
      (laws.trans back (ih iter' en2 r2 out h))

private theorem queryTakeFailureTerms {en en' : nbe.Engine} {f : nbe.Failure}
    (h : nbe.Engine.take_failure en = .ok (f, en')) : en'.t = en.t :=
  (nbe.Engine.take_failure.terms_kept _ _ h).2

include laws in
private theorem queryExceptionLoopBacking (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ en f out, nbe.diagnostic.exception_loop0 en f ev ctx = .ok out →
      keeps en.t out.2.t := by
  partial_induct nbe.diagnostic.exception_loop0
  intro loop ih en f out h
  cases f with
  | Error err =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact laws.refl _
  | Diagnostic pending =>
    peel h as ⟨saved, _ignored⟩
    peel h as ⟨en1, restore⟩
    peel h as ⟨built, buildRun⟩
    obtain ⟨r, en2⟩ := built
    peel h as ⟨iter, _ignored⟩
    peel h as ⟨bound, bindRun⟩
    obtain ⟨en3, r'⟩ := bound
    peel h as ⟨en4, restoreSaved⟩
    have back := laws.trans (laws.of_eq (queryRestoreDiagnosticTerms restore))
      (laws.trans (queryBuildDiagnosticBacking laws buildRun)
        (laws.trans (queryExceptionBindersBacking laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bindRun)
          (laws.of_eq (queryRestoreDiagnosticTerms restoreSaved))))
    cases r' with
    | Ok err =>
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact back
    | Err _ =>
      peel h as ⟨failed, failRun⟩
      obtain ⟨f', en5⟩ := failed
      unwind h
      exact laws.trans back (laws.trans (laws.of_eq (queryTakeFailureTerms failRun)) (ih en5 f' out h))

include laws in
private theorem queryExceptionBacking {en : nbe.Engine} {f : nbe.Failure}
    {out : error_ast.Error error.Diagnostic × nbe.Engine}
    (h : nbe.diagnostic.exception en f = .ok out) : keeps en.t out.2.t :=
  queryExceptionLoopBacking laws en.env en.context en f out h

include laws in
private theorem queryTakeFailureBacking {en : nbe.Engine} {out : nbe.Failure × nbe.Engine}
    (h : nbe.Engine.take_failure en = .ok out) : keeps en.t out.2.t :=
  laws.of_eq (queryTakeFailureTerms (f := out.1) h)

include laws in
theorem checkerVerdictFrame {T : Type} {en : nbe.Engine} {r : core.result.Result T nbe.Fail}
    {out : core.result.Result T (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.diagnostic.verdict en r = .ok out) : keeps en.t out.2.t := by
  let take := @queryTakeFailureBacking keeps laws
  let exc := @queryExceptionBacking keeps laws
  unfold nbe.diagnostic.verdict at h
  cases r <;> simp only at h <;> unwind h using [take, exc]
  all_goals checker_frame_return h keeps laws

include laws in
/-- Inference preserves the checker term frame through the diagnostic verdict. -/
theorem checkerInferTermFrame {en : nbe.Engine} {e : U32} {checked : Bool}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.infer_term en checked e = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.infer_term at call
  obtain ⟨step, inferred, verdict⟩ := bind_eq_ok call
  exact laws.trans (laws.of_eq (Layered.Check.engine_infer_terms_frame (result := step.1) inferred))
    (checkerVerdictFrame laws verdict)

include laws in
private theorem checkerSortLevelFrame {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.level_of_sort en v = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.level_of_sort at call
  obtain ⟨step, sorted, verdict⟩ := bind_eq_ok call
  exact laws.trans (laws.of_eq (engine_sort_level_terms_frame (r := step.1) sorted))
    (checkerVerdictFrame laws verdict)

include laws in
/-- Sort checking preserves the frame through both readback and universe export. -/
theorem checkerInferSortFrame {ck checked : check.Checker} {e : U32} {checkFlag : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (call : check.Checker.infer_sort ck e checkFlag = .ok (r, checked)) :
    keeps ck.en.t checked.en.t := by
  unfold check.Checker.infer_sort at call
  obtain ⟨⟨r, inferred⟩, infer, call⟩ := bind_eq_ok call
  have kept := checkerInferTermFrame laws infer
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact kept
  | Ok ty =>
    obtain ⟨⟨_, sorted⟩, sort, call⟩ := bind_eq_ok call
    have kept := laws.trans kept (checkerSortLevelFrame laws sort)
    obtain ⟨result, _, call⟩ := bind_eq_ok call
    cases result with
    | Err err =>
      cases Result.ok_injective call
      exact kept
    | Ok lv =>
      obtain ⟨⟨_, exported⟩, exportAt, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact laws.trans kept (checkerExportLevelFrame laws sorted lv (_, exported) exportAt)

end DiagnosticFrame

local macro "rec_terms_return " call:ident frame:ident law:ident : tactic =>
  `(tactic| (subst_pairs; cases Result.ok_injective $call:ident; chain_checker_term_frame $frame:ident $law:ident))

private theorem recTermsOfEq {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {a b : term.Terms} (eq : b = a) : keeps a b :=
  eq ▸ laws.sameStores rfl rfl

section
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)

include laws in
private theorem recursorEvalFrame {en : nbe.Engine} {e : U32}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.eval_term en e = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.eval_term at call
  obtain ⟨step, evaluated, call⟩ := bind_eq_ok call
  exact laws.trans (recTermsOfEq laws (engine_eval_terms_frame (r := step.1) evaluated))
    (checkerVerdictFrame laws call)

include laws in
private theorem recursorWeakHeadFrame {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.weak_head en v = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.weak_head at call
  obtain ⟨step, normalized, call⟩ := bind_eq_ok call
  exact laws.trans (recTermsOfEq laws (Layered.Check.engine_whnf_terms_frame (result := step.1) normalized))
    (checkerVerdictFrame laws call)

include laws in
private theorem recursorReadBackFrame {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.read_back en v = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.read_back at call
  obtain ⟨step, quoted, call⟩ := bind_eq_ok call
  exact laws.trans
    (checkerQuoteFrame laws quoted)
    (checkerVerdictFrame laws call)

include laws in
private theorem recursorTypesAgreeFrame {en : nbe.Engine} {x y : nbe.V}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.types_agree en x y = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.types_agree at call
  obtain ⟨step, compared, call⟩ := bind_eq_ok call
  exact laws.trans (recTermsOfEq laws (engine_conv_entry_terms_frame (r := step.1) compared))
    (checkerVerdictFrame laws call)

include laws in
private theorem recursorCheckerReduceFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (call : check.Checker.reduce ck e = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.reduce at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call; exact laws.sameStores rfl rfl
  · obtain ⟨⟨value, mid⟩, eval, call⟩ := bind_eq_ok call
    have first := recursorEvalFrame laws eval
    cases value with
    | Err err => cases Result.ok_injective call; exact first
    | Ok value =>
      obtain ⟨⟨answer, next⟩, whnf, call⟩ := bind_eq_ok call
      have second := laws.trans first (recursorWeakHeadFrame laws whnf)
      cases answer with
      | Err err => cases Result.ok_injective call; exact second
      | Ok answer =>
        obtain ⟨⟨_, _⟩, quote, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact laws.trans second (recursorReadBackFrame laws quote)

include laws in
theorem recursorCheckerInferFrame {ck : check.Checker} {e : U32} {checked : Bool}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (call : check.Checker.infer ck e checked = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.infer nbe.Engine.infer_term at call
  simp only [Aeneas.Std.bind_assoc] at call
  obtain ⟨step, inferred, call⟩ := bind_eq_ok call
  obtain ⟨⟨verdict, mid⟩, accepted, call⟩ := bind_eq_ok call
  have first := laws.trans (recTermsOfEq laws (Layered.Check.engine_infer_terms_frame (result := step.1) inferred))
    (checkerVerdictFrame laws accepted)
  cases verdict with
  | Err err => cases Result.ok_injective call; exact first
  | Ok value =>
    obtain ⟨⟨_, _⟩, quote, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact laws.trans first (recursorReadBackFrame laws quote)

include laws in
theorem recursorCheckerDefeqFrame {ck : check.Checker} {a b : U32}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × check.Checker}
    (call : check.Checker.defeq ck a b = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.defeq at call
  obtain ⟨⟨left, mid⟩, evaluated, call⟩ := bind_eq_ok call
  have first := recursorEvalFrame laws evaluated
  cases left with
  | Err err => cases Result.ok_injective call; exact first
  | Ok left =>
    obtain ⟨⟨right, next⟩, evaluated, call⟩ := bind_eq_ok call
    have second := laws.trans first (recursorEvalFrame laws evaluated)
    cases right with
    | Err err => cases Result.ok_injective call; exact second
    | Ok right =>
      obtain ⟨⟨_, _⟩, compared, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact laws.trans second (recursorTypesAgreeFrame laws compared)

include laws in
private theorem recursorAppTermFrame {t : term.Terms} {f a : U32} {out : U32 × term.Terms}
    (call : term.Terms.app t f a = .ok out) : keeps t out.2 := laws.node call

include laws in
private theorem recursorConstantFrame {t : term.Terms} {n : U32} {ls : Slice U32} {out : U32 × term.Terms}
    (call : term.Terms.constant t n ls = .ok out) : keeps t out.2 := by
  unfold term.Terms.constant at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  exact laws.node call

include laws in
private theorem recursorAppsFrame {t : term.Terms} {f : U32} {args : Slice U32} {out : U32 × term.Terms}
    (call : term.Terms.apps t f args = .ok out) : keeps t out.2 := by
  have work : ∀ it a f (out : U32 × term.Terms),
      term.Terms.apps_loop it a f = .ok out → keeps a out.2 := by
    partial_induct term.Terms.apps_loop
    intro loop ih it a f out call
    obtain ⟨⟨arg, tail⟩, _, call⟩ := bind_eq_ok call
    cases arg with
    | none => cases Result.ok_injective call; exact laws.sameStores rfl rfl
    | some arg =>
      obtain ⟨⟨next, mid⟩, build, call⟩ := bind_eq_ok call
      exact laws.trans (recursorAppTermFrame laws build) (ih tail mid next out call)
  unfold term.Terms.apps at call
  obtain ⟨it, _, call⟩ := bind_eq_ok call
  exact work it t f out call

include laws in
private theorem ruleInferSortFrame {ck : check.Checker} {e : U32} {checkType : Bool}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (call : check.Checker.infer_sort ck e checkType = .ok out) : keeps ck.en.t out.2.en.t :=
  checkerInferSortFrame laws (r := out.1) call

include laws in
private theorem ruleCertifyFrame {ck : check.Checker} {e w : U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.certify ck e w = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.certify at h
  let ruleInferSort := @ruleInferSortFrame keeps laws
  let queryCheckerDefeq := @recursorCheckerDefeqFrame keeps laws
  unwind h using [ruleInferSort, queryCheckerDefeq]
  all_goals rec_terms_return h keeps laws

include laws in
/-- Weak-head normalization preserves the checker term frame on every verdict. -/
theorem ruleWhnfFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.whnf ck e = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.whnf at h
  let queryCheckerReduce := @recursorCheckerReduceFrame keeps laws
  let ruleCertify := @ruleCertifyFrame keeps laws
  unwind h using [queryCheckerReduce, ruleCertify]
  all_goals rec_terms_return h keeps laws

include laws in
private theorem rulePiFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.pi ck e = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.pi at h
  let ruleWhnf := @ruleWhnfFrame keeps laws
  unwind h using [ruleWhnf]
  all_goals rec_terms_return h keeps laws

private def RuleTelescopeFrameCallback (keeps : term.Terms → term.Terms → Prop) {T : Type}
    (inst : core.ops.function.FnMut T (check.Checker × Usize × U32 × U32)
      (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker)) : Prop :=
  ∀ c ck i a b out, inst.call_mut c (ck, i, a, b) = .ok out → keeps ck.en.t out.1.2.en.t

include laws in
private theorem ruleTelescopeLoopFrame {T : Type}
    (inst : core.ops.function.FnMut T (check.Checker × Usize × U32 × U32)
      (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker))
    (callback : RuleTelescopeFrameCallback keeps inst) :
    ∀ ck c values body out, check.Checker.telescope_loop inst ck c values body = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct check.Checker.telescope_loop
  intro loop ih ck c values body out h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨view, _, h⟩ := bind_eq_ok h
  cases view
  case Pi dom body' viewCall =>
    obtain ⟨⟨a, t⟩, substitute, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨r, mid⟩, c'⟩, call, h⟩ := bind_eq_ok h
    have first := laws.trans (laws.substMany substitute) (callback _ _ _ _ _ _ call)
    cases r with
    | Err error => cases Result.ok_injective h; exact first
    | Ok value =>
      cases value with
      | none =>
        obtain ⟨⟨_, _⟩, subst, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact laws.trans first (laws.substMany subst)
      | some x =>
        obtain ⟨values', _, h⟩ := bind_eq_ok h
        exact laws.trans first (ih mid c' values' body' out h)
  all_goals
    obtain ⟨⟨_, _⟩, subst, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact laws.substMany subst

include laws in
private theorem ruleFieldCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro c ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, c'⟩, callback, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at callback
  obtain ⟨⟨ty, mid⟩, strip, callback⟩ := bind_eq_ok callback
  obtain ⟨⟨e, last⟩, make, callback⟩ := bind_eq_ok callback
  cases Result.ok_injective callback
  unfold inductive.unannotated at strip
  obtain ⟨_, _, strip⟩ := bind_eq_ok strip
  obtain ⟨_, _, strip⟩ := bind_eq_ok strip
  cases Result.ok_injective strip
  have kept := checkerLocalFrame laws make
  exact kept

include laws in
private theorem ruleFieldTelescopeFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.telescope
      inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck e () = .ok out) : keeps ck.en.t out.2.en.t :=
  ruleTelescopeLoopFrame laws _ (ruleFieldCallbackFrame laws) _ _ _ _ _ h

include laws in
private theorem ruleWhnfFieldsLoopFrame :
    ∀ ck e fields ev ctx out, inductive.whnf_fields_loop ck e fields ev ctx = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.whnf_fields_loop
  intro loop ih ck e fields ev ctx out h
  let ruleFieldTelescope := @ruleFieldTelescopeFrame keeps laws
  let ruleWhnf := @ruleWhnfFrame keeps laws
  unwind h using [ruleFieldTelescope, ruleWhnf]
  all_goals first
    | (have := ih _ _ _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws in
private theorem ruleWhnfFieldsFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : inductive.whnf_fields ck e = .ok out) : keeps ck.en.t out.2.en.t :=
  ruleWhnfFieldsLoopFrame laws _ _ _ _ _ _ h

include laws in
private theorem ruleParamCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro c ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, c', finish⟩, callback, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at callback
  obtain ⟨ps, n⟩ := c
  iterate 3 obtain ⟨_, _, callback⟩ := bind_eq_ok callback
  cases Result.ok_injective callback
  exact laws.sameStores rfl rfl

include laws in
private theorem ruleParamTelescopeFrame {ck : check.Checker} {e : U32}
    {c : inductive.RecursorApp.check_rule.closure}
    {out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.telescope
      inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck e c = .ok out) : keeps ck.en.t out.2.en.t :=
  ruleTelescopeLoopFrame laws _ (ruleParamCallbackFrame laws) _ _ _ _ _ h

include laws in
private theorem ruleInstantiateFrame {t : term.Terms} {e : U32} {ps us : Slice U32}
    {out : U32 × term.Terms} (h : term.Terms.instantiate_levels t e ps us = .ok out) :
    keeps t out.2 := laws.instantiate h

start_proof ruleAppFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {app : inductive.RecursorApp} {rule : env.Rule}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (h : inductive.RecursorApp.check_rule app ck rule = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold inductive.RecursorApp.check_rule at h
  peel h as ⟨ctorResult, _ctorRead⟩
  cases ctorResult
  case Err err =>
    cases Result.ok_injective h
    exact laws.sameStores rfl rfl
  case' Ok ctor =>
    cases ctorKind : ctor.kind
    case Axiom | Definition | Opaque | Inductive | Recursor | Quot =>
      simp only [ctorKind] at h
      unwind h
      rec_terms_return h keeps laws
    case' Constructor parent ctorParams ctorFields =>
      simp only [ctorKind] at h
      split at h
      · unwind h
        rec_terms_return h keeps laws
      case' isFalse =>
        split at h
        case isTrue =>
          unwind h
          rec_terms_return h keeps laws
        clear * - h laws

finish_proof ruleAppFrame := by
  let ruleInstantiate := @ruleInstantiateFrame keeps laws
  let ruleParamTelescope := @ruleParamTelescopeFrame keeps laws
  let ruleWhnfFields := @ruleWhnfFieldsFrame keeps laws
  let verifierConst := @recursorConstantFrame keeps laws
  let verifierApps := @recursorAppsFrame keeps laws
  let queryApp := @recursorAppTermFrame keeps laws
  let queryCheckerInfer := @recursorCheckerInferFrame keeps laws
  let queryCheckerDefeq := @recursorCheckerDefeqFrame keeps laws
  unwind h using [ruleInstantiate, ruleParamTelescope, ruleWhnfFields, verifierConst, verifierApps, queryApp, queryCheckerInfer, queryCheckerDefeq]
  all_goals rec_terms_return h keeps laws

include laws in
private theorem rulePreserveTypesCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro c ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, c'⟩, callback, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at callback
  let validation_local_backing := @checkerLocalFrame keeps laws
  unwind callback using [validation_local_backing]
  all_goals rec_terms_return callback keeps laws

include laws in
private theorem rulePreserveTypesTelescopeFrame {ck : check.Checker} {e : U32}
    {c : inductive.recursor_rules_preserve_types.closure}
    {out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.telescope
      inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck e c = .ok out) : keeps ck.en.t out.2.en.t :=
  ruleTelescopeLoopFrame laws _ (rulePreserveTypesCallbackFrame laws) _ _ _ _ _ h

private abbrev RuleTypesOut :=
  check.Checker ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)

private def ruleTypesOutTerms (out : RuleTypesOut) : term.Terms :=
  match out with
  | .inl ck | .inr (_, ck) => ck.en.t

include laws in
private theorem rulePreserveTypesLoopFrame (app : inductive.RecursorApp) :
    ∀ it ck out, inductive.recursor_rules_preserve_types_loop it ck app = .ok out →
      keeps ck.en.t (ruleTypesOutTerms out) := by
  partial_induct inductive.recursor_rules_preserve_types_loop
  intro loop ih it ck out h
  obtain ⟨⟨o, it'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact laws.sameStores rfl rfl
  | some rule =>
    obtain ⟨⟨r, mid⟩, call, h⟩ := bind_eq_ok h
    have step := ruleAppFrame laws call
    cases r with
    | Err error => cases Result.ok_injective h; exact step
    | Ok value => exact laws.trans step (ih it' mid out h)

include laws in
private theorem rulePreserveTypesLoopFrame' {it : core.slice.iter.Iter env.Rule}
    {ck : check.Checker} {app : inductive.RecursorApp} {out : RuleTypesOut}
    (h : inductive.recursor_rules_preserve_types_loop it ck app = .ok out) :
    keeps ck.en.t (ruleTypesOutTerms out) :=
  rulePreserveTypesLoopFrame laws app it ck out h

include laws in
theorem termsParamLevelsFrame {t : term.Terms} {ps : Slice U32}
    {out : alloc.vec.Vec U32 × term.Terms}
    (call : term.Terms.param_levels t ps = .ok out) : keeps t out.2 := by
  have work (base : term.Terms) : ∀ it u acc out,
      term.Universes.param_levels_loop it u acc = .ok out →
        keeps { base with u } { base with u := out.2 } := by
    partial_induct term.Universes.param_levels_loop
    intro loop ih it u acc out call
    obtain ⟨⟨item, it'⟩, _, call⟩ := bind_eq_ok call
    cases item with
    | none => cases Result.ok_injective call; exact laws.sameStores rfl rfl
    | some p =>
      obtain ⟨⟨idx, after⟩, made, call⟩ := bind_eq_ok call
      obtain ⟨acc', _, call⟩ := bind_eq_ok call
      have write : term.Terms.level { base with u } (.Param p) = .ok (idx, { base with u := after }) := by
        unfold term.Terms.level
        rw [made, bind_ok]
        rfl
      exact laws.trans (laws.level write) (ih it' after acc' out call)
  unfold term.Terms.param_levels at call
  obtain ⟨⟨_, u⟩, made, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Universes.param_levels at made
  obtain ⟨_, _, made⟩ := bind_eq_ok made
  exact work t _ _ _ _ made

include laws in
theorem recursorRulesPreserveTypesFrame {ck : check.Checker} {d : env.Decl}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (call : inductive.recursor_rules_preserve_types ck d = .ok out) : keeps ck.en.t out.2.en.t := by
  let levels := @termsParamLevelsFrame keeps laws
  let infer := @ruleInferSortFrame keeps laws
  let telescope := @rulePreserveTypesTelescopeFrame keeps laws
  let piStep := @rulePiFrame keeps laws
  let rules := @rulePreserveTypesLoopFrame' keeps laws
  unfold inductive.recursor_rules_preserve_types at call
  cases kind : d.kind <;> simp only [kind] at call
  all_goals try exact (fail_not_ok call).elim
  obtain ⟨⟨us, t⟩, hlevels, call⟩ := bind_eq_ok call
  have kept := levels hlevels
  unwind call using [infer, telescope, piStep, rules]
  all_goals simp only [ruleTypesOutTerms] at *
  all_goals rec_terms_return call keeps laws

end

/-- Allocating parameter levels preserves the backing of the term store. -/
theorem termsParamLevelsBacking {t : term.Terms} {ps : Slice U32} {out : alloc.vec.Vec U32 × term.Terms}
    (call : term.Terms.param_levels t ps = .ok out) : TermsBackingKept t out.2 :=
  termsParamLevelsFrame checkerBackingFrame call

/-- Checking recursor rules preserves the leases and backing of the checker term store. -/
theorem recursorRulesPreserveTypesBacking {ck : check.Checker} {d : env.Decl}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (call : inductive.recursor_rules_preserve_types ck d = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  recursorRulesPreserveTypesFrame checkerBackingFrame call

theorem queryVerdictBacking {T : Type} {en : nbe.Engine} {r : core.result.Result T nbe.Fail}
    {out : core.result.Result T (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.diagnostic.verdict en r = .ok out) : TermsBackingKept en.t out.2.t :=
  checkerVerdictFrame checkerBackingFrame h

private theorem queryQuoteBacking' {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.Engine.quote en v = .ok out) : TermsBackingKept en.t out.2.t :=
  quote_terms_backing _ _ _ h

private theorem queryNodeBacking {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} (h : term.Terms.node t node = .ok out) :
    TermsBackingKept t out.2 :=
  (terms_node_backing (e := out.1) h).2

private theorem queryAppBacking {t : term.Terms} {f a : U32}
    {out : U32 × term.Terms} (h : term.Terms.app t f a = .ok out) :
    TermsBackingKept t out.2 := by
  unfold term.Terms.app at h
  exact queryNodeBacking h

local macro "query_backing_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  first
  | exact queryBackingRefl _
  | chain_term_backing))

theorem queryInferTermBacking {en : nbe.Engine} {e : U32} {checked : Bool}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.infer_term en checked e = .ok out) : TermsBackingKept en.t out.2.t :=
  checkerInferTermFrame checkerBackingFrame h

private theorem queryCheckerReduceBacking {ck : check.Checker} {e : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.reduce ck e = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  recursorCheckerReduceFrame checkerBackingFrame h

private theorem queryCheckerInferBacking {ck : check.Checker} {e : U32} {checked : Bool}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.infer ck e checked = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  recursorCheckerInferFrame checkerBackingFrame h

private theorem queryCheckerDefeqBacking {ck : check.Checker} {a b : U32}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.defeq ck a b = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  recursorCheckerDefeqFrame checkerBackingFrame h

private theorem queryOpenBacking' {ck : check.Checker} {args : Slice U32} {n : Usize}
    {out : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic) × check.Checker}
    (h : parse.query.open ck args n = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  queryOpenBacking (r := out.1) h

private theorem queryBindBacking {ck : check.Checker} {vars : Slice U32} {body : U32} {lam : Bool}
    {out : U32 × check.Checker}
    (h : check.Checker.bind ck vars body lam = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  checker_bind_backing (res := out.1) h

private theorem queryAnswerBacking {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (h : parse.query.answer ck q n = .ok (r, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at h <;>
    unwind h using [queryOpenBacking', queryCheckerReduceBacking, queryCheckerInferBacking,
      queryCheckerDefeqBacking, queryBindBacking]
  all_goals query_backing_return h

private theorem queryAnswerKeeps {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (run : parse.query.answer ck q n = .ok (r, ck')) :
    ck'.en.env = ck.en.env ∧ TermsBackingKept ck.en.t ck'.en.t :=
  ⟨congrArg NamesKey.env (queryAnswerKey run), queryAnswerBacking run⟩

private theorem verifierConstBacking {t : term.Terms} {nm : U32} {levels : Slice U32}
    {out : U32 × term.Terms} (h : term.Terms.constant t nm levels = .ok out) :
    TermsBackingKept t out.2 := by
  unfold term.Terms.constant at h
  peel h as ⟨unused, _ignored⟩
  exact queryNodeBacking h

private theorem verifierAppsBacking {t : term.Terms} {fn : U32} {args : Slice U32}
    {out : U32 × term.Terms} (h : term.Terms.apps t fn args = .ok out) :
    TermsBackingKept t out.2 := by
  have apps : ∀ it src f out, term.Terms.apps_loop it src f = .ok out →
      TermsBackingKept src out.2 := by
    partial_induct term.Terms.apps_loop
    intro loop ih it src f out h
    obtain ⟨⟨arg, it'⟩, _, h⟩ := bind_eq_ok h
    cases arg with
    | none => cases Result.ok_injective h; exact queryBackingRefl _
    | some a =>
      obtain ⟨⟨f', src'⟩, step, h⟩ := bind_eq_ok h
      exact (queryAppBacking step).trans (ih it' src' f' out h)
  unfold term.Terms.apps at h
  peel h as ⟨it, _ignored⟩
  exact apps it _ _ _ h

private theorem verifierSuccBacking {t t' : term.Terms} {l out : U32}
    (h : term.Terms.succ t l = .ok (out, t')) : TermsBackingKept t t' := by
  unfold term.Terms.succ term.Universes.succ at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  obtain ⟨i, u⟩ := step
  have leveled : term.Terms.level t (.Succ l) = .ok (i, { t with u }) := by
    simp only [term.Terms.level, call, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have kept := (terms_level_backing leveled).2
  cases Result.ok_injective h
  exact kept

private theorem validationNamedConstFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.named_const ck nm us = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.named_const at h
  let verifierConst := @recursorConstantFrame keeps laws
  unwind h using [verifierConst]
  all_goals rec_terms_return h keeps laws

private theorem validationSuccFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {t : term.Terms} {l : U32} {out : U32 × term.Terms}
    (h : term.Terms.succ t l = .ok out) : keeps t out.2 := by
  unfold term.Terms.succ term.Universes.succ at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  obtain ⟨i, u⟩ := step
  have leveled : term.Terms.level t (.Succ l) = .ok (i, { t with u }) := by
    simp only [term.Terms.level, call, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases Result.ok_injective h
  exact laws.level leveled

open Layered.Session.ValidateHelpers

-- Follow the reserved-name tests in ValidateMap. At each nested sum, retain the
-- outstanding return equations and the backing frame up to the common sort nodes.

start_proof validationExpectedTypeFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) (binds : CheckerBindFrame keeps) {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : builtins.expected_type ck nm u = .ok (r, ck')) : keeps ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : keeps ck.en.t t3 :=
    (laws.trans ((laws.trans (validationSuccFrame laws h0) (laws.node h1'))) ((laws.trans (laws.node h2') (laws.node h3'))))
  by_cases h1 : nm = toStr "False"
  · subst h1; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h1 h
  by_cases h2 : nm = toStr "True"
  · subst h2; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h2 h
  by_cases h3 : nm = toStr "Nat"
  · subst h3; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h3 h
  by_cases h4 : nm = toStr "Bool"
  · subst h4; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h4 h
  by_cases h5 : nm = toStr "True.intro"
  · subst h5; have h := peel_str_eq h; obtain ⟨_, -, h⟩ := bind_eq_ok h; exact (laws.trans ht3 (validationNamedConstFrame laws h))
  have h := peel_str_ne h5 h
  by_cases h6 : nm = toStr "Nat.zero"
  · subst h6; have h := peel_str_eq h; obtain ⟨_, -, h⟩ := bind_eq_ok h; exact (laws.trans ht3 (validationNamedConstFrame laws h))
  have h := peel_str_ne h6 h
  by_cases h7 : nm = toStr "Nat.succ"
  · subst h7; have h := peel_str_eq h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, ck1⟩, hnc, h⟩ := bind_eq_ok h
    have hck1 : keeps ck.en.t ck1.en.t := (laws.trans ht3 (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck1
    | Ok val =>
      obtain ⟨⟨_, ck2⟩, hl, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, ck3⟩, hb, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (laws.trans ((laws.trans hck1 (checkerLocalFrame laws hl))) (CheckerBindFrame.step binds hb))
  clear * - laws binds ht3 h h7

resume_proof validationExpectedTypeFrame := by
  have h := peel_str_ne h7 h
  by_cases h8 : nm = toStr "Bool.false"
  · subst h8; have h := peel_str_sum_eq h; rw [bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h; exact (laws.trans ht3 (validationNamedConstFrame laws h))
  have h := peel_str_sum_ne h8 h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  by_cases h9 : nm = toStr "Bool.true"
  · subst h9; have hs := peel_str_eq hs; cases Result.ok_injective hs
    obtain ⟨_, -, h⟩ := bind_eq_ok h; exact (laws.trans ht3 (validationNamedConstFrame laws h))
  have hs := peel_str_ne h9 hs
  by_cases h10 : nm = toStr "Eq"
  · subst h10; have hs := peel_str_sum_eq hs; rw [bind_ok] at hs
    obtain ⟨⟨_, ck1⟩, hl1, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨_, ck2⟩, hl2, hs⟩ := bind_eq_ok hs
    have hs := peel_str_eq hs
    obtain ⟨⟨_, ck3⟩, hl3, hs⟩ := bind_eq_ok hs
    obtain ⟨_, -, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨_, ck4⟩, hb, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (laws.trans ((laws.trans ((laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (checkerLocalFrame laws hl3))) (CheckerBindFrame.step binds hb))
  have hs := peel_str_sum_ne h10 hs
  obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
  by_cases h11 : nm = toStr "Eq.refl"
  · subst h11; have hs1 := peel_str_eq hs1; cases Result.ok_injective hs1
    obtain ⟨⟨_, ck1⟩, hl1, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨_, ck2⟩, hl2, hs⟩ := bind_eq_ok hs
    have hs := peel_str_ne h10 hs
    obtain ⟨_, -, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨r0, ck3⟩, hnc, hs⟩ := bind_eq_ok hs
    have hck3 := (laws.trans ((laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck3
    | Ok val =>
      obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, t5⟩, happs, hs⟩ := bind_eq_ok hs
      obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, ck4⟩, hb, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (laws.trans ((laws.trans hck3 (recursorAppsFrame laws happs))) (CheckerBindFrame.step binds hb))
  clear * - laws binds ht3 h hs hs1 h11

resume_proof validationExpectedTypeFrame := by
  have hs1 := peel_str_ne h11 hs1
  by_cases h12 : nm = toStr "Nonempty"
  · subst h12; have hs1 := peel_str_sum_eq hs1; rw [bind_ok] at hs1
    obtain ⟨⟨_, ck1⟩, hl1, hs1⟩ := bind_eq_ok hs1
    have hs1 := peel_str_eq hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨_, ck2⟩, hb, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs1; cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (CheckerBindFrame.step binds hb))
  have hs1 := peel_str_sum_ne h12 hs1
  obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
  by_cases h13 : nm = toStr "Nonempty.intro"
  · subst h13; have hs2 := peel_str_eq hs2; cases Result.ok_injective hs2
    obtain ⟨⟨_, ck1⟩, hl1, hs1⟩ := bind_eq_ok hs1
    have hs1 := peel_str_ne h12 hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨r0, ck2⟩, hnc, hs1⟩ := bind_eq_ok hs1
    have hck2 := (laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck2
    | Ok val =>
      obtain ⟨⟨_, t5⟩, happ, hs1⟩ := bind_eq_ok hs1
      have hs1 := peel_str_eq hs1
      obtain ⟨⟨_, ck3⟩, hl3, hs1⟩ := bind_eq_ok hs1
      obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨_, ck4⟩, hb, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (laws.trans ((laws.trans ((laws.trans hck2 (recursorAppTermFrame laws happ))) (checkerLocalFrame laws hl3))) (CheckerBindFrame.step binds hb))
  have hs2 := peel_str_ne h13 hs2
  by_cases h14 : nm = toStr "Classical.choice"
  · subst h14; have hs2 := peel_str_eq hs2; cases Result.ok_injective hs2
    obtain ⟨⟨_, ck1⟩, hl1, hs1⟩ := bind_eq_ok hs1
    have hs1 := peel_str_ne h12 hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨r0, ck2⟩, hnc, hs1⟩ := bind_eq_ok hs1
    have hck2 := (laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck2
    | Ok val =>
      obtain ⟨⟨_, t5⟩, happ, hs1⟩ := bind_eq_ok hs1
      have hs1 := peel_str_ne h13 hs1
      obtain ⟨⟨_, ck3⟩, hl3, hs1⟩ := bind_eq_ok hs1
      obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨_, ck4⟩, hb, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (laws.trans ((laws.trans ((laws.trans hck2 (recursorAppTermFrame laws happ))) (checkerLocalFrame laws hl3))) (CheckerBindFrame.step binds hb))
  clear * - laws binds ht3 h hs hs1 hs2 h14

resume_proof validationExpectedTypeFrame := by
  have hs2 := peel_str_ne h14 hs2
  by_cases h15 : nm = toStr "Iff"
  · subst h15; have hs2 := peel_str_sum_eq hs2; rw [bind_ok] at hs2
    obtain ⟨⟨_, ck1⟩, hl1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck2⟩, hl2, hs2⟩ := bind_eq_ok hs2
    have hs2 := peel_str_eq hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck3⟩, hb, hs2⟩ := bind_eq_ok hs2
    cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (laws.trans ((laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (CheckerBindFrame.step binds hb))
  have hs2 := peel_str_sum_ne h15 hs2
  obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
  by_cases h16 : nm = toStr "Iff.intro"
  · subst h16; have hs3 := peel_str_eq hs3; cases Result.ok_injective hs3
    obtain ⟨⟨_, ck1⟩, hl1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck2⟩, hl2, hs2⟩ := bind_eq_ok hs2
    have hs2 := peel_str_ne h15 hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, ck3⟩, hnc, hs2⟩ := bind_eq_ok hs2
    have hck3 := (laws.trans ((laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck3
    | Ok val =>
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, t5⟩, happs, hs2⟩ := bind_eq_ok hs2
      have hs2 := peel_str_eq hs2
      obtain ⟨⟨_, ck4⟩, hl4, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck5⟩, hb5, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck6⟩, hl6, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck7⟩, hb7, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck8⟩, hl8, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck9⟩, hl9, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck10⟩, hb10, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans hck3 (recursorAppsFrame laws happs))) (checkerLocalFrame laws hl4))) (CheckerBindFrame.step binds hb5))) (checkerLocalFrame laws hl6))) (CheckerBindFrame.step binds hb7))) (checkerLocalFrame laws hl8))) (checkerLocalFrame laws hl9))) (CheckerBindFrame.step binds hb10))
  have hs3 := peel_str_ne h16 hs3
  by_cases h17 : nm = toStr "propext"
  · subst h17; have hs3 := peel_str_eq hs3; cases Result.ok_injective hs3
    obtain ⟨⟨_, ck1⟩, hl1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck2⟩, hl2, hs2⟩ := bind_eq_ok hs2
    have hs2 := peel_str_ne h15 hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, ck3⟩, hnc, hs2⟩ := bind_eq_ok hs2
    have hck3 := (laws.trans ((laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck3
    | Ok val =>
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, t5⟩, happs, hs2⟩ := bind_eq_ok hs2
      have hs2 := peel_str_ne h16 hs2
      obtain ⟨⟨_, ck4⟩, hl4, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨r1, ck5⟩, hnc1, hs2⟩ := bind_eq_ok hs2
      have hck5 := (laws.trans ((laws.trans ((laws.trans hck3 (recursorAppsFrame laws happs))) (checkerLocalFrame laws hl4))) (validationNamedConstFrame laws hnc1))
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck5
      | Ok val1 =>
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨_, t6⟩, happs1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨_, ck6⟩, hb6, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact (laws.trans ((laws.trans hck5 (recursorAppsFrame laws happs1))) (CheckerBindFrame.step binds hb6))
  clear * - laws binds ht3 h hs hs1 hs2 hs3 h17

finish_proof validationExpectedTypeFrame := by
  have hs3 := peel_str_ne h17 hs3
  by_cases h18 : nm = toStr "Quot.sound"
  · subst h18
    have hs3 := peel_str_eq hs3
    obtain ⟨⟨_, tMax⟩, levelMax, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck1⟩, hl1, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck2⟩, hl2, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck3⟩, hl3, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck4⟩, hb4, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck5⟩, hl5, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, t4⟩, ha4, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck6⟩, hl6, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨r0, ck7⟩, hnc7, hs3⟩ := bind_eq_ok hs3
    have hck7 := (laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans (laws.trans ht3 (laws.level levelMax)) (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (checkerLocalFrame laws hl3))) (CheckerBindFrame.step binds hb4))) (checkerLocalFrame laws hl5))) (recursorAppsFrame laws ha4))) (checkerLocalFrame laws hl6))) (validationNamedConstFrame laws hnc7))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck7
    | Ok val =>
      obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨_, t5⟩, ha5, hs3⟩ := bind_eq_ok hs3
      obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨r1, ck8⟩, hnc8, hs3⟩ := bind_eq_ok hs3
      have hck8 := (laws.trans ((laws.trans hck7 (recursorAppsFrame laws ha5))) (validationNamedConstFrame laws hnc8))
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck8
      | Ok val1 =>
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨_, t6⟩, ha6, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨_, t7⟩, ha7, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨r2, ck9⟩, hnc9, hs3⟩ := bind_eq_ok hs3
        have hck9 := (laws.trans ((laws.trans ((laws.trans hck8 (recursorAppsFrame laws ha6))) (recursorAppsFrame laws ha7))) (validationNamedConstFrame laws hnc9))
        cases r2 with
        | Err _ =>
          cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck9
        | Ok val2 =>
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨_, t8⟩, ha8, hs3⟩ := bind_eq_ok hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨_, ck10⟩, hb10, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact (laws.trans ((laws.trans hck9 (recursorAppsFrame laws ha8))) (CheckerBindFrame.step binds hb10))
  · have hs3 := peel_str_ne h18 hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨p, hnc, hs3⟩ := bind_eq_ok hs3
    cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (laws.trans ht3 (validationNamedConstFrame laws hnc))

private theorem validationCheckSignatureFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) (binds : CheckerBindFrame keeps) {ck : check.Checker} {nm : Str} {u ty : U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (h : builtins.check_signature ck nm u ty = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold builtins.check_signature at h
  obtain ⟨⟨r, ck1⟩, expected, h⟩ := bind_eq_ok h
  have kept := validationExpectedTypeFrame laws binds expected
  cases r <;> simp only at h
  all_goals unwind h
  all_goals rec_terms_return h keeps laws

private theorem validateCheckerFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {ps : alloc.vec.Vec U32} {ck : check.Checker}
    (h : check.Checker.new cfg t ev ctx s ps = .ok ck) : keeps t ck.en.t :=
  laws.of_eq (checker_new_terms h)

private theorem validateIntoPartsFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {out : term.Terms × nbe.Store}
    (h : check.Checker.into_parts ck = .ok out) : keeps ck.en.t out.1 :=
  laws.of_eq (Layered.Session.into_parts_terms (s := out.2) h)

private theorem validateTakeFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {t : term.Terms} {out : term.Terms × term.Terms}
    (h : core.mem.take term.Terms.Insts.CoreDefaultDefault t = .ok out) : keeps t out.1 :=
  laws.of_eq (Layered.Session.mem_take_terms (z := out.2) h)

start_proof builtins_validate_frame_proof {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) (binds : CheckerBindFrame keeps) {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms}
    (h : builtins.validate t ev ctx d = .ok out) : keeps t out.2 := by
  unfold builtins.validate at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨nm, -, h⟩ := bind_eq_ok h
  obtain ⟨quotient, -, h⟩ := bind_eq_ok h
  obtain ⟨shape, -, h⟩ := bind_eq_ok h
  obtain ⟨selected, selectRun, selectedTail⟩ := bind_eq_ok h
  cases selected
  case inr early =>
    by_cases hq : quotient = true
    · simp only [hq, ↓reduceIte] at selectRun
      cases Result.ok_injective selectRun
    · rw [ite_eq_right hq] at selectRun
      cases shape with
      | none =>
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at selectRun
        cases Result.ok_injective selectRun
        rec_terms_return selectedTail keeps laws
      | some shape =>
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at selectRun
        cases Result.ok_injective selectRun
  case' inl shape =>
    clear * - laws binds nm d shape selectedTail t ev ctx out

resume_proof builtins_validate_frame_proof := by
  dsimp only at selectedTail
  ite_split selectedTail
  case pos =>
    unwind selectedTail
    rec_terms_return selectedTail keeps laws
  ite_split selectedTail
  case pos =>
    unwind selectedTail
    rec_terms_return selectedTail keeps laws
  cases shape
  case none =>
    dsimp only at selectedTail
    obtain ⟨isQuot, -, quotTail⟩ := bind_eq_ok selectedTail
    cases isQuot <;> simp only [Bool.false_eq_true, ↓reduceIte] at quotTail
    all_goals unwind quotTail
    all_goals rec_terms_return quotTail keeps laws
  case' some reserved =>
    obtain ⟨arity, reservedShape⟩ := reserved
    change (if (d.params.len != arity) = true then _ else _) = Result.ok out at selectedTail
    ite_split selectedTail
    case pos =>
      unwind selectedTail
      rec_terms_return selectedTail keeps laws
    obtain ⟨checkedShape, shapeRun, signatureTail⟩ := bind_eq_ok selectedTail
    cases checkedShape
    case' inl pass =>
      clear * - laws binds arity signatureTail
    case' inr error =>
      cases Result.ok_injective signatureTail
      apply laws.of_eq
      clear * - reservedShape shapeRun

  swap

resume_proof builtins_validate_frame_proof := by
  dsimp only at signatureTail
  obtain ⟨levelPair, levelRun, afterLevel⟩ := bind_eq_ok signatureTail
  obtain ⟨levelTerms, u⟩ := levelPair
  have kept : keeps t levelTerms := by
    ite_split levelRun
    case pos =>
      obtain ⟨i, -, afterIndex⟩ := bind_eq_ok levelRun
      obtain ⟨levelResult, makeLevel, returnLevel⟩ := bind_eq_ok afterIndex
      obtain ⟨newLevel, store⟩ := levelResult
      cases Result.ok_injective returnLevel
      exact laws.level makeLevel
    case neg =>
      rec_terms_return levelRun keeps laws
  let checkSignature := @validationCheckSignatureFrame keeps laws binds
  let newChecker := @validateCheckerFrame keeps laws
  let intoParts := @validateIntoPartsFrame keeps laws
  let take := @validateTakeFrame keeps laws
  unwind afterLevel using [checkSignature, newChecker, intoParts, take]
  rec_terms_return afterLevel keeps laws

finish_proof builtins_validate_frame_proof := by
  cases reservedShape
  all_goals
    repeat' (first | ite_split shapeRun | unwind_step shapeRun)
  all_goals cases Result.ok_injective shapeRun
  all_goals rfl

/-- Built-in signature validation preserves any checker term frame that `bind` also preserves, on both verdicts. -/
theorem builtins_validate_frame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) (binds : CheckerBindFrame keeps) {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms}
    (h : builtins.validate t ev ctx d = .ok out) : keeps t out.2 :=
  builtins_validate_frame_proof laws binds h

/-- Built-in signature validation preserves the leases and backing of the caller's term store. -/
theorem builtins_validate_backing {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms}
    (h : builtins.validate t ev ctx d = .ok out) : TermsBackingKept t out.2 :=
  builtins_validate_frame checkerBackingFrame checkerBindBacking h

private theorem termsSubstFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {t t' : term.Terms} {body value result : U32}
    (call : term.Terms.subst t body value = .ok (result, t')) :
    keeps t t' := by
  let single := Slice.from [value] (by scalar_tac)
  apply laws.substMany (vs := single)
  change term.scope_adapter.many t body single = _
  unfold term.scope_adapter.many
  have step : Slice.index_usize single 0#usize = .ok value := rfl
  change (if (1#usize : Usize) = 1#usize then _ else _) = _
  simp only [↓reduceIte, step, bind_ok]
  exact call

private theorem unannotatedTerms {ck : check.Checker} {e : U32} {out : U32 × check.Checker}
    (h : inductive.unannotated ck e = .ok out) : out.2.en.t = ck.en.t := by
  unfold inductive.unannotated at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

theorem unannotatedFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {e : U32} {out : U32 × check.Checker}
    (call : inductive.unannotated ck e = .ok out) : keeps ck.en.t out.2.en.t :=
  laws.of_eq (unannotatedTerms call)

/-- Opening a checked local preserves the checker term frame on every verdict. -/
theorem checkedLocalFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {e : U32} {binder : Option U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.checked_local ck e binder = .ok out) :
    keeps ck.en.t out.2.en.t := by
  unfold check.Checker.checked_local at h
  obtain ⟨⟨r, en⟩, infer, h⟩ := bind_eq_ok h
  have first := checkerInferTermFrame laws infer
  cases r
  case Err =>
    cases Result.ok_injective h
    exact first
  case Ok =>
    obtain ⟨⟨_, _⟩, add, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact laws.trans first (checkerLocalFrame laws add)

private theorem paramLocalsLoopFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) :
    ∀ iter ck ty params out, inductive.param_locals_loop iter ck ty params = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.param_locals_loop
  intro loop ih iter ck ty params out run
  obtain ⟨⟨next, _⟩, _, run⟩ := bind_eq_ok run
  cases next with
  | none =>
    cases Result.ok_injective run
    exact laws.refl _
  | some _ =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨view, _, run⟩ := bind_eq_ok run
    cases view with
    | Pi _ _ =>
      obtain ⟨⟨_, mid⟩, strip, run⟩ := bind_eq_ok run
      obtain ⟨⟨verdict, checked⟩, localRun, run⟩ := bind_eq_ok run
      have kept := laws.trans (laws.of_eq (unannotatedTerms strip)) (checkedLocalFrame laws localRun)
      cases verdict with
      | Err _ =>
        cases Result.ok_injective run
        exact kept
      | Ok _ =>
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, _⟩, sub, run⟩ := bind_eq_ok run
        exact laws.trans (laws.trans kept (termsSubstFrame laws sub)) (ih _ _ _ _ _ run)
    | _ =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact laws.refl _

/-- Opening parameter locals preserves any checker term frame on both verdicts. -/
theorem paramLocalsFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {ty : U32} {count : Usize} {out}
    (h : inductive.param_locals ck ty count = .ok out) : keeps ck.en.t out.2.en.t :=
  paramLocalsLoopFrame laws _ _ _ _ _ h

/-- Opening parameter locals preserves the backing of the term store on both verdicts. -/
theorem paramLocalsBacking {ck : check.Checker} {ty : U32} {count : Usize} {out}
    (h : inductive.param_locals ck ty count = .ok out) :
    TermsBackingKept ck.en.t out.2.en.t :=
  paramLocalsFrame checkerBackingFrame h

private theorem formerInferKey {ck ck' : check.Checker} {e : U32} {checked : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.infer_sort ck e checked = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.infer_sort at run
  wind_using run [engine_infer_term_keeps_key, engine_level_of_sort_keeps_key, engine_export_level_keeps_key]
  all_goals query_key_return run

private theorem formerCertifyKey {ck ck' : check.Checker} {e w : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (run : check.Checker.certify ck e w = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.certify at run
  wind_using run [formerInferKey, queryDefEqKey]
  all_goals query_key_return run

private theorem formerWhnfKey {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.whnf ck e = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.whnf at run
  wind_using run [queryReduceKey, formerCertifyKey]
  all_goals query_key_return run

private theorem formerCheckedKey {ck ck' : check.Checker} {e : U32} {binder : Option U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.checked_local ck e binder = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.checked_local at run
  wind_using run [engine_infer_term_keeps_key, queryCheckerLocalKey]
  all_goals query_key_return run

private theorem formerStripKey {ck : check.Checker} {e : U32} {out : U32 × check.Checker}
    (h : inductive.unannotated ck e = .ok out) : out.2.en.context = ck.en.context := by
  unfold inductive.unannotated at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

open Lean Elab Tactic Meta in
local elab "former_context" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, lhs, rhs) := (← instantiateMVars (← goal.getType)).consumeMData.eq? | throwError "expected context equality {← goal.getType}"
  let mut cur := lhs
  let mut proof ← mkEqRefl lhs
  let mut steps := #[]
  for d in ← getLCtx do
    let some (ty, _, _) := (← instantiateMVars d.type).consumeMData.eq? | continue
    if ty.isConstOf ``NamesKey then
      steps := steps.push (← mkAppM ``congrArg #[mkConst ``NamesKey.context, d.toExpr])
    else if ty.isConstOf ``synthetic.Context then
      steps := steps.push d.toExpr
  for _ in [:steps.size] do
    if ← withTransparency .default (isDefEq cur rhs) then break
    for step in steps.reverse do
      let some (_, a, b) := (← instantiateMVars (← inferType step)).consumeMData.eq? | continue
      if ← withTransparency .default (isDefEq cur a) then
        proof ← mkEqTrans proof step
        cur := b
        break
  unless ← withTransparency .default (isDefEq cur rhs) do throwError "missing context step from {cur} to {rhs} via {steps}"
  goal.assign proof
  replaceMainGoal []

local macro "former_finish " frame:ident law:ident : tactic =>
  `(tactic| (
    try casesm* _ ∧ _
    constructor
    · chain_checker_term_frame $frame:ident $law:ident
    · first | trivial | former_context))

section FormerFrames
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)

include laws in
private theorem formerMaxFrame {t : term.Terms} {a b : U32} {out : U32 × term.Terms}
    (call : term.Terms.max t a b = .ok out) : keeps t out.2 := by
  unfold term.Terms.max term.Universes.max verified_level_store.make_max at call
  split_ifs at call
  all_goals
    first
    | (simp only [bind_ok] at call
       obtain ⟨⟨i, u⟩, step, call⟩ := bind_eq_ok call
       obtain ⟨_, _, step⟩ := bind_eq_ok step
       cases Result.ok_injective step
       cases Result.ok_injective call
       exact laws.sameStores rfl rfl)
    | (apply laws.level (node := .Max a b)
       unfold term.Terms.level term.Universes.level
       simpa only [core.option.Option.expect] using call)

include laws in
private theorem formerEnsureFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.ensure_sort ck e = .ok out) : keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  unfold check.Checker.ensure_sort at h
  let whnf := @ruleWhnfFrame keeps laws
  unwind h using [whnf, formerWhnfKey]
  all_goals (cases Result.ok_injective h; former_finish keeps laws)

include laws in
private theorem formerDomainCallback :
    ∀ cap (ck : check.Checker) (i : Usize) (a b : U32) out,
      core.ops.function.FnMut.call_mut
        inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        cap (ck, i, a, b) = .ok out →
        keeps ck.en.t out.1.2.en.t ∧ out.1.2.en.context = ck.en.context := by
  intro cap ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, c'⟩, callback, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at callback
  obtain ⟨np, ps, c⟩ := cap
  dsimp only at callback
  let inferSort := @ruleInferSortFrame keeps laws
  let defeq := @recursorCheckerDefeqFrame keeps laws
  unwind callback using [inferSort, defeq, formerInferKey, queryDefEqKey]
  all_goals (cases Result.ok_injective callback; former_finish keeps laws)

include laws in
private theorem formerDomainContext :
    ∀ ck cap values body out, check.Checker.telescope_loop
      inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck cap values body = .ok out → out.2.en.context = ck.en.context := by
  partial_induct check.Checker.telescope_loop
  intro loop ih ck cap values body out h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨view, _, h⟩ := bind_eq_ok h
  cases view
  case Pi =>
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨r, mid⟩, cap'⟩, call, h⟩ := bind_eq_ok h
    have same := (formerDomainCallback laws _ _ _ _ _ _ call).2
    cases r with
    | Err _ => cases Result.ok_injective h; exact same
    | Ok value =>
      cases value with
      | none =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact same
      | some _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        exact (ih _ _ _ _ _ h).trans same
  all_goals
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl

include laws in
private theorem formerDomainTelescope {ck : check.Checker} {e : U32}
    {cap : inductive.check_ctor_param_domains.closure}
    {out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.telescope
      inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck e cap = .ok out) : keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context :=
  ⟨ruleTelescopeLoopFrame laws _ (fun _ _ _ _ _ _ run => (formerDomainCallback laws _ _ _ _ _ _ run).1)
    _ _ _ _ _ h, formerDomainContext laws _ _ _ _ _ h⟩

include laws in
private theorem formerDomainLoop (params : Slice U32) (np : Usize) :
    ∀ it ck out, inductive.check_ctor_param_domains_loop params it ck np = .ok out →
      keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  partial_induct inductive.check_ctor_param_domains_loop
  intro loop ih it ck out h
  let telescope := @formerDomainTelescope keeps laws
  unwind h using [telescope]
  all_goals first
    | (have := ih _ _ _ h; former_finish keeps laws)
    | (cases Result.ok_injective h; former_finish keeps laws)

include laws in
private theorem formerDomainsFrame {params : Slice U32} {np : Usize} {ctors : Slice inductive.Ctor}
    {ck : check.Checker} {out}
    (h : inductive.check_ctor_param_domains ck ctors params np = .ok out) :
    keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  unfold inductive.check_ctor_param_domains at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact formerDomainLoop laws params np _ _ _ h

include laws in
private theorem formerOpenLoop (ty : U32) (np : Usize) (first : Bool) :
    ∀ ck params head count lvl out,
      inductive.type_former_telescope_loop ck ty np first params head count lvl = .ok out →
        match out with
        | .inl p => keeps ck.en.t p.2.2.2.1.en.t ∧ p.2.2.2.1.en.context = ck.en.context
        | .inr p => keeps ck.en.t p.2.1.en.t ∧ p.2.1.en.context = ck.en.context := by
  partial_induct inductive.type_former_telescope_loop
  intro loop ih ck params head count lvl out h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨view, _, h⟩ := bind_eq_ok h
  cases view
  all_goals try
    simp only [lift, bind_ok] at h
    cases Result.ok_injective h
    exact ⟨laws.sameStores rfl rfl, rfl⟩
  let strip := @unannotatedFrame keeps laws
  let checked := @checkedLocalFrame keeps laws
  let inferSort := @ruleInferSortFrame keeps laws
  let defeq := @recursorCheckerDefeqFrame keeps laws
  let maxLevel := @formerMaxFrame keeps laws
  let make := @checkerLocalFrame keeps laws
  let sub := @termsSubstFrame keeps laws
  let whnf := @ruleWhnfFrame keeps laws
  obtain ⟨step, choose, h⟩ := bind_eq_ok h
  have frame : match step with
    | .inl p => keeps ck.en.t p.1.en.t ∧ p.1.en.context = ck.en.context
    | .inr p => keeps ck.en.t p.2.en.t ∧ p.2.en.context = ck.en.context := by
    unwind choose using [strip, checked, inferSort, defeq, maxLevel, make,
      formerStripKey, formerCheckedKey, formerInferKey, queryDefEqKey, queryCheckerLocalKey]
    all_goals cases Result.ok_injective choose; simp only; former_finish keeps laws
  cases step with
  | inr p =>
    obtain ⟨err, mid⟩ := p
    unwind h
    cases Result.ok_injective h; exact frame
  | inl p =>
    obtain ⟨mid, params', index', body', localId⟩ := p
    obtain ⟨pre, ctx⟩ := frame
    unwind h using [sub, whnf, formerWhnfKey]
    all_goals first
      | (have next := ih _ _ _ _ _ _ h
         cases out <;> simp only at next ⊢ <;> former_finish keeps laws)
      | (cases Result.ok_injective h; simp only; former_finish keeps laws)

include laws in
private theorem formerOpenFrame {ck : check.Checker} {ty : U32} {np : Usize} {first : Bool}
    {params : alloc.vec.Vec U32} {out}
    (h : inductive.type_former_telescope ck ty np first params = .ok out) :
    keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  unfold inductive.type_former_telescope at h
  obtain ⟨⟨r, mid⟩, whnf, h⟩ := bind_eq_ok h
  have pre := ruleWhnfFrame laws whnf
  have ctx := congrArg NamesKey.context (formerWhnfKey whnf)
  cases r with
  | Err _ => cases Result.ok_injective h; exact ⟨pre, ctx⟩
  | Ok _ =>
    obtain ⟨result, opened, h⟩ := bind_eq_ok h
    have post := formerOpenLoop laws ty np first _ _ _ _ _ _ opened
    cases result <;> cases Result.ok_injective h <;> exact ⟨laws.trans pre post.1, post.2.trans ctx⟩

include laws in
private theorem formerTypeLoop (inds : Slice inductive.Ind) (np : Usize) :
    ∀ it ck params res indices out,
      inductive.check_type_formers_loop inds it ck np params res indices = .ok out →
        keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  partial_induct inductive.check_type_formers_loop
  intro loop ih it ck params res indices out h
  let inferSort := @ruleInferSortFrame keeps laws
  let telescope := @formerOpenFrame keeps laws
  let ensure := @formerEnsureFrame keeps laws
  unwind h using [inferSort, telescope, ensure, formerInferKey]
  all_goals first
    | (have := ih _ _ _ _ _ _ h; former_finish keeps laws)
    | (cases Result.ok_injective h; former_finish keeps laws)

include laws in
private theorem formerTypesFrame {ck : check.Checker} {inds : Slice inductive.Ind} {np : Usize}
    {params : alloc.vec.Vec U32} {out}
    (h : inductive.check_type_formers ck inds np params = .ok out) :
    keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  unfold inductive.check_type_formers at h
  iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact formerTypeLoop laws inds np _ _ _ _ _ _ h

include laws in
/-- Checking the type formers and constructor parameter domains preserves the checker
term frame and context on both successful and rejected declarations. -/
theorem checkFormersAndDomainsFrame {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32} {out}
    (h : inductive.check_formers_and_domains ck inds ctors np params = .ok out) :
    keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  unfold inductive.check_formers_and_domains at h
  let types := @formerTypesFrame keeps laws
  let domains := @formerDomainsFrame keeps laws
  unwind h using [types, domains]
  all_goals (cases Result.ok_injective h; former_finish keeps laws)

end FormerFrames

section RecursorFrames
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
  (binds : CheckerBindFrame keeps)

include laws binds in
private theorem recursorRuleLoopFrame (self : inductive.Recursors) :
    ∀ iter ck ihs out, inductive.Recursors.rule_loop self iter ck ihs = .ok out →
      keeps ck.en.t out.1.en.t := by
  partial_induct inductive.Recursors.rule_loop
  intro loop ih iter ck ihs out h
  let verifierConst := @recursorConstantFrame keeps laws
  let verifierApps := @recursorAppsFrame keeps laws
  let queryApp := @recursorAppTermFrame keeps laws
  let queryBind := @CheckerBindFrame.step keeps binds
  unwind h using [verifierConst, verifierApps, queryApp, queryBind]
  all_goals first
    | (have := ih _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws binds in
private theorem recursorRuleLoopFrame' {self : inductive.Recursors} {iter} {ck : check.Checker}
    {ihs : alloc.vec.Vec U32} {out : check.Checker × alloc.vec.Vec U32}
    (h : inductive.Recursors.rule_loop self iter ck ihs = .ok out) : keeps ck.en.t out.1.en.t :=
  recursorRuleLoopFrame laws binds self _ _ _ _ h

include laws binds in
private theorem recursorRuleFrame {self : inductive.Recursors} {ck : check.Checker}
    {ctor minor : U32} {fields : Slice U32} {recursive} {out : env.Rule × check.Checker}
    (h : inductive.Recursors.rule self ck ctor fields recursive minor = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.Recursors.rule.eq_def] at h
  let ruleLoop := @recursorRuleLoopFrame' keeps laws binds
  let verifierApps := @recursorAppsFrame keeps laws
  let queryBind := @CheckerBindFrame.step keeps binds
  unwind h using [ruleLoop, verifierApps, queryBind]
  rec_terms_return h keeps laws

include laws binds in
private theorem recursorRulesLoopFrame (self : inductive.Recursors) (flag large : Bool)
    (owner : U32) (first : Usize) :
    ∀ iter ck rules out,
      inductive.Recursors.rules_loop self iter flag large ck owner first rules = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.Recursors.rules_loop
  intro loop ih iter ck rules out h
  let rule := @recursorRuleFrame keeps laws binds
  unwind h using [rule]
  all_goals first
    | (have := ih _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws binds in
private theorem recursorRulesFrame {self : inductive.Recursors} {ck : check.Checker}
    {owner : U32} {ctors : Slice inductive.Ctor} {args} {first : Usize}
    {out : alloc.vec.Vec env.Rule × check.Checker}
    (h : inductive.Recursors.rules self ck owner ctors args first = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.Recursors.rules.eq_def] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact recursorRulesLoopFrame laws binds _ _ _ _ _ _ _ _ _ h

include laws binds in
private theorem recursorDeclsLoopFrame (self : inductive.Recursors)
    (inds : Slice inductive.Ind) (infos : Slice inductive.Info)
    (ctors : Slice inductive.Ctor) (args : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))) (flag large : Bool) :
    ∀ iter ck decls minor out,
      inductive.Recursors.declarations_loop self inds infos ctors args iter flag large ck decls minor =
        .ok out → keeps ck.en.t out.2.en.t := by
  partial_induct inductive.Recursors.declarations_loop
  intro loop ih iter ck decls minor out h
  let verifierApps := @recursorAppsFrame keeps laws
  let queryApp := @recursorAppTermFrame keeps laws
  let queryBind := @CheckerBindFrame.step keeps binds
  let rules := @recursorRulesFrame keeps laws binds
  unwind h using [verifierApps, queryApp, queryBind, rules]
  all_goals first
    | (have := ih _ _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws binds in
private theorem recursorDeclsFrame {self : inductive.Recursors} {ck : check.Checker}
    {inds : Slice inductive.Ind} {infos : Slice inductive.Info} {ctors : Slice inductive.Ctor}
    {args} {out : alloc.vec.Vec env.Decl × check.Checker}
    (h : inductive.Recursors.declarations self ck inds infos ctors args = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.Recursors.declarations.eq_def] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact recursorDeclsLoopFrame laws binds _ _ _ _ _ _ _ _ _ _ _ _ h

include laws in
private theorem binderLocalsLoopFrame :
    ∀ iter ck ty locals out, inductive.binder_locals_loop iter ck ty locals = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.binder_locals_loop
  intro loop ih iter ck ty locals out h
  let rulePi := @rulePiFrame keeps laws
  let unannotated := @unannotatedFrame keeps laws
  let checkedLocal := @checkedLocalFrame keeps laws
  let termsSubst := @termsSubstFrame keeps laws
  unwind h using [rulePi, unannotated, checkedLocal, termsSubst]
  all_goals first
    | (have := ih _ _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws in
private theorem binderLocalsFrame {ck : check.Checker} {ty : U32} {count : Usize} {out}
    (h : inductive.binder_locals ck ty count = .ok out) : keeps ck.en.t out.2.en.t :=
  binderLocalsLoopFrame laws _ _ _ _ _ h

include laws in
private theorem instantiatePisLoopFrame :
    ∀ iter ck ty out, inductive.instantiate_pis_loop iter ck ty = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.instantiate_pis_loop
  intro loop ih iter ck ty out h
  let rulePi := @rulePiFrame keeps laws
  let termsSubst := @termsSubstFrame keeps laws
  unwind h using [rulePi, termsSubst]
  all_goals first
    | (have := ih _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws in
private theorem instantiatePisFrame {ck : check.Checker} {ty : U32} {vals : Slice U32} {out}
    (h : inductive.instantiate_pis ck ty vals = .ok out) : keeps ck.en.t out.2.en.t := by
  rw [inductive.instantiate_pis.eq_def] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact instantiatePisLoopFrame laws _ _ _ _ h

include laws in
private theorem indexLocalsLoopFrame :
    ∀ ck ty indices ev ctx out, inductive.index_locals_loop ck ty indices ev ctx = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.index_locals_loop
  intro loop ih ck ty indices ev ctx out h
  let ruleWhnf := @ruleWhnfFrame keeps laws
  let unannotated := @unannotatedFrame keeps laws
  let checkedLocal := @checkedLocalFrame keeps laws
  let termsSubst := @termsSubstFrame keeps laws
  unwind h using [ruleWhnf, unannotated, checkedLocal, termsSubst]
  all_goals first
    | (have := ih _ _ _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws in
private theorem indexLocalsFrame {ck : check.Checker} {ty : U32} {out}
    (h : inductive.index_locals ck ty = .ok out) : keeps ck.en.t out.2.en.t :=
  indexLocalsLoopFrame laws _ _ _ _ _ _ h

include laws binds in
private theorem motiveInfoFrame {ck : check.Checker} {ind : inductive.Ind}
    {params levels : Slice U32} {elim : U32} {out}
    (h : inductive.motive_info ck ind params levels elim = .ok out) : keeps ck.en.t out.2.en.t := by
  rw [inductive.motive_info.eq_def] at h
  let instantiatePis := @instantiatePisFrame keeps laws
  let indexLocals := @indexLocalsFrame keeps laws
  let verifierConst := @recursorConstantFrame keeps laws
  let verifierApps := @recursorAppsFrame keeps laws
  let checkedLocal := @checkedLocalFrame keeps laws
  let queryNode := @CheckerTermFrame.node keeps laws
  let queryBind := @CheckerBindFrame.step keeps binds
  unwind h using [instantiatePis, indexLocals, verifierConst, verifierApps, checkedLocal, queryNode,
    queryBind]
  all_goals rec_terms_return h keeps laws

include laws binds in
private theorem motiveInfosLoopFrame (params levels : Slice U32) (elim : U32) :
    ∀ iter ck infos out, inductive.motive_infos_loop params levels iter ck elim infos = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.motive_infos_loop
  intro loop ih iter ck infos out h
  let motiveInfo := @motiveInfoFrame keeps laws binds
  unwind h using [motiveInfo]
  all_goals first
    | (have := ih _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws binds in
private theorem motiveInfosFrame {ck : check.Checker} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {elim : U32} {out}
    (h : inductive.motive_infos ck inds params levels elim = .ok out) : keeps ck.en.t out.2.en.t := by
  rw [inductive.motive_infos.eq_def] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact motiveInfosLoopFrame laws binds _ _ _ _ _ _ _ h

include laws in
private theorem ctorParamsCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro cap ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, cap'⟩, call, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  erw [inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_def] at call
  unwind call
  rec_terms_return call keeps laws

include laws in
private theorem ctorFieldsCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro cap ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, cap'⟩, call, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  erw [inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_def] at call
  let unannotated := @unannotatedFrame keeps laws
  let checkedLocal := @checkedLocalFrame keeps laws
  unwind call using [unannotated, checkedLocal]
  all_goals rec_terms_return call keeps laws

include laws in
private theorem minorCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro cap ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, cap'⟩, call, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  erw [inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_def] at call
  let unannotated := @unannotatedFrame keeps laws
  let checkedLocal := @checkedLocalFrame keeps laws
  unwind call using [unannotated, checkedLocal]
  all_goals rec_terms_return call keeps laws

include laws in
/-- Opening constructor parameters and fields preserves the checker term frame. -/
theorem ctorFieldsFrame {ck : check.Checker} {ctor : inductive.Ctor}
    {params : Slice U32} {out}
    (h : inductive.ctor_fields ck ctor params = .ok out) : keeps ck.en.t out.2.en.t := by
  rw [inductive.ctor_fields.eq_def] at h
  obtain ⟨⟨r, mid⟩, call, h⟩ := bind_eq_ok h
  have kept := ruleTelescopeLoopFrame laws _ (ctorParamsCallbackFrame laws) _ _ _ _ _ call
  cases r with
  | Err err => cases Result.ok_injective h; exact kept
  | Ok val =>
    obtain ⟨ps, ty⟩ := val
    change (if alloc.vec.Vec.len ps < Slice.len params then _ else _) = _ at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact kept
    · exact laws.trans kept (ruleTelescopeLoopFrame laws _ (ctorFieldsCallbackFrame laws) _ _ _ _ _ h)

include laws in
private theorem minorTelescopeFrame {ck : check.Checker} {shape : U32}
    {opened : inductive.minor_premise.closure} {out}
    (h : check.Checker.telescope
      inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck shape opened = .ok out) : keeps ck.en.t out.2.en.t :=
  ruleTelescopeLoopFrame laws _ (minorCallbackFrame laws) _ _ _ _ _ h

include laws in
private theorem indAppFrame {ck : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {out}
    (h : inductive.ind_app ck e inds params levels = .ok out) : keeps ck.en.t out.2.en.t :=
  laws.of_eq (congrArg (fun c : check.Checker => c.en.t)
    (Layered.Check.ind_app_checker (o := out.1) h))

private abbrev MinorEntry := U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32
private abbrev MinorOut :=
  (core.result.Result (U32 × alloc.vec.Vec U32 × alloc.vec.Vec MinorEntry)
    (error_ast.Error error.Diagnostic) × check.Checker) ⊕
      (U32 × alloc.vec.Vec MinorEntry × check.Checker)

private def minorOutTerms (out : MinorOut) : term.Terms :=
  match out with
  | .inl (_, ck) | .inr (_, _, ck) => ck.en.t

include laws binds in
private theorem minorPremiseLoopFrame (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ ck ctor fields ret idx indices cf cv cv1 mt mt1 ihs recs opened slice iter i msg
      packed extra metas ev ctx packed' extra' metas' ev' ctx' out,
      inductive.minor_premise_loop inds params levels motives ck ctor fields ret idx indices cf cv cv1 mt
        mt1 ihs recs opened slice iter i msg packed extra metas ev ctx packed' extra' metas' ev' ctx' = .ok out →
        keeps ck.en.t (minorOutTerms out) := by
  partial_induct inductive.minor_premise_loop
  intro loop ih ck ctor fields ret idx indices cf cv cv1 mt mt1 ihs recs opened slice iter i msg
    packed extra metas ev ctx packed' extra' metas' ev' ctx' out h
  let queryBind := @CheckerBindFrame.step keeps binds
  let checkedLocal := @checkedLocalFrame keeps laws
  let minorTelescope := @minorTelescopeFrame keeps laws
  let indApp := @indAppFrame keeps laws
  let verifierApps := @recursorAppsFrame keeps laws
  let queryApp := @recursorAppTermFrame keeps laws
  unwind h using [queryBind, checkedLocal, minorTelescope, indApp, verifierApps, queryApp]
  all_goals first
    | (have := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h;
        chain_checker_term_frame keeps laws)
    | (subst_pairs; cases Result.ok_injective h; simp only [minorOutTerms];
        chain_checker_term_frame keeps laws)

include laws binds in
private theorem minorPremiseLoopFrame' {inds params levels motives ck ctor fields ret idx indices
    cf cv cv1 mt mt1 ihs recs opened slice iter i msg packed extra metas ev ctx packed' extra' metas' ev' ctx' out}
    (h : inductive.minor_premise_loop inds params levels motives ck ctor fields ret idx indices cf cv cv1 mt
      mt1 ihs recs opened slice iter i msg packed extra metas ev ctx packed' extra' metas' ev' ctx' = .ok out) :
    keeps ck.en.t (minorOutTerms out) :=
  minorPremiseLoopFrame laws binds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

include laws binds in
private theorem minorPremiseFrame {ck : check.Checker} {ctor : inductive.Ctor}
    {shapes : Slice (Option (U32 × Usize))} {inds : Slice inductive.Ind}
    {params levels motives : Slice U32} {out}
    (h : inductive.minor_premise ck ctor shapes inds params levels motives = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.minor_premise.eq_def] at h
  let ctorFields := @ctorFieldsFrame keeps laws
  let indApp := @indAppFrame keeps laws
  let verifierConst := @recursorConstantFrame keeps laws
  let verifierApps := @recursorAppsFrame keeps laws
  let queryApp := @recursorAppTermFrame keeps laws
  let minorLoop := @minorPremiseLoopFrame' keeps laws binds
  unwind h using [ctorFields, indApp, verifierConst, verifierApps, queryApp, minorLoop]
  all_goals
    subst_pairs
    cases Result.ok_injective h
    simp only [minorOutTerms] at *
    chain_checker_term_frame keeps laws

include laws binds in
private theorem minorPremisesLoopFrame (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ iter ck minors args out,
      inductive.minor_premises_loop inds params levels motives iter ck minors args = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.minor_premises_loop
  intro loop ih iter ck minors args out h
  let minorPremise := @minorPremiseFrame keeps laws binds
  unwind h using [minorPremise]
  all_goals first
    | (have := ih _ _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws binds in
private theorem minorPremisesFrame {ck : check.Checker} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {inds : Slice inductive.Ind}
    {params levels motives : Slice U32} {out}
    (h : inductive.minor_premises ck ctors shapes inds params levels motives = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.minor_premises.eq_def] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact minorPremisesLoopFrame laws binds _ _ _ _ _ _ _ _ _ h

include laws binds in
/-- Recursor generation preserves any checker term frame that `bind` also preserves, on every
returned verdict. -/
theorem recursorDeclarationsFrame {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {kFlag hasLargeElim : Bool} {elim : U32} {out}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels kFlag hasLargeElim elim = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.recursor_declarations.eq_def] at h
  let termsParamLevels := @termsParamLevelsFrame keeps laws
  let binderLocals := @binderLocalsFrame keeps laws
  let motiveInfos := @motiveInfosFrame keeps laws binds
  let minorPremises := @minorPremisesFrame keeps laws binds
  let recursorDecls := @recursorDeclsFrame keeps laws binds
  unwind h using [termsParamLevels, binderLocals, motiveInfos, minorPremises, recursorDecls]
  all_goals rec_terms_return h keeps laws

end RecursorFrames

/-- Both tail exits keep the checker. The early exit carries an error. -/
theorem checkCtorTailChecker (inds : Slice inductive.Ind) :
    ∀ (ck : check.Checker) (c : inductive.Ctor) (result : U32) (isImp : Bool) (fields : inductive.Fields) (np : Usize)
      (rf opened : alloc.vec.Vec U32) (shapes : alloc.vec.Vec (Option (U32 × Usize)))
      (values : alloc.vec.Vec U32) (ty : U32) (count idx : Usize) (indices : alloc.vec.Vec U32)
      (iter : core.slice.iter.Iter U32) (i : inductive.Ind) (s : Slice scope_backend.PackedNode)
      (s1 : Slice (Array U32 2#usize)) (s2 : Slice env.DeclMeta) (e : env.Environment) (c1 : synthetic.Context)
      (s3 : Slice scope_backend.PackedNode) (s4 : Slice (Array U32 2#usize)) (s5 : Slice env.DeclMeta)
      (e1 : env.Environment) (c2 : synthetic.Context)
      (out : (core.result.Result (alloc.vec.Vec (Option (U32 × Usize)))
        (error_ast.Error error.Diagnostic) × check.Checker) ⊕ check.Checker),
      inductive.check_ctor_loop inds ck c result isImp fields np rf opened shapes values ty count idx
        indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2 = .ok out →
        match out with
        | .inl (r, ck') => ck' = ck ∧ ∃ err, r = .Err err
        | .inr ck' => ck' = ck := by
  partial_induct inductive.check_ctor_loop
  intro loop ih ck c result isImp fields np rf opened shapes values ty count idx indices iter i s s1 s2 e c1
    s3 s4 s5 e1 c2 out call
  obtain ⟨⟨next, nextIt⟩, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨branch, branchCall, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases branch with
  | inl result =>
    cases Result.ok_injective call
    unwind branchCall
    all_goals cases Result.ok_injective branchCall
    all_goals exact ⟨rfl, _, rfl⟩
  | inr sum =>
    cases sum with
    | inl args =>
      have same : args.1 = ck := by
        unwind branchCall
        all_goals cases Result.ok_injective branchCall
        rfl
      obtain ⟨nextCk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := args
      dsimp only at same
      subst nextCk
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call
    | inr ckOut =>
      cases Result.ok_injective call
      unwind branchCall
      all_goals cases Result.ok_injective branchCall
      rfl

/-- Discard the intermediate values of three successful binds, retaining the final call. -/
theorem bind_drop3 {α₁ α₂ α₃ β : Type} {a : Result α₁}
    {f₂ : α₁ → Result α₂} {f₃ : α₁ → α₂ → Result α₃}
    {k : α₁ → α₂ → α₃ → Result β} {v : β}
    (h : (a >>= fun x₁ => f₂ x₁ >>= fun x₂ => f₃ x₁ x₂ >>= fun x₃ => k x₁ x₂ x₃) = .ok v) :
    ∃ x₁ x₂ x₃, k x₁ x₂ x₃ = .ok v := by
  obtain ⟨x₁, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨x₂, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨x₃, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact ⟨x₁, x₂, x₃, h⟩

private theorem positiveExposeHeadFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck ck' : check.Checker} {e : U32} {res : Option U32}
    (hcall : inductive.expose_head ck e = .ok (res, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ keeps ck.en.t ck'.en.t := by
  have noExp : (none, ck) = (res, ck') →
      ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ keeps ck.en.t ck'.en.t := by
    intro h
    cases (Prod.mk.inj h).2
    exact ⟨rfl, laws.sameStores rfl rfl⟩
  unfold inductive.expose_head at hcall
  obtain ⟨⟨head, args⟩, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨store, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨view, _, hcall⟩ := bind_eq_ok hcall
  cases view with
  | Const nm empty =>
    obtain ⟨hidden, _, hcall⟩ := bind_eq_ok hcall
    cases hidden
    case true => exact noExp (Result.ok_injective hcall)
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨o, _, hcall⟩ := bind_eq_ok hcall
    cases o with
    | none => exact noExp (Result.ok_injective hcall)
    | some val =>
      obtain ⟨d0, _, hcall⟩ := bind_eq_ok hcall
      cases hkd : d0.kind with
      | Definition _ _ =>
        rw [hkd] at hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨d1, _, hcall⟩ := bind_eq_ok hcall
        by_cases h1 : d1.unsafe_ = true
        · simp only [h1, ↓reduceIte] at hcall
          exact noExp (Result.ok_injective hcall)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcall
          obtain ⟨d2, _, hcall⟩ := bind_eq_ok hcall
          by_cases h2 : d2.«partial» = true
          · simp only [h2, ↓reduceIte] at hcall
            exact noExp (Result.ok_injective hcall)
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcall
            obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
            obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
            split at hcall
            · exact noExp (Result.ok_injective hcall)
            · obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨⟨_, mid⟩, hinst, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨⟨_, t2⟩, happs, hcall⟩ := bind_eq_ok hcall
              cases (Prod.mk.inj (Result.ok_injective hcall)).2
              exact ⟨rfl, laws.trans (laws.instantiate hinst) (recursorAppsFrame laws happs)⟩
      | _ =>
        rw [hkd] at hcall
        exact noExp (Result.ok_injective hcall)
  | Lam _ _ =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨first, _, hcall⟩ := bind_eq_ok hcall
    cases first with
    | none => exact noExp (Result.ok_injective hcall)
    | some _ =>
      obtain ⟨⟨_, _⟩, hsub, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨_, _⟩, happs, hcall⟩ := bind_eq_ok hcall
      cases (Prod.mk.inj (Result.ok_injective hcall)).2
      exact ⟨rfl, laws.trans (termsSubstFrame laws hsub) (recursorAppsFrame laws happs)⟩
  | Let _ _ _ =>
    obtain ⟨⟨_, _⟩, hsub, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨_, _⟩, happs, hcall⟩ := bind_eq_ok hcall
    cases (Prod.mk.inj (Result.ok_injective hcall)).2
    exact ⟨rfl, laws.trans (termsSubstFrame laws hsub) (recursorAppsFrame laws happs)⟩
  | _ => exact noExp (Result.ok_injective hcall)

private theorem positiveExposeHeadCtx {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck ck' : check.Checker} {e : U32} {res : Option U32}
    (hcall : inductive.expose_head ck e = .ok (res, ck')) :
    ck'.en.context = ck.en.context := by
  have eq := (positiveExposeHeadFrame laws hcall).1
  rw [eq]

private theorem positiveCheckedCtx {ck ck' : check.Checker} {e : U32} {binder : Option U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.checked_local ck e binder = .ok (r, ck')) :
    ck'.en.context = ck.en.context := by
  have h := congrArg NamesKey.context (formerCheckedKey run)
  simpa [NamesKey.of] using h

private theorem positiveLoopFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps)
    (inds : Slice inductive.Ind) (params levels earlier : Slice U32)
    (arg : U32 × Usize) (names : alloc.vec.Vec U32) :
    ∀ (ck : check.Checker) (e : U32) (xs : alloc.vec.Vec U32) out,
      inductive.positive_loop inds params levels earlier ck e xs arg names = .ok out →
      keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  partial_induct inductive.positive_loop
  intro loop ih ck e xs out call
  obtain ⟨occurs, _, call⟩ := bind_eq_ok call
  obtain ⟨first, select, call⟩ := bind_eq_ok call
  have firstShape : match first with
      | .inl _ => True
      | .inr p => p.2 = ck ∧ p.1 = .Ok none := by
    split at select
    · cases Result.ok_injective select; trivial
    · iterate 2 obtain ⟨_, _, select⟩ := bind_eq_ok select
      split at select <;> cases Result.ok_injective select <;> first | exact ⟨rfl, rfl⟩ | trivial
  cases first with
  | inr out' =>
    cases Result.ok_injective call
    obtain ⟨same, _⟩ := firstShape
    rw [same]
    exact ⟨laws.refl _, rfl⟩
  | inl u =>
    obtain ⟨⟨contractum, mid⟩, expose, call⟩ := bind_eq_ok call
    have hmidKeep : keeps ck.en.t mid.en.t := (positiveExposeHeadFrame laws expose).2
    have hmidCtx : mid.en.context = ck.en.context := positiveExposeHeadCtx laws expose
    obtain ⟨branch, choose, call⟩ := bind_eq_ok call
    have frame : match branch with
        | .inl p => keeps mid.en.t p.1.en.t ∧ p.1.en.context = mid.en.context
        | .inr p => keeps mid.en.t p.2.en.t ∧ p.2.en.context = mid.en.context := by
      cases contractum with
      | some head =>
        obtain ⟨⟨r, budget⟩, _, choose⟩ := bind_eq_ok choose
        cases r with
        | Err error =>
          cases Result.ok_injective choose
          exact ⟨laws.sameStores rfl rfl, rfl⟩
        | Ok value =>
          cases Result.ok_injective choose
          exact ⟨laws.sameStores rfl rfl, rfl⟩
      | none =>
        obtain ⟨store, deref, choose⟩ := bind_eq_ok choose
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at deref
        cases Result.ok_injective deref
        obtain ⟨view, read, choose⟩ := bind_eq_ok choose
        by_cases hpi : ∃ a b, view = .Pi a b
        · obtain ⟨a, b, rfl⟩ := hpi
          obtain ⟨_, _, choose⟩ := bind_eq_ok choose
          split at choose
          · simp only [lift, bind_ok] at choose
            obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
            obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
            obtain ⟨_, _, choose⟩ := bind_eq_ok choose
            obtain ⟨_, _, choose⟩ := bind_eq_ok choose
            cases Result.ok_injective choose
            exact ⟨laws.refl _, rfl⟩
          · obtain ⟨r, _, choose⟩ := bind_eq_ok choose
            cases r with
            | Err error =>
              cases Result.ok_injective choose
              exact ⟨laws.refl _, rfl⟩
            | Ok done =>
              obtain ⟨⟨domain, ck1⟩, unannotated, choose⟩ := bind_eq_ok choose
              obtain ⟨⟨localR, ck2⟩, create, choose⟩ := bind_eq_ok choose
              have kept12 : keeps mid.en.t ck2.en.t :=
                laws.trans (unannotatedFrame laws unannotated) (checkedLocalFrame laws create)
              have ctx12 : ck2.en.context = mid.en.context :=
                (positiveCheckedCtx create).trans (formerStripKey unannotated)
              cases localR with
              | Err error =>
                cases Result.ok_injective choose
                exact ⟨kept12, ctx12⟩
              | Ok value =>
                obtain ⟨_, push, choose⟩ := bind_eq_ok choose
                obtain ⟨⟨term, store⟩, substitute, choose⟩ := bind_eq_ok choose
                cases Result.ok_injective choose
                refine ⟨laws.trans kept12 (termsSubstFrame laws substitute), ?_⟩
                simpa using ctx12
        · split at choose
          · exact (hpi ⟨_, _, rfl⟩).elim
          obtain ⟨⟨app, after⟩, indApp, choose⟩ := bind_eq_ok choose
          have hck1 : after = mid := Layered.Check.ind_app_checker (o := app) indApp
          subst after
          dsimp! only at choose
          split at choose
          · obtain ⟨r, _, choose⟩ := bind_eq_ok choose
            cases r with
            | Err error => cases Result.ok_injective choose; exact ⟨laws.refl _, rfl⟩
            | Ok done => cases Result.ok_injective choose; exact ⟨laws.refl _, rfl⟩
          · obtain ⟨_, _, choose⟩ := bind_eq_ok choose
            split at choose
            · simp only [lift, bind_ok] at choose
              obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
              obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
              obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
              cases Result.ok_injective choose
              exact ⟨laws.refl _, rfl⟩
            · split at choose
              · simp only [lift, bind_ok] at choose
                obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
                obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
                obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                cases Result.ok_injective choose
                exact ⟨laws.refl _, rfl⟩
              · obtain ⟨r, _, choose⟩ := bind_eq_ok choose
                cases r with
                | Err error =>
                  cases Result.ok_injective choose
                  exact ⟨laws.refl _, rfl⟩
                | Ok done =>
                  simp only [lift, bind_ok] at choose
                  obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
                  obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
                  obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                  obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                  cases Result.ok_injective choose
                  exact ⟨laws.refl _, rfl⟩
    cases branch with
    | inr out' =>
      cases Result.ok_injective call
      exact ⟨laws.trans hmidKeep frame.1, frame.2.trans hmidCtx⟩
    | inl p =>
      obtain ⟨next, nextExpr, values⟩ := p
      have total : keeps ck.en.t next.en.t := laws.trans hmidKeep frame.1
      have totalCtx : next.en.context = ck.en.context := frame.2.trans hmidCtx
      obtain ⟨tail, tailCtx⟩ := ih next nextExpr values out call
      exact ⟨laws.trans total tail, tailCtx.trans totalCtx⟩

private theorem positiveFrame {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {ck : check.Checker} {e : U32} {inds : Slice inductive.Ind} {params levels earlier : Slice U32}
    {xs : alloc.vec.Vec U32} {arg : U32 × Usize} {out}
    (h : inductive.positive ck e inds params levels earlier xs arg = .ok out) :
    keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  unfold inductive.positive at h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact positiveLoopFrame laws inds params levels earlier arg _ ck e xs out h

section CtorFrames
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)

private theorem ctorIndAppContext {ck : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {out} (h : inductive.ind_app ck e inds params levels = .ok out) :
    out.2.en.context = ck.en.context :=
  congrArg (fun c : check.Checker => c.en.context) (Layered.Check.ind_app_checker (o := out.1) h)

include laws in
private theorem ctorRecursiveLoop (inds : Slice inductive.Ind) (params levels : Slice U32) :
    ∀ ck e xs ev ctx out, inductive.recursive_argument_loop inds params levels ck e xs ev ctx = .ok out →
      keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  partial_induct inductive.recursive_argument_loop
  intro loop ih ck e xs ev ctx out h
  let whnf := @ruleWhnfFrame keeps laws
  let strip := @unannotatedFrame keeps laws
  let checked := @checkedLocalFrame keeps laws
  let subst := @termsSubstFrame keeps laws
  let app := @indAppFrame keeps laws
  unwind h using [whnf, strip, checked, subst, app, formerWhnfKey, formerStripKey, formerCheckedKey, ctorIndAppContext]
  all_goals first
    | (have := ih _ _ _ _ _ _ h; former_finish keeps laws)
    | (cases Result.ok_injective h; former_finish keeps laws)

include laws in
private theorem ctorRecursiveFrame {ck : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {out} (h : inductive.recursive_argument ck e inds params levels = .ok out) :
    keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context :=
  ctorRecursiveLoop laws inds params levels _ _ _ _ _ _ h

variable (binds : CheckerBindFrame keeps)

include laws in
private theorem ctorParamFrame :
    ∀ c i s c1 v b i1 f s1 s2 v1 v2 ck count a out,
      CtorStep.parameter c i s c1 v b i1 f s1 s2 v1 v2 ck count a = .ok out →
        keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  intro c i s c1 v b i1 f s1 s2 v1 v2 ck count a out h
  unfold CtorStep.parameter at h
  let inferSort := @ruleInferSortFrame keeps laws
  let defeq := @recursorCheckerDefeqFrame keeps laws
  unwind h using [inferSort, defeq, formerInferKey, queryDefEqKey]
  all_goals (cases Result.ok_injective h; former_finish keeps laws)

include laws in
private theorem ctorShapeFrame :
    ∀ c i s c1 v b i1 f s1 s2 v1 v2 count a ck out,
      CtorStep.fieldShape c i s c1 v b i1 f s1 s2 v1 v2 count a ck = .ok out →
        match out with
        | .inl (_, _, mid, _) => keeps ck.en.t mid.en.t ∧ mid.en.context = ck.en.context
        | .inr (_, mid, _) => keeps ck.en.t mid.en.t ∧ mid.en.context = ck.en.context := by
  intro c i s c1 v b i1 f s1 s2 v1 v2 count a ck out h
  unfold CtorStep.fieldShape at h
  let recursive := @ctorRecursiveFrame keeps laws
  let positive := @positiveFrame keeps laws
  unwind h using [recursive, positive]
  all_goals (cases Result.ok_injective h; dsimp only; former_finish keeps laws)

include laws binds in
private theorem ctorFieldFrame :
    ∀ c i s c1 v b i1 f s1 s2 v1 v2 ck count a binder out,
      CtorStep.field c i s c1 v b i1 f s1 s2 v1 v2 ck count a binder = .ok out →
        keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  intro c i s c1 v b i1 f s1 s2 v1 v2 ck count a binder out h
  rw [CtorStep.fieldSplit] at h
  obtain ⟨⟨r, mid⟩, infer, h⟩ := bind_eq_ok h
  have pre := ruleInferSortFrame laws infer
  have key := formerInferKey infer
  cases r with
  | Err _ => cases Result.ok_injective h; former_finish keeps laws
  | Ok _ =>

    obtain ⟨branch, chose, h⟩ := bind_eq_ok h
    cases branch with
    | inr _ =>
      cases Result.ok_injective h
      unwind chose
      all_goals cases Result.ok_injective chose
      former_finish keeps laws
    | inl ck1 =>
      have same : ck1 = mid := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at chose
        all_goals unwind chose
        all_goals cases Result.ok_injective chose
        all_goals rfl
      subst ck1
      obtain ⟨status, select, h⟩ := bind_eq_ok h
      have step := ctorShapeFrame laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ select
      cases status with
      | inr failure =>
        obtain ⟨_, _, _⟩ := failure
        cases Result.ok_injective h
        dsimp only at step
        former_finish keeps laws
      | inl success =>
        obtain ⟨_, _, _, _⟩ := success
        dsimp only at step
        obtain ⟨⟨_, _⟩, strip, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, localRun, h⟩ := bind_eq_ok h
        have clean := unannotatedFrame laws strip
        have ctx := formerStripKey strip
        have loc := checkerLocalFrame laws localRun
        have lk := queryCheckerLocalKey localRun
        let bindStep := @CheckerBindFrame.step keeps binds
        unwind h using [bindStep, queryBindKey]
        all_goals (cases Result.ok_injective h; former_finish keeps laws)

include laws binds in
private theorem ctorCallbackTerms {cap : inductive.check_ctor.closure} {ck : check.Checker}
    {i : Usize} {a b : U32} {out}
    (h : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut12CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cap (ck, i, a, b) = .ok out) :
    keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  rw [CtorStep.split] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := cap
  dsimp! only at h
  split at h
  · exact ctorParamFrame laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  · exact ctorFieldFrame laws binds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

include laws binds in
private theorem ctorTeleTerms :
    ∀ k0 k1 k2 ck cap xs body out,
      check.Checker.telescope01check_ctorclosure_loop k0 k1 k2 ck cap xs body = .ok out →
        keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  partial_induct check.Checker.telescope01check_ctorclosure_loop
  intro loop ih k0 k1 k2 ck cap xs body out h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨view, _, h⟩ := bind_eq_ok h
  cases view
  case Pi =>
    obtain ⟨⟨_, _⟩, sub, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, mid, _⟩, call, h⟩ := bind_eq_ok h
    obtain ⟨step, same⟩ := ctorCallbackTerms laws binds call
    have grow := laws.trans (laws.substMany sub) step
    cases r with
    | Err _ => cases Result.ok_injective h; exact ⟨grow, same⟩
    | Ok value =>
      cases value with
      | none =>
        obtain ⟨⟨_, _⟩, tail, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨laws.trans grow (laws.substMany tail), same⟩
      | some _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rest, ctx⟩ := ih _ _ _ _ _ _ _ _ h
        exact ⟨laws.trans grow rest, ctx.trans same⟩
  all_goals
    obtain ⟨⟨_, _⟩, sub, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨laws.substMany sub, rfl⟩

include laws binds in
private theorem ctorSingleTerms {ck : check.Checker} {c : inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {res : U32} {isImp : Bool} {fields : inductive.Fields} {out}
    (h : inductive.check_ctor ck c inds params levels res isImp fields = .ok out) :
    keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  unfold inductive.check_ctor at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨init, mid⟩, infer, h⟩ := bind_eq_ok h
  have pre := ruleInferSortFrame laws infer
  have key := formerInferKey infer
  cases init with
  | Err _ => cases Result.ok_injective h; former_finish keeps laws
  | Ok _ =>
    obtain ⟨⟨r, opened, _⟩, tele, h⟩ := bind_eq_ok h
    erw [check.Checker.telescope01check_ctorclosure.eq_def] at tele
    dsimp! only at tele
    obtain ⟨⟨_, _, _⟩, body, tele⟩ := bind_eq_ok tele
    have same := congrArg (fun p => p.2.1) (Result.ok_injective tele)
    dsimp only at same
    subst opened
    obtain ⟨keep, ctx⟩ := ctorTeleTerms laws binds _ _ _ _ _ _ _ _ body
    have frame := laws.trans pre keep
    have eq := ctx.trans (congrArg NamesKey.context key)
    cases r with
    | Err _ => cases Result.ok_injective h; exact ⟨frame, eq⟩
    | Ok value =>
      obtain ⟨_, _⟩ := value
      dsimp! only at h
      obtain ⟨⟨app, after⟩, read, h⟩ := bind_eq_ok h
      cases Layered.Check.ind_app_checker read
      cases app with
      | none =>
        simp only [lift, bind_ok] at h
        iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨frame, eq⟩
      | some found =>
        obtain ⟨_, _⟩ := found
        dsimp! only at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨exit, run, h⟩ := bind_eq_ok h
        have tail := checkCtorTailChecker inds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run
        cases exit with
        | inl pair =>
          obtain ⟨_, _⟩ := pair
          obtain ⟨rfl, _, rfl⟩ := tail
          cases Result.ok_injective h
          exact ⟨frame, eq⟩
        | inr ckOut =>
          cases tail
          cases Result.ok_injective h
          exact ⟨frame, eq⟩

include laws binds in
private theorem ctorListTerms (inds : Slice inductive.Ind) (params levels : Slice U32)
    (res : U32) (isImp : Bool) (fields : inductive.Fields) :
    ∀ it ck shapes out,
      inductive.check_ctors_loop inds params levels it ck res isImp fields shapes = .ok out →
        keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  partial_induct inductive.check_ctors_loop
  intro loop ih it ck shapes out h
  let single := @ctorSingleTerms keeps laws binds
  unwind h using [single]
  all_goals first
    | (have := ih _ _ _ _ h; former_finish keeps laws)
    | (cases Result.ok_injective h; former_finish keeps laws)

include laws binds in
/-- Checking constructors in positive or restored mode preserves the term frame and
the checker context on both verdicts. -/
theorem checkCtorsFrame {ck : check.Checker} {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {res : U32} {isImp : Bool} {fields : inductive.Fields} {out}
    (h : inductive.check_ctors ck ctors inds params levels res isImp fields = .ok out) :
    keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  unfold inductive.check_ctors at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact ctorListTerms laws binds inds params levels res isImp fields _ _ _ _ h

end CtorFrames

/-- Recursor generation preserves the leases and backing of the checker term store. -/
theorem recursorDeclarationsBacking {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {kFlag hasLargeElim : Bool} {elim : U32} {out}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels kFlag hasLargeElim elim = .ok out) :
    TermsBackingKept ck.en.t out.2.en.t :=
  recursorDeclarationsFrame checkerBackingFrame checkerBindBacking h

end QueryBacking

/-- `get_decl` on an unpoisoned input (`Rep`) returns an installed row whose handle `n` denotes
`nm` and which denotes an entry in `allRows k.entries` matching `nm`. -/
theorem get_decl_rep_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {n : U32} {raw : env.Decl}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.get_decl s n = .ok (.Ok raw)) :
    ∃ nm, DenotesName s n nm ∧
      ∃ row ∈ Model.allRows k.entries, DenotesRow s raw row ∧ row.name = nm := by
  obtain ⟨_, _, _, rows, _⟩ := hrep
  have hit := (env_get_rows rows.envRows n raw).mp hcall
  obtain ⟨row, mem, den⟩ := rows.sound n raw hit
  exact ⟨row.name, rows.envRows.names n raw hit ▸ den.name, row, mem, den, rfl⟩

/-- `get_decl` on a failed input (`RepFailed`, co-signed Flag 2a-4): returns an installed row whose
handle `n` denotes `nm`, denoting some `row : Model.Row` with `row.name = nm` that agrees with
every accepted row `r ∈ allRows k.entries` sharing `nm`. -/
theorem get_decl_failed_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {n : U32} {raw : env.Decl}
    (hfail : RepFailed s k g ctr)
    (hcall : parse.Input.get_decl s n = .ok (.Ok raw)) :
    ∃ nm row, DenotesName s n nm ∧ DenotesRow s raw row ∧ row.name = nm ∧
      ∀ r ∈ Model.allRows k.entries, r.name = nm → DenotesRow s raw r := by
  obtain ⟨_, _, phys, rows, _⟩ := hfail
  have hit := (env_get_rows phys.envRows n raw).mp hcall
  obtain ⟨row, den⟩ := denotesRow_total_of_wf phys hit
  have dn : DenotesName s n row.name := phys.envRows.names n raw hit ▸ den.name
  refine ⟨row.name, row, dn, den, rfl, ?_⟩
  intro r mem ename
  obtain ⟨handle, other, hother, dr⟩ := rows r mem
  have dh : DenotesName s handle row.name := by
    rw [← ename, ← phys.envRows.names handle other hother]
    exact dr.name
  rw [DenotesName.inj phys.keys dh dn, hit] at hother
  rw [Option.some.inj hother]
  exact dr

/-- `name_key` returns the exact cell in `s.env.name_keys` at `n` (forcing `n` in-range). -/
theorem name_key_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {n : U32} {nk : env.NameKey}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.name_key s n = .ok nk) :
    arenaCell s.env.name_keys n.val = some nk ∧ n.val < arenaLen s.env.name_keys := by
  unfold parse.Input.name_key env.Environment.name_key at hcall
  simp only [lift, bind_ok] at hcall
  have hcell := arenaCell_of_index (α := env.NameKey) hcall
  rw [Layered.Terms.cast_usize_val] at hcell
  exact ⟨hcell, hp.keys.tables.2.1.some_lt hcell⟩

/-- `get_level` returns the exact cell in `s.t.u.levels` at `l`. -/
theorem get_level_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {l : U32} {u : level_ast.Univ}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.get_level s l = .ok u) :
    arenaCell s.t.u.levels l.val = some u ∧ UnivNamesIn (arenaLen s.env.names) u := by
  unfold parse.Input.get_level at hcall
  simp only [lift, bind_ok] at hcall
  have hcell := arenaCell_of_index (α := level_ast.Univ) hcall
  rw [Layered.Terms.cast_usize_val] at hcell
  exact ⟨hcell, hp.termNames.levels _ _ hcell⟩

private theorem getElem?_of_index_usize {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : a.index_usize i = Result.ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

private theorem query_unpack_cell {sc : scope_backend.Storage} {e : U32}
    {n : expr_ast.Node} {L : verified_arena.Arena level_ast.Univ} (hw : TermStoreOK L sc) (h : scope_backend.Storage.unpack sc e = Result.ok n) : termCell sc e.val = some n := by
  unfold scope_backend.Storage.unpack at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell sc.packed e.val = some p := by
    have := hw.store.packed.arenaCell_of_packed_uncached hp
    rwa [Layered.Terms.cast_usize_val] at this
  obtain ⟨raw, hraw⟩ := hw.decodes e (hw.store.packed.some_lt hcell)
  obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hraw
  rw [termCell_eq, hcell, Option.bind_some] at hnd ⊢
  unfold packedTerm at hnd ⊢
  unfold scope_backend.Storage.unpack_packed scope_backend.PackedNode.decode_view at h
  cases hk : p.kind <;> simp only [hk, bind_ok] at h hnd ⊢
  case Bound | Free | «Sort» | App | Lam | Pi => cases Result.ok_injective h; rfl
  case Const =>
    obtain ⟨us, hus, h⟩ := bind_eq_ok h
    obtain ⟨levels, hl, _⟩ := Option.bind_eq_some_iff.mp hnd
    have hl' := const_universe_args_spec hw.store.level_args hw.store.levelArgsBound hl hus
    rw [hl, ← hl']
    simp only [smallvec.SmallVec.into_vec, bind_ok] at h
    unfold expr_ast.universe_args.UniverseArgs.new at h
    simp only [alloc.vec.Vec.is_empty, bind_ok, lift] at h
    unfold universeArgsOfList
    by_cases he : us.data.val = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte, bind_ok] at h ⊢
      cases Result.ok_injective h
      simp
    · have hne : us.data.val.isEmpty = false := by simpa using he
      simp only [hne, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      cases Result.ok_injective h
      simp only [Option.bind_eq_bind, Option.bind_some, he, ↓reduceIte, dite_eq_left (alloc.vec.Vec.property us.data)]
      congr
      exact Slice.ext _ _ (by rw [Slice.from_val]; rfl)
  case Let | Proj =>
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, hnv⟩ := bind_eq_ok hnv
    obtain ⟨v, hv, hnv⟩ := bind_eq_ok hnv
    obtain ⟨b, hb, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    dsimp only at h
    cases Result.ok_injective h
    unfold scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once at ha
    simp only [lift, bind_ok] at ha
    have hx := hw.store.extra.arenaCell_of_extra_uncached ha
    rw [Layered.Terms.cast_usize_val] at hx
    have h0 := getElem?_of_index_usize hv
    have h1 := getElem?_of_index_usize hb
    have hz0 : (0#usize).val = 0 := rfl
    have hz1 : (1#usize).val = 1 := rfl
    rw [hz0] at h0
    rw [hz1] at h1
    simp only [hx, Option.bind_eq_bind, Option.bind_some, h0, h1]
  case Nat =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    have hx := arenaCell_of_index (a := sc.nats) ha
    rw [Layered.Terms.cast_usize_val] at hx
    simp [hx]
  case Str =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    have hx := arenaCell_of_index (a := sc.strs) ha
    rw [Layered.Terms.cast_usize_val] at hx
    simp [hx]
  case ByteArray =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    have hx := arenaCell_of_index (a := sc.byte_arrays) ha
    rw [Layered.Terms.cast_usize_val] at hx
    simp [hx]

/-- `get_node` returns the node `s.t.scope` decodes at `e`. -/
theorem get_node_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {e : U32} {nd : expr_ast.Node}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.get_node s e = .ok nd) :
    termCell s.t.scope e.val = some nd ∧ NodeNamesIn (arenaLen s.env.names) nd := by
  simp only [parse.Input.get_node, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hcall
  have hc := query_unpack_cell hp.terms.store.terms hcall
  exact ⟨hc, hp.termNames.nodes _ _ hc⟩

end Layered.Stateful
