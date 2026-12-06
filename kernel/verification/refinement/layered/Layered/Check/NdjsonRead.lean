import Layered.Check.NdjsonFastLine
import Layered.Check.NdjsonInstall

/-!
# Reading an NDJSON Stream (`parse.rs:488-603`)

`read_inner` runs `ingest::lines` over the stream with a closure whose state is the number of the last
line, the input and the JSON scratch document. `ingest::lines` is external; on success it fed the closure the
stream's lines, numbered `1, 2, …` in order, each accepted, and handed back the last state (`IngestLinesLaw`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- The state of the closure of `read_inner`: the number of the last line, the input and the JSON scratch
document (`Types.lean:3592`). -/
abbrev ReadState := U64 × parse.Input × json.Document

/-- One accepted line of the closure of `read_inner` (`parse.rs:584-604`). -/
def ReadLineStep {T0 : Type} (inst : alloc.io.read.Read T0) (s s' : ReadState)
    (n : U64) : Prop :=
  ∃ (line : Slice U8) (len : Usize)
    (b0 b1 b2 : ReadState → ReadState),
    parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
      inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2)

/-- The closure of `read_inner` accepted the lines `ls`, numbered from `k + 1` on, from `s` to `s'`. -/
inductive LinesFrom {T0 : Type} (inst : alloc.io.read.Read T0) : Nat → ReadState → List (Slice U8) → ReadState → Prop
  | nil {k : Nat} {s : ReadState} : LinesFrom inst k s List.nil s
  | cons {k : Nat} {s s₁ s' : ReadState} {n : U64} {line : Slice U8} {ls : List (Slice U8)} {len : Usize}
      {b0 b1 b2 : ReadState → ReadState} :
      n.val = k + 1 →
      parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s₁, b0, b1, b2) →
      LinesFrom inst (k + 1) s₁ ls s' → LinesFrom inst k s (line :: ls) s'

/-- `ingest::lines` (`ingest.rs:363-397`) on success fed the closure the lines of the stream, numbered
`1, 2, …` in order, each accepted, and hands back the last state: its line number, input and document. The
lines of a stream are `streamLines inst input`. -/
def IngestLinesLaw (streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)) : Prop :=
  ∀ {T0 : Type} (inst : alloc.io.read.Read T0) (input : T0) (s₀ c c₁ c₂ : ReadState),
    ingest.linesT0read_innerclosure inst inst input s₀ = Result.ok (.Ok (), c, c₁, c₂) →
    ∃ s, LinesFrom inst 0 s₀ (streamLines inst input) s ∧ c.1 = s.1 ∧ c₁.2.1 = s.2.1 ∧ c₂.2.2 = s.2.2

/-- The state after an accepted line carries its number. -/
theorem ReadLineStep.line_no {T0 : Type} {inst : alloc.io.read.Read T0} {s s' : ReadState}
    {n : U64} (h : ReadLineStep inst s s' n) : s'.1 = n := by
  obtain ⟨line, len, b0, b1, b2, h⟩ := h
  unfold parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
    at h
  obtain ⟨i, i1, d⟩ := s
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · obtain ⟨⟨o, i2⟩, -, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases o with
    | some len' =>
      cases Result.ok_injective h
      rfl
    | none =>
      simp only at h
      split at h
      · obtain ⟨o1, -, h⟩ := bind_eq_ok h
        cases o1 with
        | none =>
          simp only at h
          iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
          iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).2
          rfl
        | some t =>
          obtain ⟨d1, value, thm, len'⟩ := t
          simp only at h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).2
          rfl
      · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
        iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        rfl
  · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    rfl

#print axioms ReadLineStep.line_no

theorem result_map_ok {T E U F : Type} {inst : core.ops.function.FnOnce F T U} {r : core.result.Result T E} {f : F}
    {y : U} (h : core.result.Result.map inst r f = Result.ok (.Ok y)) : ∃ x, r = .Ok x := by
  cases r with
  | Err e => cases Result.ok_injective h
  | Ok x => exact ⟨x, rfl⟩

theorem result_map_err_ok {T E F O : Type} {inst : core.ops.function.FnOnce O E F} {r : core.result.Result T E}
    {f : O} {y : T} (h : core.result.Result.map_err inst r f = Result.ok (.Ok y)) : r = .Ok y := by
  cases r with
  | Ok v => cases Result.ok_injective h; rfl
  | Err e =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

set_option hygiene false in
/-- The tail of a line the closure hands to `general_line` or `declaration`: the result was accepted. -/
local macro "accepted_tail" : tactic => `(tactic| (
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
  obtain ⟨hr2e, hs'⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨rfl, -⟩ := Prod.mk.inj hs'
  subst hr2e
  have hr1e := result_map_err_ok hr2
  subst hr1e
  obtain ⟨x, rfl⟩ := result_map_ok hr1))

/-- An accepted line (`parse.rs:584-604`): past the first line, a fast line, a fast declaration
installed by `declaration`, or a general line; the first line is a general line. -/
theorem readLineStep_cases {T0 : Type} {inst : alloc.io.read.Read T0} {s s' : ReadState} {n : U64}
    (h : ReadLineStep inst s s' n) :
    ∃ line : Slice U8,
      (n > 1#u64 ∧ ∃ (len : Usize), parse.Input.fast_line s.2.1 line = Result.ok (some len, s'.2.1) ∧ s'.2.2 = s.2.2) ∨
      (n > 1#u64 ∧ ∃ (i2 : parse.Input) (d : env.Decl) (value : U32) (thm : Bool) (len : Usize),
        parse.Input.fast_line s.2.1 line = Result.ok (none, i2) ∧ i2.clique = none ∧
        parse.Input.fast_declaration i2 line = Result.ok (some (d, value, thm, len)) ∧
        parse.Input.declaration i2 d (some value) thm = Result.ok (.Ok (), s'.2.1) ∧ s'.2.2 = s.2.2) ∨
      (n > 1#u64 ∧ ∃ (i2 : parse.Input) (line' : Slice U8),
        parse.Input.fast_line s.2.1 line = Result.ok (none, i2) ∧
        parse.Input.general_line i2 s.2.2 false line' = Result.ok (.Ok (), s'.2.1, s'.2.2)) ∨
      (¬ n > 1#u64 ∧ ∃ line' : Slice U8,
        parse.Input.general_line s.2.1 s.2.2 (decide (n = 1#u64)) line' = Result.ok (.Ok (), s'.2.1, s'.2.2)) := by
  obtain ⟨line, len, b0, b1, b2, h⟩ := h
  refine ⟨line, ?_⟩
  unfold parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
    at h
  obtain ⟨i, i1, d⟩ := s
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i hgt
    obtain ⟨⟨o, i2⟩, hfl, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases o with
    | some len' =>
      simp only at h
      obtain ⟨hl, hs'⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rfl, -⟩ := Prod.mk.inj hs'
      cases hl
      exact .inl ⟨hgt, len, hfl, rfl⟩
    | none =>
      simp only at h
      split at h
      · rename_i hcl
        obtain ⟨o1, hfd, h⟩ := bind_eq_ok h
        cases o1 with
        | none =>
          simp only at h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨line', -, h⟩ := bind_eq_ok h
          obtain ⟨⟨r, i4, d1⟩, hgl, h⟩ := bind_eq_ok h
          accepted_tail
          have hfirst : decide (n = 1#u64) = false := by
            simp only [decide_eq_false_iff_not]
            intro he
            subst he
            exact absurd hgt (by decide)
          rw [hfirst] at hgl
          exact .inr (.inr (.inl ⟨hgt, i2, line', hfl, hgl⟩))
        | some t =>
          obtain ⟨d1, value, thm, len'⟩ := t
          simp only at h
          obtain ⟨⟨r, i3⟩, hdecl, h⟩ := bind_eq_ok h
          accepted_tail
          have hcl' : i2.clique = none := by
            simpa [core.option.Option.is_none] using hcl
          exact .inr (.inl ⟨hgt, i2, d1, value, thm, len', hfl, hcl', hfd, hdecl, rfl⟩)
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨line', -, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, i4, d1⟩, hgl, h⟩ := bind_eq_ok h
        accepted_tail
        have hfirst : decide (n = 1#u64) = false := by
          simp only [decide_eq_false_iff_not]
          intro he
          subst he
          exact absurd hgt (by decide)
        rw [hfirst] at hgl
        exact .inr (.inr (.inl ⟨hgt, i2, line', hfl, hgl⟩))
  · rename_i hle
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨line', -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, i3, d1⟩, hgl, h⟩ := bind_eq_ok h
    accepted_tail
    exact .inr (.inr (.inr ⟨hle, line', hgl⟩))

#print axioms readLineStep_cases

/-- An accepted `commit` (`parse.rs:620-624`) found the transaction ready and committed the record with
`commit_inner`. -/
theorem commit_accepted {self out : parse.Input} {record : ingest.Record}
    (h : parse.Input.commit self record = Result.ok (.Ok (), out)) :
    self.transaction_failed = false ∧ parse.Input.commit_inner self record = Result.ok (.Ok (), out) := by
  unfold parse.Input.commit at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hr
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    have hf : self.transaction_failed = false := by
      cases hfl : self.transaction_failed
      · rfl
      · simp only [hfl, ↓reduceIte] at hr
        obtain ⟨_, -, hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr
    refine ⟨hf, ?_⟩
    simp only at h
    obtain ⟨⟨res, self1⟩, hci, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases res with
    | Err e =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      · simp only [↓reduceIte] at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok v =>
      cases v
      have hb' : b = false := by
        simpa [core.result.Result.is_err] using (Result.ok_injective hb).symm
      subst hb'
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hci

/-- An accepted general line (`parse.rs:662-675`): the first line is metadata, which leaves the input
alone; every later line is a record the input commits. -/
theorem general_line_accepted {inp inp' : parse.Input} {doc doc' : json.Document} {first : Bool} {line : Slice U8}
    (h : parse.Input.general_line inp doc first line = Result.ok (.Ok (), inp', doc')) :
    (first = true ∧ inp' = inp) ∨
      (first = false ∧ ∃ record, parse.Input.commit inp record = Result.ok (.Ok (), inp')) := by
  unfold parse.Input.general_line at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨r1, -, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    obtain ⟨⟨r2, doc1⟩, -, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r2 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val1 =>
      simp only at h
      cases first with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨-, hrest⟩ := Prod.mk.inj (Result.ok_injective h)
        exact .inl ⟨rfl, (Prod.mk.inj hrest).1.symm⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨r3, self1⟩, hc, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨hr3, hrest⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨rfl, -⟩ := Prod.mk.inj hrest
        subst hr3
        exact .inr ⟨rfl, val1, hc⟩

#print axioms commit_accepted
#print axioms general_line_accepted

/-- An accepted `commit_term` (`parse.rs:681-694`): a name, universe or expression record is built in place;
any other record is handed on unchanged. -/
theorem commit_term_accepted {self self1 : parse.Input} {record : ingest.Record} {o : Option json.Value}
    (h : parse.Input.commit_term self record = Result.ok (.Ok o, self1)) :
    (∃ id pre part, record = .Name id pre part ∧ o = none ∧
      parse.Input.name_record self id pre part = Result.ok (.Ok (), self1)) ∨
    (∃ id lv, record = .Level id lv ∧ o = none ∧ parse.Input.level_record self id lv = Result.ok (.Ok (), self1)) ∨
    (∃ id ex, record = .Expr id ex ∧ o = none ∧ parse.Input.expr_record self id ex = Result.ok (.Ok (), self1)) ∨
    (∃ v, record = .Other v ∧ o = some v ∧ self1 = self) := by
  unfold parse.Input.commit_term at h
  cases record with
  | Name id pre part =>
    obtain ⟨⟨r, s1⟩, h1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u =>
      obtain ⟨ho, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases ho
      exact .inl ⟨id, pre, part, rfl, rfl, h1⟩
  | Level id lv =>
    obtain ⟨⟨r, s1⟩, h1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u =>
      obtain ⟨ho, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases ho
      exact .inr (.inl ⟨id, lv, rfl, rfl, h1⟩)
  | Expr id ex =>
    obtain ⟨⟨r, s1⟩, h1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u =>
      obtain ⟨ho, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases ho
      exact .inr (.inr (.inl ⟨id, ex, rfl, rfl, h1⟩))
  | Other v =>
    obtain ⟨ho, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases ho
    exact .inr (.inr (.inr ⟨v, rfl, rfl, rfl⟩))

#print axioms commit_term_accepted

/-- The physical invariant of the input while a stream is read: the term store, the universe arena, the
name tables, the environment over the input's context with rows `rows`, and the ingest index maps. -/
def ReadPhys (inp : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  StoreOK inp.t.u.levels inp.t.scope ∧ LevelArenaWF inp.t.u.levels ∧ InstOK inp.t ∧ NameTablesOK inp.env ∧
    EnvOK inp.t inp.env inp.context rows ∧ IngestTablesOK inp

theorem ReadPhys.fast_line {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {line : Slice U8}
    {o : Option Usize} (hp : ReadPhys inp rows) (h : parse.Input.fast_line inp line = Result.ok (o, inp')) :
    ReadPhys inp' rows := by
  obtain ⟨hok, hlw, hinst, hnt, hE, hT⟩ := hp
  obtain ⟨⟨tt, ev, nm, xm, b, -, heq⟩, hok', hlw', hinst', hnt', hE', hT', -⟩ :=
    fast_line_sound hok hlw hinst hnt hE hT h
  have hctx : inp'.context = inp.context := by rw [heq]
  exact ⟨hok', hlw', hinst', hnt', by rw [hctx]; exact hE', hT'⟩

theorem ReadPhys.name_record {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {id pre : ingest.Index}
    {part : ingest.NamePart} (hp : ReadPhys inp rows)
    (h : parse.Input.name_record inp id pre part = Result.ok (.Ok (), inp')) : ReadPhys inp' rows := by
  obtain ⟨hok, hlw, hinst, hnt, hE, hT⟩ := hp
  obtain ⟨⟨b, e, nm, rfl⟩, -, -, -, -, hnt', hE', -, hnames'⟩ := name_record_sound hnt hE hT.1 h
  exact ⟨hok, hlw, hinst, hnt', hE', hnames', hT.2.1, hT.2.2⟩

theorem ReadPhys.level_record {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {id : ingest.Index}
    {lv : ingest.LevelRecord} (hp : ReadPhys inp rows)
    (h : parse.Input.level_record inp id lv = Result.ok (.Ok (), inp')) : ReadPhys inp' rows := by
  obtain ⟨hok, hlw, hinst, hnt, hE, hT⟩ := hp
  obtain ⟨⟨t', im, rfl⟩, -, hok', hlw', hinst', -, hE', hT'⟩ := level_record_sound hok hlw hinst hE hT h
  exact ⟨hok', hlw', hinst', hnt, hE', hT'⟩

theorem ReadPhys.expr_record {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {id : ingest.Index}
    {ex : ingest.ExprRecord} (hp : ReadPhys inp rows)
    (h : parse.Input.expr_record inp id ex = Result.ok (.Ok (), inp')) : ReadPhys inp' rows := by
  obtain ⟨hok, hlw, hinst, hnt, hE, hT⟩ := hp
  obtain ⟨⟨t', im, rfl⟩, ht', hok', -, -, hinst', hE', hT'⟩ := expr_record_sound hok hlw hinst hE hT h
  refine ⟨hok', ?_, hinst', hnt, hE', hT'⟩
  have hu : t'.u = inp.t.u := by
    have := congrArg term.Terms.u ht'
    simpa using this
  rw [hu]
  exact hlw

#print axioms ReadPhys.fast_line
#print axioms ReadPhys.name_record
#print axioms ReadPhys.level_record
#print axioms ReadPhys.expr_record

/-- The ingest index maps stay valid over an input with the same maps, whose name keys, nodes and levels
extend. -/
theorem IngestTablesOK.transfer {a b : parse.Input} (hT : IngestTablesOK a)
    (hm : b.names = a.names ∧ b.levels = a.levels ∧ b.exprs = a.exprs)
    (hK : ArenaExtends a.env.name_keys b.env.name_keys) (hxN : ArenaExtends a.t.scope.nodes b.t.scope.nodes)
    (hxL : ArenaExtends a.t.u.levels b.t.u.levels) : IngestTablesOK b := by
  obtain ⟨hn, hl, hx⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hn]; exact hT.1.mono fun _ h => NameOK.mono hK h
  · rw [hl]; exact hT.2.1.mono fun _ ⟨u, hc⟩ => ⟨u, hxL _ _ hc⟩
  · rw [hx]; exact hT.2.2.mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, hraw.mono hxN, h0⟩

/-- The local module views are empty. -/
def NoLocalViews (inp : parse.Input) : Prop :=
  storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    inp.views.«local» = Result.ok 0#usize

/-- What installing `d` keeps (`parse.rs:1187-1369`): the physical read invariant with the row of `d` added,
the dead context and its known constants, the empty local views, deferred submission, the dependency table in
use and its marks, the ingest index maps; the arenas and name keys extend. -/
def InstallPost (inp inp' : parse.Input) (rows : U32 → Option env.Decl) (d : env.Decl) : Prop :=
  ∃ d1 : env.Decl, d1.name = d.name ∧ d1.ty = d.ty ∧ d1.kind = d.kind ∧
    ReadPhys inp' (Function.update rows d.name (some d1)) ∧
    inp'.context.live = false ∧ KnownOK inp'.env inp'.context inp'.context.known ∧ NoLocalViews inp' ∧
    DepClosed inp' ∧ (MarksBelow inp (arenaLen inp.t.scope.nodes) → MarksBelow inp' (arenaLen inp.t.scope.nodes)) ∧
    inp'.defer_submit = true ∧ ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
    ArenaExtends inp.t.u.levels inp'.t.u.levels ∧ ArenaExtends inp.env.name_keys inp'.env.name_keys ∧
    MapsKeep inp' inp

/-- A safe declaration installed while submission is deferred (`parse.rs:1276-1369`) keeps the physical read
invariant with its row added, the dead context and its known constants, the dependency table in use and its
marks, and leaves the terms alone. -/
theorem ReadPhys.install_safe (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {d : env.Decl}
    {value : Option U32} {thm fp : Bool} {rows : U32 → Option env.Decl}
    (hp : ReadPhys inp rows) (hlive : inp.context.live = false)
    (hkn : KnownOK inp.env inp.context inp.context.known) (hloc : NoLocalViews inp)
    (hdc : DepClosed inp) (hdefer : inp.defer_submit = true) (hjobs : inp.jobs.val.length < 2 ^ 32 - 1)
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (hty : ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) d.ty raw)
    (hval : ∀ v, value = some v → ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) v raw)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    InstallPost inp inp' rows d := by
  obtain ⟨hok, hlw, hinst, hnt, hE, hT⟩ := hp
  obtain ⟨⟨hdc', hmk⟩, hmaps, -, -⟩ := install_depClosed hbv hok hlw hinst hE.table hdc (.inl hdefer) (fun _ => hjobs)
    hok.terms.nodesWF (ArenaExtends.refl _) hty hval h
  obtain ⟨_, _, _, d1, inpMid, lim, hn1, _, hty1, hk1, _, _, htM, _, _, _, _, hvwM, _, _, hdefM, _, _, hnkM, _,
    hntM, hliveM, _, hknM, _, hEM, _, hfin⟩ := input_install_safe_ok hok hnt hE hlive hkn hloc hSafe hKind hNamed h
  have heq : inp' = { inpMid with count := inp'.count } := by
    rcases hfin with heq | ⟨hdf, -⟩
    · exact heq
    · rw [hdefM, hdefer] at hdf
      cases hdf
  have ht' : inp'.t = inp.t := by rw [heq]; exact htM
  have henv' : inp'.env = inpMid.env := by rw [heq]
  have hctx' : inp'.context = inpMid.context := by rw [heq]
  have hvw' : inp'.views = inp.views := by rw [heq]; exact hvwM
  rw [htM] at hEM
  refine ⟨d1, hn1, hty1, hk1, ⟨by rw [ht']; exact hok, by rw [ht']; exact hlw, by rw [ht']; exact hinst,
    by rw [henv']; exact hntM, by rw [ht', henv', hctx']; exact hEM,
    hT.transfer ⟨hmaps.1, hmaps.2.1, hmaps.2.2.1⟩ (by rw [henv', hnkM]; exact ArenaExtends.refl _) (by rw [ht']; exact ArenaExtends.refl _)
      (by rw [ht']; exact ArenaExtends.refl _)⟩,
    by rw [hctx']; exact hliveM, by rw [henv', hctx']; exact hknM, by unfold NoLocalViews; rw [hvw']; exact hloc,
    hdc', hmk, by rw [heq, hdefM]; exact hdefer, by rw [ht']; exact ArenaExtends.refl _,
    by rw [ht']; exact ArenaExtends.refl _, by rw [henv', hnkM]; exact ArenaExtends.refl _, hmaps⟩

#print axioms ReadPhys.install_safe

/-- An unsafe or partial declaration installed (`parse.rs:1187-1250`) keeps the physical read invariant with its
row added, the dead context and its known constants, the dependency table in use and its marks; the terms
grow. -/
theorem ReadPhys.install_unsafe (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {d : env.Decl}
    {value : Option U32} {thm fp : Bool} {rows : U32 → Option env.Decl}
    (hp : ReadPhys inp rows) (hlive : inp.context.live = false)
    (hkn : KnownOK inp.env inp.context inp.context.known) (hloc : NoLocalViews inp)
    (hdc : DepClosed inp) (hdefer : inp.defer_submit = true) (hjobs : inp.jobs.val.length < 2 ^ 32 - 1)
    (hu : d.unsafe_ = true ∨ d.«partial» = true)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (hty : ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) d.ty raw)
    (hval : ∀ v, value = some v → ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) v raw)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    InstallPost inp inp' rows d := by
  obtain ⟨hok, hlw, hinst, hnt, hE, hT⟩ := hp
  obtain ⟨⟨hdc', hmk⟩, hmaps, -, -⟩ := install_depClosed hbv hok hlw hinst hE.table hdc (.inl hdefer) (fun _ => hjobs)
    hok.terms.nodesWF (ArenaExtends.refl _) hty hval h
  obtain ⟨-, inp1, d1, hcore, heq, hn1, -, hty1, hk1, -, -, hv, hE', hnm, hmap, hkeys, hint⟩ :=
    install_uninterpreted_ok hok hE hu hNamed hKind h
  obtain ⟨hok', hlw', hinst', hxN, hxL⟩ := hbv _ _ _ _ _ _ hv hok hlw hinst
  have hctx' : inp'.context = inp.context := by rw [heq]; exact hcore.2.2.2.2.2.2.2.2.2.2.2.1
  have hvw' : inp'.views = inp.views := by rw [heq]; exact hcore.2.2.2.2.2.2.2.2.1
  have hdef' : inp'.defer_submit = true := by rw [heq]; exact hcore.2.2.2.1.trans hdefer
  refine ⟨d1, hn1, hty1, hk1, ⟨hok', hlw', hinst', hnt.congr hnm hmap hkeys hint,
    by rw [hctx']; exact hE'.grow hxN hlw.mem hlw'.mem hxL,
    hT.transfer ⟨hmaps.1, hmaps.2.1, hmaps.2.2.1⟩ (by rw [hkeys]; exact ArenaExtends.refl _) hxN hxL⟩,
    by rw [hctx']; exact hlive, fun slot text hs => ?_, by unfold NoLocalViews; rw [hvw']; exact hloc,
    hdc', hmk, hdef', hxN, hxL, by rw [hkeys]; exact ArenaExtends.refl _, hmaps⟩
  rw [hctx'] at hs ⊢
  rw [resolve_dead inp.env inp'.env inp.context text hlive]
  exact hkn slot text hs

#print axioms ReadPhys.install_unsafe

/-- The handles of the rows decode in the node arena `a`: types, definition values and rule right-hand
sides. -/
def RowsIn (a : verified_arena.Arena expr_ast.Node) (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d, rows n = some d → (∃ raw, RawTermDenotes (arenaCell a) d.ty raw) ∧
    (∀ val hints, d.kind = .Definition val hints → ∃ raw, RawTermDenotes (arenaCell a) val raw) ∧
    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
      ∃ raw, RawTermDenotes (arenaCell a) r.rhs raw

theorem RowsIn.congr {a b : verified_arena.Arena expr_ast.Node} {rows : U32 → Option env.Decl}
    (h : RowsIn a rows) (hc : arenaCell b = arenaCell a) : RowsIn b rows := by
  unfold RowsIn at h ⊢
  rw [hc]
  exact h

theorem TermClosed.shrink {t t' : term.Terms} {e : U32} (hx : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hc : TermClosed t' e) (hd : ∃ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw) : TermClosed t e := by
  obtain ⟨raw, hr⟩ := hd
  obtain ⟨raw', hr', h0⟩ := hc
  obtain rfl := RawTermDenotes.functional (hr.mono hx) hr'
  exact ⟨raw, hr, h0⟩

/-- An environment admissible over a term store stays admissible over a prefix of its node arena with the
same universes, in which its rows decode. -/
theorem EnvOK.shrink {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK t' ev ctx rows) (hx : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hu : t.u = t'.u) (hR : RowsIn t.scope.nodes rows) : EnvOK t ev ctx rows where
  table := hE.table
  tyClosed n d h := (hE.tyClosed n d h).shrink hx (hR n d h).1
  valueClosed n d val hints h hk := (hE.valueClosed n d val hints h hk).shrink hx ((hR n d h).2.1 val hints hk)
  rhsClosed n d np ni nm nmin rules k ind r h hk hr :=
    (hE.rhsClosed n d np ni nm nmin rules k ind r h hk hr).shrink hx ((hR n d h).2.2 np ni nm nmin rules k ind hk r hr)
  resLevel n d np ni ctors rec refl nst all res idx h hk := by
    rw [hu]; exact hE.resLevel n d np ni ctors rec refl nst all res idx h hk
  ctorFields := hE.ctorFields
  reservedSafe := hE.reservedSafe
  reservedNamed := hE.reservedNamed
  rowsNamed := hE.rowsNamed
  namesWF := hE.namesWF
  quotKind := hE.quotKind

/-- The commit of a record (`parse.rs:681-694`): the input after the record keeps the physical invariant
with rows whose handles predate the checkpoint, so cutting the expressions back to the checkpoint keeps it,
the dependency table in use and its marks. -/
theorem ReadPhys.commit_rewind (hArc : ArcGetMutLaw) {self1 self2 : parse.Input} {nodes : Usize}
    {written : alloc.vec.Vec U32} {e1 : env.Environment} {t : term.Terms} {rows1 rows2 : U32 → Option env.Decl}
    (hp1 : ReadPhys self1 rows1) (hok2 : StoreOK self2.t.u.levels self2.t.scope)
    (hlw2 : LevelArenaWF self2.t.u.levels) (hnt2 : NameTablesOK self2.env)
    (hE2 : EnvOK self2.t self2.env self2.context rows2)
    (hm2 : self2.names = self1.names ∧ self2.levels = self1.levels ∧ self2.exprs = self1.exprs)
    (hxN : ArenaExtends self1.t.scope.nodes self2.t.scope.nodes)
    (hxL : ArenaExtends self1.t.u.levels self2.t.u.levels)
    (hxK : ArenaExtends self1.env.name_keys self2.env.name_keys)
    (hR : RowsIn self1.t.scope.nodes rows2)
    (hdc : DepClosed self2) (hmb : MarksBelow self2 (arenaLen self1.t.scope.nodes))
    (hn : nodes.val = arenaLen self1.t.scope.nodes)
    (htw : env.Environment.take_writes self2.env = Result.ok (written, e1))
    (hrw : term.Terms.rewind_nodes self2.t nodes = Result.ok t)
    (hkh : parse.Input.check_kept_handles { self2 with t := t, env := e1 } (alloc.vec.Vec.deref written) nodes =
      Result.ok ()) :
    ReadPhys { self2 with t := t, env := e1 } rows2 ∧ DepClosed { self2 with t := t, env := e1 } ∧
      MarksBelow { self2 with t := t, env := e1 } (arenaLen self1.t.scope.nodes) ∧
      (∀ k, arenaCell t.scope.nodes k = arenaCell self1.t.scope.nodes k) := by
  obtain ⟨hok1, -, -, -, -, hT1⟩ := hp1
  obtain ⟨hokT, hinstT, hu, hcells, he1, hdc', hmb', -⟩ :=
    commit_rewind_ok hArc hok1 hok2 hxN hn hdc hmb htw hrw hkh
  subst he1
  have hcellsF : arenaCell t.scope.nodes = arenaCell self1.t.scope.nodes := funext hcells
  have hxT : ArenaExtends t.scope.nodes self2.t.scope.nodes := fun i x h => hxN i x (by rw [← hcells]; exact h)
  refine ⟨⟨hokT, by rw [hu]; exact hlw2, hinstT, hnt2.congr rfl rfl rfl rfl, ?_, ?_⟩, hdc', hmb', hcells⟩
  · exact (hE2.env_congr (ev' := { self2.env with written := none }) rfl rfl rfl rfl).shrink hxT hu (hR.congr hcellsF)
  · exact hT1.transfer hm2 hxK (fun i x h => by rw [hcells]; exact h) (by rw [hu]; exact hxL)

#print axioms ReadPhys.commit_rewind

theorem EnvOK.rowsIn {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) : RowsIn t.scope.nodes rows := fun n d h =>
  ⟨let ⟨raw, hr, _⟩ := hE.tyClosed n d h; ⟨raw, hr⟩,
    fun val hints hk => let ⟨raw, hr, _⟩ := hE.valueClosed n d val hints h hk; ⟨raw, hr⟩,
    fun np ni nm nmin rules k ind hk r hr => let ⟨raw, h', _⟩ := hE.rhsClosed n d np ni nm nmin rules k ind r h hk hr
      ⟨raw, h'⟩⟩

theorem RowsIn.update {a : verified_arena.Arena expr_ast.Node} {rows : U32 → Option env.Decl} {n : U32}
    {d : env.Decl} (h : RowsIn a rows) (hty : ∃ raw, RawTermDenotes (arenaCell a) d.ty raw)
    (hval : ∀ val hints, d.kind = .Definition val hints → ∃ raw, RawTermDenotes (arenaCell a) val raw)
    (hrec : ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
      ∃ raw, RawTermDenotes (arenaCell a) r.rhs raw) :
    RowsIn a (Function.update rows n (some d)) := by
  intro m d' hm
  by_cases hmn : m = n
  · subst hmn
    simp only [Function.update_self, Option.some.injEq] at hm
    subst hm
    exact ⟨hty, hval, hrec⟩
  · rw [Function.update_of_ne hmn] at hm
    exact h m d' hm

/-- `Input::declaration` (`parse.rs:1179-1181`) installs the declaration: safe or not, it keeps what an
install keeps. -/
theorem ReadPhys.declaration (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {d : env.Decl}
    {value : Option U32} {thm : Bool} {rows : U32 → Option env.Decl}
    (hp : ReadPhys inp rows) (hlive : inp.context.live = false)
    (hkn : KnownOK inp.env inp.context inp.context.known) (hloc : NoLocalViews inp)
    (hdc : DepClosed inp) (hdefer : inp.defer_submit = true) (hjobs : inp.jobs.val.length < 2 ^ 32 - 1)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (hty : ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) d.ty raw)
    (hval : ∀ v, value = some v → ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) v raw)
    (h : parse.Input.declaration inp d value thm = Result.ok (.Ok (), inp')) :
    InstallPost inp inp' rows d := by
  unfold parse.Input.declaration at h
  by_cases hs : d.unsafe_ = false ∧ d.«partial» = false
  · exact ReadPhys.install_safe hbv hp hlive hkn hloc hdc hdefer hjobs hs hKind hNamed hty hval h
  · have hu : d.unsafe_ = true ∨ d.«partial» = true := by
      cases hu : d.unsafe_ <;> cases hpa : d.«partial» <;> simp_all
    exact ReadPhys.install_unsafe hbv hp hlive hkn hloc hdc hdefer hjobs hu hKind hNamed hty hval h

#print axioms ReadPhys.declaration

theorem NoLocalViews.visible {inp : parse.Input} (h : NoLocalViews inp) : VisibleOK inp := fun n n' hn hv => by
  unfold parse.views.Input.visible_constant at hv
  unfold NoLocalViews at h
  simp only [h, bind_ok, ↓reduceIte] at hv
  cases Result.ok_injective hv
  exact hn

/-- What a record leaves for its commit (`parse.rs:681-694`): the physical facts over rows whose handles
predate the record, the arenas and name keys grown, the ingest maps, the dependency table in use and its
marks, and what the next record reads: the dead context, its known constants, the empty local views and
deferred submission. -/
def ArmPost (inp inp' : parse.Input) : Prop :=
  ∃ rows2 : U32 → Option env.Decl,
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
    NameTablesOK inp'.env ∧ EnvOK inp'.t inp'.env inp'.context rows2 ∧
    (inp'.names = inp.names ∧ inp'.levels = inp.levels ∧ inp'.exprs = inp.exprs) ∧
    ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
    ArenaExtends inp.env.name_keys inp'.env.name_keys ∧ RowsIn inp.t.scope.nodes rows2 ∧
    DepClosed inp' ∧ (MarksBelow inp (arenaLen inp.t.scope.nodes) → MarksBelow inp' (arenaLen inp.t.scope.nodes)) ∧
    inp'.context.live = false ∧ KnownOK inp'.env inp'.context inp'.context.known ∧ NoLocalViews inp' ∧
    inp'.defer_submit = true

theorem InstallPost.armPost {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (hp : ReadPhys inp rows) (hpost : InstallPost inp inp' rows d)
    (hty : ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) d.ty raw)
    (hval : ∀ val hints, d.kind = .Definition val hints → ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) val raw)
    (hrec : ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
      ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) r.rhs raw) :
    ArmPost inp inp' := by
  obtain ⟨d1, -, hty1, hk1, ⟨hok, hlw, hinst, hnt, hE, -⟩, hlive, hkn, hloc, hdc, hmk, hdef, hxN, hxL, hxK, hmaps⟩ :=
    hpost
  refine ⟨_, hok, hlw, hinst, hnt, hE, ⟨hmaps.1, hmaps.2.1, hmaps.2.2.1⟩, hxN, hxL, hxK,
    hp.2.2.2.2.1.rowsIn.update (by rw [hty1]; exact hty) (fun val hints hk => hval val hints (hk1 ▸ hk))
      (fun np ni nm nmin rules k ind hk => hrec np ni nm nmin rules k ind (hk1 ▸ hk)),
    hdc, hmk, hlive, hkn, hloc, hdef⟩

/-- A base declaration's type is an expression of the index map and its name an interned one. -/
theorem BaseDeclOf.basics {inp : parse.Input} {d : env.Decl} (hT : IngestTablesOK inp) (hV : VisibleOK inp)
    (hnt : NameTablesOK inp.env) (h : BaseDeclOf inp d) :
    TermClosed inp.t d.ty ∧ d.name.val < arenaLen inp.env.names := by
  obtain ⟨v, kind, h⟩ := h
  obtain ⟨-, -, -, ⟨w, hw⟩, ⟨w', hw'⟩, -⟩ := base_decl_ok h
  obtain ⟨k, hk⟩ := constant_name_ok hT hV hw'
  refine ⟨expr_ok hT hw, ?_⟩
  rw [hnt.2.2.1]
  exact arenaCell_some_lt hnt.2.1 hk

/-- What a constant record installs: a declaration of an index-map type and an interned name, an axiom
without value, a definition with its value or an opaque constant with an expression value. -/
theorem ConstDecl.facts {inp : parse.Input} {v : json.Value} {d : env.Decl} {value : Option U32}
    (hT : IngestTablesOK inp) (hV : VisibleOK inp) (hnt : NameTablesOK inp.env) (h : ConstDecl inp v d value) :
    TermClosed inp.t d.ty ∧ d.name.val < arenaLen inp.env.names ∧
      (d.kind = .Axiom ∨ (∃ x hints, d.kind = .Definition x hints ∧ value = some x) ∨ d.kind = .Opaque) ∧
      (∀ x, value = some x → TermClosed inp.t x) := by
  obtain ⟨kind, d0, hb, hcases⟩ := h
  obtain ⟨hk0, -, -, -, -, -⟩ := base_decl_ok hb
  obtain ⟨hty0, hn0⟩ := BaseDeclOf.basics hT hV hnt ⟨v, kind, hb⟩
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨e, hints, x, wa, wb, rfl, rfl, hwa, hwb, hfa, hfb, u, p, rfl⟩ |
    ⟨rfl, rfl, x, w, rfl, hw⟩
  · exact ⟨hty0, hn0, .inl hk0, fun _ h => by cases h⟩
  · have hwab : wa = wb := by
      rw [hfa] at hfb
      exact core.result.Result.Ok.inj (Result.ok_injective hfb)
    subst hwab
    rw [hwa] at hwb
    have hex : e = x := core.result.Result.Ok.inj (Result.ok_injective hwb)
    subst hex
    exact ⟨hty0, hn0, .inr (.inl ⟨e, hints, hk0, rfl⟩), fun y hy => by cases hy; exact expr_ok hT hwa⟩
  · exact ⟨hty0, hn0, .inr (.inr hk0), fun y hy => by cases hy; exact expr_ok hT hw⟩

#print axioms ConstDecl.facts

/-- The members of the open mutual block have closed types and values over the input's terms. -/
def CliqueOK (inp : parse.Input) : Prop :=
  ∀ m ∈ cliqueDefs inp.clique, TermClosed inp.t m.signature.ty ∧ TermClosed inp.t m.value

theorem RowsIn.foldl {a : verified_arena.Arena expr_ast.Node} :
    ∀ (L : List (env.Decl × U32)) (rows : U32 → Option env.Decl), RowsIn a rows →
      (∀ q ∈ L, (∃ raw, RawTermDenotes (arenaCell a) q.1.ty raw) ∧
        (∀ val hints, q.1.kind = .Definition val hints → ∃ raw, RawTermDenotes (arenaCell a) val raw) ∧
        ∀ np ni nm nmin rules k ind, q.1.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          ∃ raw, RawTermDenotes (arenaCell a) r.rhs raw) →
      RowsIn a (L.foldl (fun r q => Function.update r q.1.name (some q.1)) rows)
  | [], _, h, _ => h
  | q :: L, rows, h, hL => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := hL q List.mem_cons_self
    exact RowsIn.foldl L _ (h.update h1 h2 h3) fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')

theorem TermClosed.decodes {t : term.Terms} {e : U32} (h : TermClosed t e) :
    ∃ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw :=
  let ⟨raw, hr, _⟩ := h; ⟨raw, hr⟩

/-- A constant record (`parse.rs:1141-1205`) leaves what its commit reads, and the open mutual block stays
closed over the terms: an installed declaration; a member collected into the block; or the block completed
and installed as uninterpreted rows. -/
theorem constantArm_post (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {v : json.Value}
    {rows : U32 → Option env.Decl} (hp : ReadPhys inp rows) (hlive : inp.context.live = false)
    (hkn : KnownOK inp.env inp.context inp.context.known) (hloc : NoLocalViews inp)
    (hdc : DepClosed inp) (hdefer : inp.defer_submit = true) (hjobs : inp.jobs.val.length < 2 ^ 32 - 1)
    (hcq : CliqueOK inp) (h : ConstantArm inp inp' v) : ArmPost inp inp' ∧ CliqueOK inp' := by
  have hp0 := hp
  obtain ⟨hok, hlw, hinst, hnt, hE, hT⟩ := hp0
  have hV := hloc.visible
  rcases h with ⟨d, value, thm, hcd, hdecl⟩ | ⟨d, all, safety, hb, ⟨wa, x, hints, hk, hx⟩, hcm⟩
  · obtain ⟨hty, hnamed, hKind, hval⟩ := ConstDecl.facts hT hV hnt hcd
    have hpost := ReadPhys.declaration hbv hp hlive hkn hloc hdc hdefer hjobs hKind hnamed hty.decodes
      (fun x hx => (hval x hx).decodes) hdecl
    refine ⟨hpost.armPost hp hty.decodes (fun val hints hk => ?_) (fun np ni nm nmin rules k ind hk => ?_), ?_⟩
    · rcases hKind with hA | ⟨x, hints', hD, hvx⟩ | hO
      · rw [hA] at hk; cases hk
      · rw [hD] at hk; cases hk; exact (hval _ hvx).decodes
      · rw [hO] at hk; cases hk
    · rcases hKind with hA | ⟨x, hints', hD, hvx⟩ | hO <;> rw [‹d.kind = _›] at hk <;> cases hk
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hxN, -, -, hmaps⟩ := hpost
      intro m hm
      rw [hmaps.2.2.2.1] at hm
      exact ⟨termClosed_mono (hcq m hm).1 hxN, termClosed_mono (hcq m hm).2 hxN⟩
  · obtain ⟨hty, -⟩ := BaseDeclOf.basics hT hV hnt hb
    have hxc := expr_ok hT hx
    obtain ⟨defs, value, hints', hk', hdefs, hcases⟩ := clique_member_ok hcm
    rw [hk] at hk'
    obtain ⟨rfl, rfl⟩ := env.Kind.Definition.inj hk'
    have hdefsOK : ∀ m ∈ defs.val, TermClosed inp.t m.signature.ty ∧ TermClosed inp.t m.value := by
      intro m hm
      rw [hdefs, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hcq m hm
      · exact ⟨hty, hxc⟩
    rcases hcases with ⟨cl, hcl, rfl⟩ | ⟨sf, -, hmb⟩
    · refine ⟨⟨rows, hok, hlw, hinst, hnt, hE, ⟨rfl, rfl, rfl⟩, ArenaExtends.refl _, ArenaExtends.refl _,
        ArenaExtends.refl _, hE.rowsIn, hdc, id, hlive, hkn, hloc, hdefer⟩, ?_⟩
      intro m hm
      simp only [cliqueDefs, hcl] at hm
      exact hdefsOK m hm
    · have hfr := mutual_definition_block_frame (inp := { inp with clique := none }) (ctx := inp.context) hok hE hmb
      obtain ⟨u, p, decls, -, -, hF, -, -, -, hE2, hnm, hmap, hkeys, hint, -⟩ :=
        mutual_definition_block_ok (inp := { inp with clique := none }) (ctx := inp.context) hok hE hmb
      have hdc2 := mutual_definition_block_depClosed (inp := { inp with clique := none }) (ctx := inp.context) hok hE hdc hmb
      have ht : inp'.t = inp.t := by rw [hfr]
      have hctx : inp'.context = inp.context := by rw [hfr]
      refine ⟨⟨_, by rw [ht]; exact hok, by rw [ht]; exact hlw, by rw [ht]; exact hinst,
        hnt.congr hnm hmap hkeys hint, by rw [hctx]; exact hE2, by rw [hfr]; exact ⟨rfl, rfl, rfl⟩,
        by rw [ht]; exact ArenaExtends.refl _, by rw [ht]; exact ArenaExtends.refl _,
        by rw [hkeys]; exact ArenaExtends.refl _,
        RowsIn.foldl _ _ hE.rowsIn (fun q hq => ?_), hdc2,
        fun hm u hu => hm u (by rw [hfr] at hu; exact hu),
        by rw [hctx]; exact hlive, fun slot text hs => ?_, by unfold NoLocalViews; rw [hfr]; exact hloc,
        by rw [hfr]; exact hdefer⟩, fun m hm => ?_⟩
      · obtain ⟨m, hm, hn, -, hqty, hqk, -⟩ := forall₂_left_exists hF.flip q hq
        obtain ⟨hmty, hmv⟩ := hdefsOK m hm
        refine ⟨by rw [hqty]; exact hmty.decodes, fun val hints hk => ?_, fun np ni nm nmin rules k ind hk => ?_⟩
        · rw [hqk] at hk
          cases hk
          exact hmv.decodes
        · rw [hqk] at hk
          cases hk
      · rw [hctx] at hs ⊢
        rw [resolve_dead inp.env inp'.env inp.context text hlive]
        exact hkn slot text hs
      · rw [hfr] at hm
        simp [cliqueDefs] at hm

#print axioms constantArm_post

end Layered.Check
