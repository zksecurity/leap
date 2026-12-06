import Layered.Check.NdjsonRecords
import Layered.Check.AddTyped
import Layered.Check.CheckBlock
import Layered.Check.Unwind

/-!
# NDJSON Inductive Records (`inductive.rs:474-482`, `639-720`, `837-880`)

`inductive::add` reads a block's types, constructors and recursors with `base_decl`, computes the block
header, orders the constructors and checks the block with the supplied recursors. The reading keeps the
input, and every declaration it builds names a constant and has a closed type when the index maps hold
live handles (`IngestTablesOK`) and the views map name handles to name handles (`VisibleOK`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- The views map name handles to name handles. -/
def VisibleOK (inp : parse.Input) : Prop :=
  ∀ n n', NameOK inp.env n → parse.views.Input.visible_constant inp n = ok n' → NameOK inp.env n'

/-- A declaration `base_decl` builds from some record of the input. -/
def BaseDeclOf (inp : parse.Input) (d : env.Decl) : Prop :=
  ∃ v kind, parse.Input.base_decl inp v kind = ok (.Ok d)

theorem name_ok {inp : parse.Input} {w : json.Value} {n : U32} (hT : IngestTablesOK inp)
    (h : parse.Input.name inp w = ok (.Ok n)) : NameOK inp.env n := by
  unfold parse.Input.name at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok _ => exact lookup_ok hT.1 h

/-- `Input::constant_name` (`parse.rs:439-441`) gives a name handle. -/
theorem constant_name_ok {inp : parse.Input} {w : json.Value} {n : U32} (hT : IngestTablesOK inp)
    (hV : VisibleOK inp) (h : parse.Input.constant_name inp w = ok (.Ok n)) : NameOK inp.env n := by
  unfold parse.Input.constant_name at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok m =>
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact hV _ _ (name_ok hT hr) hi

/-- `Input::expr` (`parse.rs:451-456`) gives a closed term. -/
theorem expr_ok {inp : parse.Input} {w : json.Value} {e : U32} (hT : IngestTablesOK inp)
    (h : parse.Input.expr inp w = ok (.Ok e)) : TermClosed inp.t e := by
  unfold parse.Input.expr at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok _ => exact lookup_ok hT.2.2 h

/-- A declaration `base_decl` builds has a closed type, names a constant and is total; a safe one has
the facts that make it admissible. -/
theorem BaseDeclOf.declFacts {inp : parse.Input} {d : env.Decl} (hT : IngestTablesOK inp) (hV : VisibleOK inp)
    (hnt : NameTablesOK inp.env) (h : BaseDeclOf inp d) (hu : d.unsafe_ = false) :
    DeclFacts inp.t inp.env d := by
  obtain ⟨v, kind, h⟩ := h
  obtain ⟨-, hp, -, ⟨w, hw⟩, ⟨w', hw'⟩, -⟩ := base_decl_ok h
  obtain ⟨k, hk⟩ := constant_name_ok hT hV hw'
  refine ⟨expr_ok hT hw, fun _ _ _ => ⟨hu, hp⟩, ?_⟩
  rw [hnt.2.2.1]
  exact arenaCell_some_lt hnt.2.1 hk

private theorem uint_tail {E F : Type} {inst : core.ops.function.FnOnce parse.uint.closure_2 E F}
    {r3 : core.result.Result U32 E} {r4 : core.result.Result Usize E} {n : Usize}
    (hm : core.result.Result.map parse.uint.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Usize r3 () = ok r4)
    (h : core.result.Result.map_err inst r4 () = ok (.Ok n)) : n.val < 2 ^ 32 := by
  unfold core.result.Result.map_err at h
  cases r4 with
  | Err _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | Ok m =>
    cases Result.ok_injective h
    unfold core.result.Result.map at hm
    cases r3 with
    | Err _ => cases Result.ok_injective hm
    | Ok u =>
      obtain ⟨y, hy, hm⟩ := bind_eq_ok hm
      cases Result.ok_injective hm
      cases Result.ok_injective hy
      rw [cast_usize_val]
      exact u.hBounds


/-- A declaration `base_decl` builds has distinct universe parameters (`parse.rs:465-468`). -/
theorem BaseDeclOf.params_nodup {inp : parse.Input} {d : env.Decl} (h : BaseDeclOf inp d) : d.params.val.Nodup := by
  obtain ⟨v, kind, h⟩ := h
  simpa [vec_deref_val] using has_duplicates_false (base_decl_ok h).2.2.2.2.2

/-- `parse::uint` (`parse.rs:303-311`) reads a `u32`. -/
theorem uint_lt {v : json.Value} {k : Str} {n : Usize} (h : parse.uint v k = ok (.Ok n)) : n.val < 2 ^ 32 := by
  unfold parse.uint at h
  unwind h
  all_goals first
    | cases Result.ok_injective h
    | exact uint_tail (by assumption) h

theorem vec_push_all {α : Type} {v v' : alloc.vec.Vec α} {a : α} (h : alloc.vec.Vec.push v a = ok v') :
    ∀ P : α → Prop, (∀ x ∈ v.val, P x) → P a → ∀ x ∈ v'.val, P x := by
  intro P hv ha x hx
  rw [Layered.Nbe.vec_push h] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hv x hx
  · rw [List.mem_singleton] at hx
    subst hx
    exact ha

/-! ### Reading the records -/

theorem err_ne_ok {α β : Type} {e : β} {x : α} : (core.result.Result.Err e : core.result.Result α β) ≠ .Ok x :=
  fun h => by cases h

/-- A type record `read_inds` reads (`inductive.rs:641-671`). -/
def IndRead (inp : parse.Input) (x : inductive.Ind) : Prop := BaseDeclOf inp x.d ∧ x.params.val < 2 ^ 32

/-- A constructor record `read_ctors` reads (`inductive.rs:674-697`). -/
def CtorRead (inp : parse.Input) (c : inductive.Ctor) : Prop := BaseDeclOf inp c.d ∧ c.fields.val < 2 ^ 32

theorem read_inds_loop_ok :
    ∀ (iter : json.Elements) (input : parse.Input) (d : json.Document) (i : U32)
      (inds : alloc.vec.Vec inductive.Ind) (s : Str) (d1 : json.Document) out,
      inductive.read_inds_loop iter input d i inds s d1 = ok out → (∀ x ∈ inds.val, IndRead input x) →
      (∀ inds', out = .inl inds' → ∀ x ∈ inds'.val, IndRead input x) ∧ ∀ inds', out ≠ .inr (.Ok inds') := by
  partial_induct inductive.read_inds_loop
  intro loop ih iter input d i inds s d1 out h hinds
  unwind h
  all_goals first
    | (cases Result.ok_injective h
       refine ⟨fun inds' he x hx => ?_, fun inds' => by simp⟩
       cases he
       exact hinds x hx)
    | (cases Result.ok_injective h
       exact ⟨fun inds' he => (by cases he), fun inds' => by simp⟩)
    | exact ih _ _ _ _ _ _ _ _ h
        (vec_push_all (by assumption) _ hinds ⟨⟨_, _, (by assumption)⟩, uint_lt (by assumption)⟩)

theorem read_inds_ok {input input' : parse.Input} {v : json.Value} {inds : alloc.vec.Vec inductive.Ind}
    (h : inductive.read_inds input v = ok (.Ok inds, input')) : input' = input ∧ ∀ x ∈ inds.val, IndRead input x := by
  unfold inductive.read_inds at h
  unwind h
  all_goals first
    | (obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       cases h1
       exact ⟨rfl, (read_inds_loop_ok _ _ _ _ _ _ _ _ (by assumption) (by simp [alloc.vec.Vec.new])).1 _ rfl⟩)
    | (obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       subst h1
       exact ((read_inds_loop_ok _ _ _ _ _ _ _ _ (by assumption) (by simp [alloc.vec.Vec.new])).2 _ rfl).elim)
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok

theorem read_ctors_loop_ok :
    ∀ (iter : json.Elements) (input : parse.Input) (d : json.Document) (i : U32)
      (ctors : alloc.vec.Vec inductive.Ctor) (s : Str) (d1 : json.Document) out,
      inductive.read_ctors_loop iter input d i ctors s d1 = ok out → (∀ x ∈ ctors.val, CtorRead input x) →
      (∀ ctors', out = .inl ctors' → ∀ x ∈ ctors'.val, CtorRead input x) ∧ ∀ ctors', out ≠ .inr (.Ok ctors') := by
  partial_induct inductive.read_ctors_loop
  intro loop ih iter input d i ctors s d1 out h hctors
  unwind h
  all_goals first
    | (cases Result.ok_injective h
       refine ⟨fun ctors' he x hx => ?_, fun ctors' => by simp⟩
       cases he
       exact hctors x hx)
    | (cases Result.ok_injective h
       exact ⟨fun ctors' he => (by cases he), fun ctors' => by simp⟩)
    | exact ih _ _ _ _ _ _ _ _ h
        (vec_push_all (by assumption) _ hctors ⟨⟨_, _, (by assumption)⟩, uint_lt (by assumption)⟩)

theorem read_ctors_ok {input input' : parse.Input} {v : json.Value} {ctors : alloc.vec.Vec inductive.Ctor}
    (h : inductive.read_ctors input v = ok (.Ok ctors, input')) :
    input' = input ∧ ∀ x ∈ ctors.val, CtorRead input x := by
  unfold inductive.read_ctors at h
  unwind h
  all_goals first
    | (obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       cases h1
       exact ⟨rfl, (read_ctors_loop_ok _ _ _ _ _ _ _ _ (by assumption) (by simp [alloc.vec.Vec.new])).1 _ rfl⟩)
    | (obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       subst h1
       exact ((read_ctors_loop_ok _ _ _ _ _ _ _ _ (by assumption) (by simp [alloc.vec.Vec.new])).2 _ rfl).elim)
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok

theorem read_rec_loop_ok (r : json.Value) :
    ∀ (iter : json.Elements) (input : parse.Input) (d : json.Document) (i : U32) (rules : alloc.vec.Vec env.Rule)
      (v : json.Value) (s : Str) (a : Array Str 11#usize) (s1 : Str) (d1 : json.Document) out,
      inductive.read_rec_loop r iter input d i rules v s a s1 d1 = ok out →
      ∀ rc, (out = .inr (.inl rc) → BaseDeclOf input rc.d) ∧ out ≠ .inl (.Ok rc) ∧ out ≠ .inr (.inr (.Ok rc)) := by
  partial_induct inductive.read_rec_loop
  intro loop ih iter input d i rules v s a s1 d1 out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h
       intro rc
       refine ⟨fun he => ?_, (by simp), by simp⟩
       first
         | (cases he; exact ⟨_, _, (by assumption)⟩)
         | cases he)
    | exact ih _ _ _ _ _ _ _ _ _ _ _ h

/-- `inductive::read_rec` (`inductive.rs:837-876`) keeps the input and reads the recursor's declaration with
`base_decl`. -/
theorem read_rec_ok {input input' : parse.Input} {v : json.Value}
    {r : core.result.Result inductive.Rec (error_ast.Error error.Diagnostic)}
    (h : inductive.read_rec input v = ok (r, input')) : input' = input ∧ ∀ rc, r = .Ok rc → BaseDeclOf input rc.d := by
  unfold inductive.read_rec at h
  unwind h
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨rfl, fun rc hrc => ?_⟩
  all_goals cases hrc
  all_goals first
    | exact (read_rec_loop_ok _ _ _ _ _ _ _ _ _ _ _ _ (by assumption) _).1 rfl
    | exact ((read_rec_loop_ok _ _ _ _ _ _ _ _ _ _ _ _ (by assumption) _).2.1 rfl).elim
    | exact ((read_rec_loop_ok _ _ _ _ _ _ _ _ _ _ _ _ (by assumption) _).2.2 rfl).elim

theorem read_recs_loop_ok :
    ∀ (iter : json.Elements) (input : parse.Input) (recs : alloc.vec.Vec inductive.Rec) out,
      inductive.read_recs_loop iter input recs = ok out → (∀ x ∈ recs.val, BaseDeclOf input x.d) →
      (∀ input' recs' iter', out = .inl (input', recs', iter') →
        input' = input ∧ ∀ x ∈ recs'.val, BaseDeclOf input x.d) ∧
      ∀ recs' input', out ≠ .inr (.Ok recs', input') := by
  partial_induct inductive.read_recs_loop
  intro loop ih iter input recs out h hrecs
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    refine ⟨fun input' recs' iter' he => ?_, fun recs' input' => by simp⟩
    cases he
    exact ⟨rfl, hrecs⟩
  | some v =>
    obtain ⟨⟨r, input1⟩, hrr, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨rfl, hrc⟩ := read_rec_ok hrr
    cases r with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨fun input' recs' iter' he => (by cases he), fun recs' input' => by simp⟩
    | Ok val =>
      obtain ⟨recs1, hpush, h⟩ := bind_eq_ok h
      exact ih _ _ _ _ h (vec_push_all hpush _ hrecs (hrc _ rfl))

theorem read_recs_ok {input input' : parse.Input} {v : json.Value} {recs : alloc.vec.Vec inductive.Rec}
    (h : inductive.read_recs input v = ok (.Ok recs, input')) :
    input' = input ∧ ∀ x ∈ recs.val, BaseDeclOf input x.d := by
  unfold inductive.read_recs at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h
       exact ((read_recs_loop_ok _ _ _ _ (by assumption) (by simp [alloc.vec.Vec.new])).2 _ _ rfl).elim)
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | (obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       cases h1
       subst_vars
       exact (read_recs_loop_ok _ _ _ _ (by assumption) (by simp [alloc.vec.Vec.new])).1 _ _ _ rfl)

/-! ### `inductive::add` -/

/-- `inductive::add` (`inductive.rs:474-482`): the block is `check_block` with the supplied recursors, on
the input with the header's universe levels interned; the types are read from the input, the constructors
and recursors from the input with the header's levels. -/
theorem add_export_ok {input out : parse.Input} {v : json.Value}
    (h : inductive.add input v = ok (.Ok (), out)) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors0 ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (recs : alloc.vec.Vec inductive.Rec) (input1 : parse.Input),
      (∀ x ∈ inds.val, IndRead input x) ∧ (∀ c ∈ ctors.val, CtorRead input1 c) ∧
      (∀ x ∈ recs.val, BaseDeclOf input1 x.d) ∧
      inductive.block_header input (alloc.vec.Vec.deref inds) = ok (.Ok header, input1) ∧
      inductive.ordered_ctors (alloc.vec.Vec.deref inds) ctors0 = ok (.Ok ctors) ∧
      inductive.check_block input1 inds ctors header (.Export recs) = ok (.Ok (), out) := by
  unfold inductive.add at h
  unwind h
  all_goals first
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | (have hcb := h
       obtain ⟨rfl, hI⟩ := read_inds_ok (by assumption)
       obtain ⟨rfl, hC⟩ := read_ctors_ok (by assumption)
       obtain ⟨rfl, hR⟩ := read_recs_ok (by assumption)
       exact ⟨_, _, _, _, _, _, hI, fun c hc => hC c (ordered_ctors_mem (by assumption) c hc), hR,
         (by assumption), (by assumption), hcb⟩)

#print axioms add_export_ok

theorem IngestTablesOK.with_t {inp : parse.Input} {t' : term.Terms} (hT : IngestTablesOK inp)
    (hxN : ArenaExtends inp.t.scope.nodes t'.scope.nodes) (hxL : ArenaExtends inp.t.u.levels t'.u.levels) :
    IngestTablesOK { inp with t := t' } :=
  ⟨hT.1, hT.2.1.mono fun _ ⟨u, hc⟩ => ⟨u, hxL _ _ hc⟩, hT.2.2.mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, hraw.mono hxN, h0⟩⟩

theorem VisibleOK.with_t {inp : parse.Input} {t' : term.Terms} (hV : VisibleOK inp) :
    VisibleOK { inp with t := t' } :=
  fun n n' hn h => hV n n' hn h

/-- `inductive::add` (`inductive.rs:474-482`) on an input satisfying the invariants: the block is
`check_block`'s run with the supplied recursors on the input with the header's universe levels interned,
which satisfies every invariant `check_block_front` reads; the safe records it reads have the facts that
make them admissible, and every supplied recursor is total with distinct universe parameters. -/
theorem add_export_block_ok (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl}
    {input out : parse.Input} {v : json.Value} {kn : nbe.Known}
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels)
    (hinstI : InstOK input.t) (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = ok kn)
    (hstI : StoreInvAt input.t input.env kn input.checks) (hntI : NameTablesOK input.env)
    (hT : IngestTablesOK input) (hV : VisibleOK input)
    (h : inductive.add input v = ok (.Ok (), out)) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (recs : alloc.vec.Vec inductive.Rec) (input1 : parse.Input),
      inductive.check_block input1 inds ctors header (.Export recs) = ok (.Ok (), out) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = false → DeclFacts input1.t input1.env i.d) ∧
      (∀ c ∈ ctors.val, (c.d.unsafe_ = false → DeclFacts input1.t input1.env c.d) ∧ c.fields.val ≤ 2 ^ 32) ∧
      (∀ r ∈ recs.val, r.d.unsafe_ = false → DeclFacts input1.t input1.env r.d) ∧
      (∀ r ∈ recs.val, r.d.«partial» = false ∧ r.d.params.val.Nodup) ∧
      header.names.val = inds.val.map (·.d.name) ∧ header.np.val < 2 ^ 32 ∧
      input1 = { input with t := input1.t } ∧ input1.t.scope = input.t.scope ∧
      ArenaExtends input.t.scope.nodes input1.t.scope.nodes ∧ ArenaExtends input.t.u.levels input1.t.u.levels ∧
      StoreOK input1.t.u.levels input1.t.scope ∧ LevelArenaWF input1.t.u.levels ∧ InstOK input1.t ∧
      EnvOK input1.t input1.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input1.env synthetic.Context.LIVE = ok kn ∧
      StoreInvAt input1.t input1.env kn input1.checks ∧ NameTablesOK input1.env ∧
      IngestTablesOK input1 ∧ VisibleOK input1 := by
  obtain ⟨inds, -, ctors, header, recs, input1, hI, hC, hR, hbh, -, hcb⟩ := add_export_ok h
  obtain ⟨hnames, i0, hi0, hnp, -, hpl, hinp1⟩ := block_header_ok hbh
  obtain ⟨hsc, hok1, hlw1, hinst1, hxL⟩ := (terms_param_levels_steps hpl).ok hokI hlwI hinstI
  have hxN : ArenaExtends input.t.scope.nodes input1.t.scope.nodes := by rw [hsc]; exact ArenaExtends.refl _
  have hev : input1.env = input.env := by rw [hinp1]
  have hck : input1.checks = input.checks := by rw [hinp1]
  have hE1 : EnvOK input1.t input.env synthetic.Context.LIVE rows := hEI.grow hxN hlwI.mem hlw1.mem hxL
  have hT1 : IngestTablesOK input1 := by rw [hinp1]; exact hT.with_t hxN hxL
  have hV1 : VisibleOK input1 := by rw [hinp1]; exact hV.with_t
  have hnt1 : NameTablesOK input1.env := by rw [hev]; exact hntI
  refine ⟨inds, ctors, header, recs, input1, hcb, fun i hi hu => ?_,
    fun c hc => ⟨fun hu => (hC c hc).1.declFacts hT1 hV1 hnt1 hu, Nat.le_of_lt (hC c hc).2⟩,
    fun r hr hu => (hR r hr).declFacts hT1 hV1 hnt1 hu,
    fun r hr => ⟨by obtain ⟨_, _, hb⟩ := hR r hr; exact (base_decl_ok hb).2.1, (hR r hr).params_nodup⟩,
    by simpa [vec_deref_val] using hnames, ?_, hinp1, hsc, hxN, hxL, hok1, hlw1, hinst1, by rw [hev]; exact hE1,
    by rw [hev]; exact hKI, by rw [hev, hck]; exact hstI.terms_grow hF hokI hlwI hEI hE1 hxN hxL, hnt1,
    hT1, hV1⟩
  · rw [hev]
    exact ((hI i hi).1.declFacts hT hV hntI hu).grow hxN hntI.1 hntI.1 (ArenaExtends.refl _)
  · rw [hnp]
    exact (hI i0 (List.mem_of_getElem? (by simpa [vec_deref_val] using hi0))).2

#print axioms add_export_block_ok

/-! ### Constant records -/

/-- The declaration a constant record `v` installs (`parse.rs:1141-1205`): what `base_decl` builds with the
record's kind, a definition's flags replaced by its safety. An axiom has no value; a definition's value is
the expression of the record's value field, read once for the kind and once for the value; an opaque
constant or theorem has an expression of the record as its value. -/
def ConstDecl (inp : parse.Input) (v : json.Value) (d : env.Decl) (value : Option U32) : Prop :=
  ∃ kind d0, parse.Input.base_decl inp v kind = ok (.Ok d0) ∧
    ((kind = .Axiom ∧ value = none ∧ d = d0) ∨
      (∃ e hints x wa wb, kind = .Definition e hints ∧ value = some x ∧
        parse.Input.expr inp wa = ok (.Ok e) ∧ parse.Input.expr inp wb = ok (.Ok x) ∧
        json.Value.field v (toStr "value") = ok (.Ok wa) ∧ json.Value.field v (toStr "value") = ok (.Ok wb) ∧
        ∃ u p, d = { d0 with unsafe_ := u, «partial» := p }) ∨
      (kind = .Opaque ∧ d = d0 ∧ ∃ x w, value = some x ∧ parse.Input.expr inp w = ok (.Ok x)))

/-- What `constant` does with a record: install a declaration, or add it to its mutual block. -/
def ConstantArm (inp inp' : parse.Input) (v : json.Value) : Prop :=
  (∃ d value thm, ConstDecl inp v d value ∧ parse.Input.declaration inp d value thm = ok (.Ok (), inp')) ∨
  ∃ d all safety, BaseDeclOf inp d ∧
    (∃ wa x hints, d.kind = .Definition x hints ∧ parse.Input.expr inp wa = ok (.Ok x)) ∧
    parse.Input.clique_member inp d all safety = ok (.Ok (), inp')

deriving instance DecidableEq for parse.Constant

theorem constant_eq_eval (a b : parse.Constant) :
    parse.Constant.Insts.CoreCmpPartialEqConstant.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [parse.Constant.Insts.CoreCmpPartialEqConstant.eq, parse.Constant.read_discriminant]

private theorem constant_axiom_ok {inp inp' : parse.Input} {v : json.Value}
    (h : parse.Input.constant inp v .Axiom = ok (.Ok (), inp')) : ConstantArm inp inp' v := by
  unfold parse.Input.constant at h
  simp only [constant_eq_eval, bind_ok, decide_eq_true_eq] at h
  unwind h
  all_goals first
    | contradiction
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | exact .inl ⟨_, _, _, ⟨_, _, (by assumption), .inl ⟨rfl, rfl, rfl⟩⟩, h⟩

private theorem constant_opaque_ok {inp inp' : parse.Input} {v : json.Value} {c : parse.Constant}
    (hc : c = .Opaque ∨ c = .Theorem) (h : parse.Input.constant inp v c = ok (.Ok (), inp')) :
    ConstantArm inp inp' v := by
  rcases hc with rfl | rfl
  all_goals
    unfold parse.Input.constant at h
    simp only [constant_eq_eval, bind_ok, decide_eq_true_eq] at h
    unwind h
  all_goals first
    | contradiction
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | exact .inl ⟨_, _, _, ⟨_, _, (by assumption), .inr (.inr ⟨rfl, rfl, _, _, rfl, (by assumption)⟩)⟩, h⟩

private theorem constant_definition_ok {inp inp' : parse.Input} {v : json.Value}
    (h : parse.Input.constant inp v .Definition = ok (.Ok (), inp')) : ConstantArm inp inp' v := by
  unfold parse.Input.constant at h
  simp only [constant_eq_eval, bind_ok] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    have hp : p.1 ≠ .Ok () := by
      unwind hs
      all_goals first
        | (cases Result.ok_injective hs; exact err_ne_ok)
        | cases Result.ok_injective hs
    cases Result.ok_injective h
    exact absurd rfl hp
  | inl c1 =>
  have hc1 : c1 = .Definition := by
    unwind hs
    all_goals first
      | (cases Result.ok_injective hs; rfl)
      | cases Result.ok_injective hs
  subst hc1
  simp only at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inr p =>
    have hp : p.1 ≠ .Ok () := by
      unwind hs1
      all_goals first
        | (cases Result.ok_injective hs1; exact err_ne_ok)
        | cases Result.ok_injective hs1
    cases Result.ok_injective h
    exact absurd rfl hp
  | inl p =>
  obtain ⟨c2, kind⟩ := p
  have hk : c2 = .Definition ∧ ∃ e hints wa, kind = .Definition e hints ∧
      json.Value.field v (toStr "value") = ok (.Ok wa) ∧ parse.Input.expr inp wa = ok (.Ok e) := by
    unwind hs1
    all_goals first
      | (cases Result.ok_injective hs1; exact ⟨rfl, _, _, _, rfl, (by assumption), (by assumption)⟩)
      | cases Result.ok_injective hs1
  obtain ⟨rfl, e, hints, wa, rfl, hfw, hew⟩ := hk
  unwind h
  all_goals first
    | contradiction
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | exact .inl ⟨_, _, _, ⟨_, _, (by assumption), .inr (.inl ⟨_, _, _, _, _, rfl, rfl, hew,
        (by assumption), hfw, (by assumption), _, _, rfl⟩)⟩, h⟩
    | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       exact .inr ⟨_, _, _, ⟨_, _, (by assumption)⟩, ⟨wa, e, hints, (base_decl_ok (by assumption)).1, hew⟩,
         (by assumption)⟩)

/-- `Input::constant` (`parse.rs:1141-1205`). -/
theorem constant_ok {inp inp' : parse.Input} {v : json.Value} {c : parse.Constant}
    (h : parse.Input.constant inp v c = ok (.Ok (), inp')) : ConstantArm inp inp' v := by
  cases c with
  | Axiom => exact constant_axiom_ok h
  | Definition => exact constant_definition_ok h
  | Opaque => exact constant_opaque_ok (.inl rfl) h
  | Theorem => exact constant_opaque_ok (.inr rfl) h

theorem with_clique_self {inp : parse.Input} {o : Option parse.Clique} (h : inp.clique = o) :
    { inp with clique := o } = inp := by
  subst h; rfl

theorem record_loop_ok (v : json.Value) (i : parse.Input) (d : json.Document) (i1 : U32) :
    ∀ (iter : core.array.iter.IntoIter (Str × parse.Constant) 4#usize) out,
      parse.Input.record_loop v iter i d i1 = ok out →
      ∀ inp', out = .inr (.Ok (), inp') → ∃ w, ConstantArm i inp' w := by
  partial_induct parse.Input.record_loop
  intro loop ih iter out h inp' hout
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact absurd hout Sum.inl_ne_inr)
    | exact ih _ _ h _ hout
    | (subst_vars
       cases Result.ok_injective h
       exact ⟨_, constant_ok (by assumption)⟩)

/-- `Input::record` (`parse.rs:1021-1053`): an inductive or quotient record is added and its package
finished; any other record is a constant. -/
theorem record_ok {inp inp' : parse.Input} {v : json.Value}
    (h : parse.Input.record inp v = ok (.Ok (), inp')) :
    (∃ w r inp1, inductive.add inp w = ok (r, inp1) ∧ parse.Input.finish_package inp1 r = ok (.Ok (), inp')) ∨
    (∃ w r inp1, quotient.add inp w = ok (r, inp1) ∧ parse.Input.finish_package inp1 r = ok (.Ok (), inp')) ∨
    ∃ w, ConstantArm inp inp' w := by
  unfold parse.Input.record at h
  unwind h
  all_goals try rw [with_clique_self ‹inp.clique = none›] at *
  all_goals first
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | (subst_vars
       exact .inl ⟨_, _, _, (by assumption), h⟩)
    | (subst_vars
       exact .inr (.inl ⟨_, _, _, (by assumption), h⟩))
    | (subst_vars
       cases Result.ok_injective h
       exact .inr (.inr (record_loop_ok _ _ _ _ _ _ (by assumption) _ rfl)))

#print axioms constant_ok
#print axioms record_ok

/-! ### Mutual definition records -/

/-- The members collected in an open mutual block. -/
def cliqueDefs : Option parse.Clique → List declaration.MutualDefinition
  | some c => c.defs.val
  | none => []

theorem unwrap_clique_ok {o : Option parse.Clique} {c : parse.Input.clique_member.closure} {cl : parse.Clique}
    (h : core.option.Option.unwrap_or_else parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique
      o c = ok cl) : cl.defs.val = cliqueDefs o := by
  cases o with
  | some c0 => cases Result.ok_injective h; rfl
  | none =>
    unfold core.option.Option.unwrap_or_else at h
    simp only [parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique.call_once] at h
    obtain ⟨v2, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simp [cliqueDefs, alloc.vec.Vec.with_capacity]

/-- `Input::clique_member` (`parse.rs:1212-1251`): the definition joins the open mutual block, which is
kept open until its last member arrives and then declared, unsafe or partial, with
`mutual_definition_block` on the input with the block closed. -/
theorem clique_member_ok {inp inp' : parse.Input} {d : env.Decl} {all : alloc.vec.Vec U32}
    {safety : declaration.Safety}
    (h : parse.Input.clique_member inp d all safety = ok (.Ok (), inp')) :
    ∃ (defs : alloc.vec.Vec declaration.MutualDefinition) (value : U32) (hints : env.Hints), d.kind = .Definition value hints ∧
      defs.val = cliqueDefs inp.clique ++
        [{ signature := { «name» := d.name, params := d.params, ty := d.ty }, value, hints }] ∧
      ((∃ cl : parse.Clique, cl.defs = defs ∧ inp' = { inp with clique := some cl }) ∨
        ∃ sf, (sf = .Unsafe ∨ sf = .Partial) ∧
          declaration.Input.mutual_definition_block { inp with clique := none } defs sf = ok (.Ok (), inp')) := by
  unfold parse.Input.clique_member at h
  simp only [core.option.Option.take] at h
  unwind h
  all_goals first
    | contradiction
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       exact ⟨_, _, _, (by assumption), (by rw [Layered.Nbe.vec_push (by assumption), unwrap_clique_ok (by assumption)]),
         .inl ⟨_, rfl, rfl⟩⟩)
    | exact ⟨_, _, _, (by assumption), (by rw [Layered.Nbe.vec_push (by assumption), unwrap_clique_ok (by assumption)]),
        .inr ⟨_, (by first | exact .inl ‹_› | exact .inr ‹_›), h⟩⟩
    | exact absurd h (by simp)

#print axioms clique_member_ok

/-! ### Fast declarations -/

theorem nodup_of_dup {s : Slice U32} {b : Bool} (h : parse.has_duplicates s = ok b) (hb : ¬b = true) :
    s.val.Nodup := by
  cases b
  · exact has_duplicates_false h
  · exact absurd rfl hb

/-- `Input::fast_declaration` (`parse.rs:1638-1690`) reads a safe theorem or definition of the common
layout: its name is a visible constant, its type and value expressions of the record, its universe
parameters distinct; a theorem is opaque, a definition has the value as its body and no identity. -/
theorem fast_declaration_ok {inp : parse.Input} {rest : Slice U8} {d : env.Decl} {value : U32} {thm : Bool}
    {len : Usize} (hT : IngestTablesOK inp) (hV : VisibleOK inp)
    (h : parse.Input.fast_declaration inp rest = ok (some (d, value, thm, len))) :
    TermClosed inp.t d.ty ∧ NameOK inp.env d.name ∧ TermClosed inp.t value ∧ d.unsafe_ = false ∧
      d.«partial» = false ∧ d.params.val.Nodup ∧
      ((d.kind = .Opaque ∧ thm = true) ∨ ∃ hints, d.kind = .Definition value hints ∧ d.identity = none) := by
  unfold parse.Input.fast_declaration at h
  unwind h
  all_goals cases Result.ok_injective h
  all_goals
    refine ⟨indexMap_next_ok hT.2.2 (by assumption), hV _ _ (indexMap_next_ok hT.1 (by assumption))
      (by assumption), indexMap_next_ok hT.2.2 (by assumption), rfl, rfl,
      by simpa [vec_deref_val] using nodup_of_dup (s := alloc.vec.Vec.deref _) (by assumption) (by assumption), ?_⟩
  all_goals first
    | exact .inl ⟨rfl, (by assumption)⟩
    | exact .inr ⟨_, rfl, rfl⟩

#print axioms fast_declaration_ok

end Layered.Check
