import Layered.Check.InstallFrame
import Layered.Check.EnvOKSteps
import Layered.Check.QuotientDeclare
import Layered.Builtins.Validate
import Layered.Check.AddTyped
import Layered.Check.Iter

/-!
# Installing Unsafe and Partial Declarations (`parse.rs:1187-1309`, `declaration.rs:310-338`)

`install` checks an unsafe or partial declaration structurally and installs it uninterpreted, without a
typing job; `mutual_definition_block` does the same for an unsafe or partial mutual block, checking every
member before inserting any. The checks keep the input's core fields, `builtins::validate` accepts each
row, and `Environment::insert` writes it. The rows written are admissible for the environment invariant:
`validate` rejects reserved names for unsafe and partial rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms Layered.Builtins

namespace Layered.Check

private theorem err_ne_ok {α β : Type} {e : β} {x : α} : (core.result.Result.Err e : core.result.Result α β) ≠ .Ok x :=
  fun h => by cases h

private theorem install_unsafe_eq {inp inp' : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} (hU : d.unsafe_ = true)
    (h : parse.Input.install inp d value thm fp = ok (.Ok (), inp')) :
    ∃ (self2 : parse.Input) (d' : env.Decl) (t1 : term.Terms) (e : env.Environment) (c : Usize),
      inp' = { self2 with t := t1, env := e, count := c } ∧ InputInstallCoreEq self2 inp ∧
      parse.Input.check_closed inp d.name d.ty = ok (.Ok ()) ∧
      (∀ v, value = some v → parse.Input.check_closed inp d.name v = ok (.Ok ())) ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      builtins.validate self2.t self2.env synthetic.Context.LIVE d' = ok (.Ok (), t1) ∧
      env.Environment.insert self2.env d' = ok (.Ok (), e) := by
  unfold parse.Input.install at h
  simp only [hU, bind_ok, ↓reduceIte] at h
  unwind h using [check_uninterpreted_expr_install_core, fingerprint_of_install_core]
  all_goals first
    | contradiction
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       refine ⟨_, _, _, _, _, rfl, ?_, (by assumption), ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by assumption),
         (by assumption)⟩
       · first
           | assumption
           | exact InputInstallCoreEq.trans (by assumption) (by assumption)
           | exact InputInstallCoreEq.trans (by assumption) (InputInstallCoreEq.trans (by assumption) (by assumption))
       · intro v hv
         first
           | (cases hv; assumption)
           | cases hv
       · rfl
       · rfl
       · rfl
       · first
           | rfl
           | exact (by assumption : d.kind = _).symm
       · exact hU.symm
       · rfl)

private theorem install_partial_eq {inp inp' : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} (hU : d.unsafe_ = false) (hP : d.«partial» = true)
    (h : parse.Input.install inp d value thm fp = ok (.Ok (), inp')) :
    ∃ (self2 : parse.Input) (d' : env.Decl) (t1 : term.Terms) (e : env.Environment) (c : Usize),
      inp' = { self2 with t := t1, env := e, count := c } ∧ InputInstallCoreEq self2 inp ∧
      parse.Input.check_closed inp d.name d.ty = ok (.Ok ()) ∧
      (∀ v, value = some v → parse.Input.check_closed inp d.name v = ok (.Ok ())) ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      builtins.validate self2.t self2.env synthetic.Context.LIVE d' = ok (.Ok (), t1) ∧
      env.Environment.insert self2.env d' = ok (.Ok (), e) := by
  unfold parse.Input.install at h
  simp only [hU, hP, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  unwind h using [check_uninterpreted_expr_install_core, fingerprint_of_install_core]
  all_goals first
    | contradiction
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       refine ⟨_, _, _, _, _, rfl, ?_, (by assumption), ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by assumption),
         (by assumption)⟩
       · first
           | assumption
           | exact InputInstallCoreEq.trans (by assumption) (by assumption)
           | exact InputInstallCoreEq.trans (by assumption) (InputInstallCoreEq.trans (by assumption) (by assumption))
       · intro v hv
         first
           | (cases hv; assumption)
           | cases hv
       · rfl
       · rfl
       · rfl
       · first
           | rfl
           | exact (by assumption : d.kind = _).symm
       · exact hU.symm
       · exact hP.symm)

/-- `install` on an unsafe or partial declaration (`parse.rs:1187-1250`): the type and value are closed
in the input's store, the row is the declaration with its kind and an identity, validated and inserted
into the input's environment after passes that keep the input's core fields. -/
theorem install_uninterpreted_eq {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (hu : d.unsafe_ = true ∨ d.«partial» = true)
    (h : parse.Input.install inp d value thm fp = ok (.Ok (), inp')) :
    ∃ (self2 : parse.Input) (d' : env.Decl) (t1 : term.Terms) (e : env.Environment) (c : Usize),
      inp' = { self2 with t := t1, env := e, count := c } ∧ InputInstallCoreEq self2 inp ∧
      parse.Input.check_closed inp d.name d.ty = ok (.Ok ()) ∧
      (∀ v, value = some v → parse.Input.check_closed inp d.name v = ok (.Ok ())) ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      builtins.validate self2.t self2.env synthetic.Context.LIVE d' = ok (.Ok (), t1) ∧
      env.Environment.insert self2.env d' = ok (.Ok (), e) := by
  by_cases hU : d.unsafe_ = true
  · exact install_unsafe_eq hU h
  · exact install_partial_eq (by simpa using hU) (by simpa [hU] using hu) h

/-- `validate` accepts a row with a reserved name only when it is safe. -/
theorem validate_reserved_row {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    (hw : InMemoryArenaWF ev.names) (hv : builtins.validate t ev ctx d = ok (.Ok (), t')) :
    ∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts →
      d.unsafe_ = false ∧ d.«partial» = false := by
  intro text hc ht
  refine validate_reserved_safe hv (nm := text) ?_ (.inl ?_)
  · unfold declName
    simp only [env.Environment.impl.names, lift, bind_ok,
      arena_index_of_cell hw (by rw [cast_usize_val]; exact hc), alloc.sync.Arc.as_ref]
  · simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [reservedNames]

/-- `install` on an unsafe or partial constant (`parse.rs:1187-1250`) writes an admissible row: the
declaration with its kind, closed type and value, validated, in the input's term store; the name tables
and every other core field of the input stay. -/
theorem install_uninterpreted_ok {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (hu : d.unsafe_ = true ∨ d.«partial» = true) (hnamed : d.name.val < arenaLen inp.env.names)
    (hk : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (h : parse.Input.install inp d value thm fp = ok (.Ok (), inp')) :
    rows d.name = none ∧ ∃ (inp1 : parse.Input) (d' : env.Decl), InputInstallCoreEq inp1 inp ∧
      inp' = { inp1 with t := inp'.t, env := inp'.env, count := inp'.count } ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      builtins.validate inp.t inp.env synthetic.Context.LIVE d' = ok (.Ok (), inp'.t) ∧
      EnvOK inp.t inp'.env ctx (Function.update rows d.name (some d')) ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern := by
  obtain ⟨self2, d', t1, e, c, rfl, hcore, hcl, hval, hn, hp, hty, hkd, hus, hpa, hv, hins⟩ :=
    install_uninterpreted_eq hu h
  have henv : self2.env = inp.env := hcore.2.1
  have ht : self2.t = inp.t := hcore.1
  rw [henv, ht] at hv
  rw [henv] at hins
  obtain ⟨hfresh, -, hnm, hmap, hkeys, hint⟩ := env_insert_rows hE.table hins
  have hrow : RowOK inp.t inp.env d' := by
    refine ⟨by rw [hty]; exact check_closed_ok hok hcl, fun v0 hints0 hd => ?_,
      fun _ _ _ _ _ _ _ _ hd => ?_, fun _ _ _ _ _ _ _ _ _ hd => ?_, fun _ _ _ hd => ?_,
      validate_reserved_row hE.namesWF hv, by rw [hn]; exact hnamed, fun _ hd => ?_⟩
    all_goals rw [hkd] at hd
    all_goals rcases hk with hk | ⟨v, hints, hk, hvs⟩ | hk <;> rw [hk] at hd <;> cases hd
    exact check_closed_ok hok (hval _ hvs)
  have hE' := hE.insert hins hrow
  rw [hn] at hE'
  exact ⟨by rw [← hn]; exact hfresh, self2, d', hcore, rfl, hn, hp, hty, hkd, hus, hpa, hv, hE', hnm, hmap, hkeys, hint⟩

#print axioms install_uninterpreted_ok

/-! ### Mutual definition blocks -/

/-- `mutual_definitions` insertion loop (`parse.rs:1306-1309`): every member is inserted, each an admissible
row, keeping the name tables. -/
theorem mutual_insert_loop_ok {t : term.Terms} {ctx : synthetic.Context} (names : alloc.vec.Vec U32)
    (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input) out,
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = ok out →
      ∀ rows, EnvOK t self.env ctx rows → (∀ p ∈ iter.val, RowOK t self.env p.1) →
      ∀ inp', out = .inl inp' →
        inp' = { self with env := inp'.env, count := inp'.count } ∧
        EnvOK t inp'.env ctx (iter.val.foldl (fun r p => Function.update r p.1.name (some p.1)) rows) ∧
        inp'.env.names = self.env.names ∧ inp'.env.name_map = self.env.name_map ∧
        inp'.env.name_keys = self.env.name_keys ∧ inp'.env.name_intern = self.env.name_intern ∧
        ∀ (n : U32) (d : env.Decl), rows n = some d → (iter.val.foldl (fun (r : U32 → Option env.Decl) p => Function.update r p.1.name (some p.1)) rows) n = some d := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter self out h rows hE hrows inp' hout
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases intoIter_next hn with ⟨rfl, he⟩ | ⟨⟨d, v⟩, rfl, he⟩
  · cases Result.ok_injective h
    cases hout
    rw [he]
    exact ⟨rfl, hE, rfl, rfl, rfl, rfl, fun _ _ h => h⟩
  · simp only at h
    obtain ⟨⟨r, e⟩, hins, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      cases hout
    | Ok u =>
      simp only at h
      obtain ⟨i, -, h⟩ := bind_eq_ok h
      have hrow := hrows (d, v) (by rw [he]; exact .head _)
      obtain ⟨hfresh, -, hnm, hmap, hkeys, hint⟩ := env_insert_rows hE.table hins
      have hE1 := hE.insert hins hrow
      obtain ⟨heq, hE2, hnm2, hmap2, hkeys2, hint2, hold⟩ := ih iter1 { self with env := e, count := i } out h _ hE1
        (fun p hp => (hrows p (by rw [he]; exact .tail _ hp)).insert hE.table hins) inp' hout
      refine ⟨heq, ?_, hnm2.trans hnm, hmap2.trans hmap, hkeys2.trans hkeys, hint2.trans hint, fun n d0 hn => ?_⟩
      · rw [he]
        exact hE2
      · rw [he]
        refine hold n d0 ?_
        have hne : n ≠ d.name := fun h' => by rw [h', hfresh] at hn; cases hn
        rw [Function.update_of_ne hne]
        exact hn

theorem mutual_insert_loop_err (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input) out,
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = ok out → ∀ x, out ≠ .inr (.Ok (), x) := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter self out h x hx
  subst hx
  unwind h
  all_goals first
    | cases Result.ok_injective h
    | exact ih _ _ _ h x rfl

/-- `a` is `b` up to its string-package flag. -/
def SPOnly (a b : parse.Input) : Prop := ∃ sp, a = { b with string_package := sp }

theorem SPOnly.refl (a : parse.Input) : SPOnly a a := ⟨a.string_package, rfl⟩

theorem SPOnly.trans {a b c : parse.Input} (h1 : SPOnly a b) (h2 : SPOnly b c) : SPOnly a c := by
  obtain ⟨s1, rfl⟩ := h1
  obtain ⟨s2, rfl⟩ := h2
  exact ⟨s1, rfl⟩

theorem string_literal_support_sp {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : SPOnly self' self := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨_, rfl⟩)

theorem check_uninterpreted_expr_loop0_sp (params : Slice U32)
    (scope : Slice (U32 × Usize)) (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rejects_unsafe m seen = Result.ok res →
      SPOnly (litOut res) self := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h
  unwind h using [string_literal_support_sp, check_uninterpreted_expr_loop0_loop0_eq']
  all_goals first
    | (cases Result.ok_injective h; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h; clear_steps; simp_all only [litOut, ueOut]; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h; obtain ⟨sp1, rfl⟩ := ‹SPOnly _ _›; exact ⟨_, rfl⟩)
    | (obtain ⟨sp, hsp⟩ := ih _ _ _ _ h; exact ⟨sp, hsp⟩)
    | (obtain ⟨sp, hsp⟩ := ih _ _ _ _ h; obtain ⟨sp1, rfl⟩ := ‹SPOnly _ _›; exact ⟨sp, hsp⟩)
    | (obtain ⟨sp, hsp⟩ := ih _ _ _ _ h; clear_steps; simp_all only [litOut, ueOut]; exact ⟨sp, rfl⟩)

theorem check_uninterpreted_expr_sp {self self' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_uninterpreted_expr self root params scope rejects_unsafe = Result.ok (r, self')) :
    SPOnly self' self := by
  unfold parse.Input.check_uninterpreted_expr at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h
       exact check_uninterpreted_expr_loop0_sp params scope root rejects_unsafe _ _ _ _ _ ‹_›)

#print axioms check_uninterpreted_expr_sp


/-- `mutual_definitions` checking loop (`parse.rs:1291-1305`): every member, a definition of its value
with an interned name, is checked closed and validated against the input's term store and environment,
which the checks keep; the members are then inserted. -/
theorem mutual_check_loop_ok {t0 : term.Terms} {env0 : env.Environment}
    (hok : StoreOK t0.u.levels t0.scope) (hw : InMemoryArenaWF env0.names)
    (decls : alloc.vec.Vec (env.Decl × U32)) (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize))
    (hdecl : ∀ p ∈ decls.val, (∃ hints, p.1.kind = .Definition p.2 hints) ∧ p.1.name.val < arenaLen env0.names) :
    ∀ (self : parse.Input) (iter : core.slice.iter.Iter (env.Decl × U32)) res,
      parse.Input.mutual_definitions_loop0 self decls names scope iter = ok res →
      self.t = t0 → self.env = env0 → (∀ p ∈ sliceRest iter, p ∈ decls.val) →
      (∀ p ∈ decls.val, p ∈ sliceRest iter ∨ RowOK t0 env0 p.1) →
      ∀ inp', (res = .inr inp' ∨ res = .inl (.Ok (), inp')) →
      ∃ (selfE : parse.Input) (iter2 : alloc.vec.into_iter.IntoIter (env.Decl × U32)),
        InputInstallCoreEq selfE self ∧ SPOnly selfE self ∧ (∀ p ∈ decls.val, RowOK t0 env0 p.1) ∧
        alloc.vec.IntoIteratorVec.into_iter decls = ok iter2 ∧
        parse.Input.mutual_definitions_loop0_loop0 iter2 selfE names scope = ok (.inl inp') := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih self iter res h ht he hsub hinv inp' hres
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨ho, hrest⟩ := slice_next_rest hn
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases hsl : sliceRest iter with
  | nil =>
    rw [hsl, List.head?_nil] at ho
    subst ho
    obtain ⟨iter2, hi2, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    have hall : ∀ p ∈ decls.val, RowOK t0 env0 p.1 := fun p hp =>
      (hinv p hp).resolve_left (by rw [hsl]; exact List.not_mem_nil)
    cases s1 with
    | inr p =>
      cases Result.ok_injective hs
      simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
      · cases hres
        exact absurd rfl (mutual_insert_loop_err names scope _ _ _ hs1 inp')
    | inl self1 =>
      cases Result.ok_injective hs
      simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
        exact ⟨self, iter2, InputInstallCoreEq.refl _, SPOnly.refl _, hall, hi2, hs1⟩
      · cases hres
  | cons p rest =>
    rw [hsl, List.head?_cons] at ho
    subst ho
    obtain ⟨d, value⟩ := p
    have hpd : (d, value) ∈ decls.val := hsub _ (by rw [hsl]; exact .head _)
    obtain ⟨⟨hints, hkd⟩, hnm⟩ := hdecl _ hpd
    have key : ∀ x, s = .inr (.inl x) → ∃ (self2 : parse.Input) (t' : term.Terms),
        x = ({ self2 with t := t' }, decls, names, scope, iter1) ∧ InputInstallCoreEq self2 self ∧ SPOnly self2 self ∧
        parse.Input.check_closed self d.name d.ty = ok (.Ok ()) ∧
        parse.Input.check_closed self d.name value = ok (.Ok ()) ∧
        builtins.validate self2.t self2.env synthetic.Context.LIVE d = ok (.Ok (), t') := by
      intro x hx
      subst hx
      unwind hs using [check_uninterpreted_expr_install_core, check_uninterpreted_expr_sp]
      all_goals first
        | (cases Result.ok_injective hs
           exact ⟨_, _, rfl, InputInstallCoreEq.trans (by assumption) (by assumption),
             SPOnly.trans (by assumption) (by assumption), (by assumption), (by assumption), (by assumption)⟩)
        | cases Result.ok_injective hs
    have hnot : ∀ y, s ≠ .inr (.inr y) := by
      intro y hy
      subst hy
      unwind hs
      all_goals cases Result.ok_injective hs
    have hinl : ∀ q, s = .inl q → q.1 ≠ .Ok () := by
      intro q hq
      subst hq
      unwind hs
      all_goals first
        | (cases Result.ok_injective hs; exact err_ne_ok)
        | cases Result.ok_injective hs
    rcases s with q | x | y
    · simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
      · cases hres
        exact absurd rfl (hinl _ rfl)
    · obtain ⟨self2, t', rfl, hc, hsp, hcl1, hcl2, hv⟩ := key _ rfl
      simp only at h
      have ht' : t' = self2.t :=
        builtins_validate_nonreserved_eq (.inl ⟨_, _, hkd⟩) (by rw [hc.2.1, he]; exact hw) hv
      subst ht'
      have hrow : RowOK t0 env0 d := by
        have hc0 : StoreOK self.t.u.levels self.t.scope := by rw [ht]; exact hok
        refine ⟨by rw [← ht]; exact check_closed_ok hc0 hcl1, fun v0 h0 hd => ?_,
          fun _ _ _ _ _ _ _ _ hd => ?_, fun _ _ _ _ _ _ _ _ _ hd => ?_, fun _ _ _ hd => ?_,
          by rw [← he, ← hc.2.1]; exact validate_reserved_row (by rw [hc.2.1, he]; exact hw) hv, hnm,
          fun _ hd => ?_⟩
        all_goals rw [hkd] at hd
        all_goals cases hd
        rw [← ht]
        exact check_closed_ok hc0 hcl2
      have hinv' : ∀ q ∈ decls.val, q ∈ sliceRest iter1 ∨ RowOK t0 env0 q.1 := by
        intro q hq
        rcases hinv q hq with hq' | hq'
        · rw [hsl] at hq'
          rcases List.mem_cons.mp hq' with rfl | hq'
          · exact .inr hrow
          · left; rw [hrest, hsl]; exact hq'
        · exact .inr hq'
      obtain ⟨selfE, iter2, hcE, hspE, hrows, hi2, hl⟩ := ih _ _ _ h (by rw [hc.1, ht]) (by rw [hc.2.1, he])
        (fun q hq => hsub q (by rw [hsl]; rw [hrest, hsl] at hq; exact .tail _ hq)) hinv' inp' hres
      exact ⟨selfE, iter2, hcE.trans hc, hspE.trans (by obtain ⟨s0, hs0⟩ := hsp; exact ⟨s0, by rw [hs0]⟩), hrows,
        hi2, hl⟩
    · exact absurd rfl (hnot y)

#print axioms mutual_insert_loop_ok

/-- `Input::mutual_definitions` (`parse.rs:1284-1309`): members that are definitions of their values with
interned names are written as admissible rows in the input's term store, after checks that keep the
input's core fields; the name tables stay. -/
theorem mutual_definitions_ok {inp inp' : parse.Input} {decls : alloc.vec.Vec (env.Decl × U32)}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (hdecl : ∀ p ∈ decls.val, (∃ hints, p.1.kind = .Definition p.2 hints) ∧ p.1.name.val < arenaLen inp.env.names)
    (h : parse.Input.mutual_definitions inp decls = ok (.Ok (), inp')) :
    ∃ selfE : parse.Input, InputInstallCoreEq selfE inp ∧ SPOnly selfE inp ∧
      inp' = { selfE with env := inp'.env, count := inp'.count } ∧
      EnvOK inp.t inp'.env ctx (decls.val.foldl (fun r p => Function.update r p.1.name (some p.1)) rows) ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      ∀ (n : U32) (d : env.Decl), rows n = some d → (decls.val.foldl (fun (r : U32 → Option env.Decl) p => Function.update r p.1.name (some p.1)) rows) n = some d := by
  have fin : ∀ (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize))
      (iter : core.slice.iter.Iter (env.Decl × U32)) res,
      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global decls = ok iter →
      parse.Input.mutual_definitions_loop0 inp decls names scope iter = ok res →
      (res = .inr inp' ∨ res = .inl (.Ok (), inp')) →
      ∃ selfE : parse.Input, InputInstallCoreEq selfE inp ∧ SPOnly selfE inp ∧
        inp' = { selfE with env := inp'.env, count := inp'.count } ∧
        EnvOK inp.t inp'.env ctx (decls.val.foldl (fun r p => Function.update r p.1.name (some p.1)) rows) ∧
        inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
        inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
        ∀ (n : U32) (d : env.Decl), rows n = some d → (decls.val.foldl (fun (r : U32 → Option env.Decl) p => Function.update r p.1.name (some p.1)) rows) n = some d := by
    intro names scope iter res hii hl hres
    have hsr : sliceRest iter = decls.val := by
      unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at hii
      cases Result.ok_injective hii
      simp only [sliceRest, List.drop_zero]
      rfl
    obtain ⟨selfE, iter2, hcE, hspE, hrows, hi2, hl2⟩ := mutual_check_loop_ok hok hE.namesWF decls names scope hdecl
      inp iter res hl rfl rfl (fun q hq => by rw [hsr] at hq; exact hq) (fun q hq => .inl (by rw [hsr]; exact hq))
      inp' hres
    have hv2 : iter2.val = decls.val := by
      unfold alloc.vec.IntoIteratorVec.into_iter at hi2
      cases Result.ok_injective hi2
      rfl
    have henv : selfE.env = inp.env := hcE.2.1
    obtain ⟨heq, hE2, hnm, hmap, hkeys, hint, hold⟩ := mutual_insert_loop_ok (t := inp.t) (ctx := ctx) names scope
      iter2 selfE _ hl2 rows (by rw [henv]; exact hE) (fun q hq => by rw [henv]; rw [hv2] at hq; exact hrows q hq)
      inp' rfl
    rw [hv2] at hE2 hold
    rw [henv] at hnm hmap hkeys hint
    exact ⟨selfE, hcE, hspE, heq, hE2, hnm, hmap, hkeys, hint, hold⟩
  unfold parse.Input.mutual_definitions at h
  unwind h
  all_goals first
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | exact fin _ _ _ _ (by assumption) (by assumption) (.inr (by cases Result.ok_injective h; rfl))
    | exact fin _ _ _ _ (by assumption) (by assumption) (.inl (by cases Result.ok_injective h; rfl))

#print axioms mutual_definitions_ok

/-- The member of a mutual block that `mutual_definition_block` builds from the record `m`: its
signature as a definition of `m`'s value, with the block's flags and an interned name. -/
def FromDef (ev : env.Environment) (u p : Bool) (m : declaration.MutualDefinition) (q : env.Decl × U32) : Prop :=
  q.1.name = m.signature.name ∧ q.1.params = m.signature.params ∧ q.1.ty = m.signature.ty ∧
    q.1.kind = .Definition m.value m.hints ∧ q.1.unsafe_ = u ∧ q.1.«partial» = p ∧ q.2 = m.value ∧
    ∃ x, arenaCell ev.names q.1.name.val = some x

theorem mutual_block_loop_err :
    ∀ (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition) (s : parse.Input) (sf : declaration.Safety)
      (u p : Bool) (ds : alloc.vec.Vec (env.Decl × U32)) res,
      declaration.Input.mutual_definition_block_loop iter s sf u p ds = ok res → ∀ r, res = .inr r → r ≠ .Ok () := by
  partial_induct declaration.Input.mutual_definition_block_loop
  intro loop ih iter s sf u p ds res h r hr
  subst hr
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact err_ne_ok)
    | cases Result.ok_injective h
    | exact ih _ _ _ _ _ _ _ h r rfl

theorem mutual_block_loop_ok :
    ∀ (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition) (s : parse.Input) (sf : declaration.Safety)
      (u p : Bool) (ds : alloc.vec.Vec (env.Decl × U32)) res,
      declaration.Input.mutual_definition_block_loop iter s sf u p ds = ok res →
      ∀ inp', res = .inl (.Ok (), inp') →
      ∃ (ds' : alloc.vec.Vec (env.Decl × U32)) (new : List (env.Decl × U32)), ds'.val = ds.val ++ new ∧
        List.Forall₂ (FromDef s.env u p) iter.val new ∧
        parse.Input.mutual_definitions s ds' = ok (.Ok (), inp') := by
  partial_induct declaration.Input.mutual_definition_block_loop
  intro loop ih iter s sf u p ds res h inp' hres
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases intoIter_next hn with ⟨rfl, he⟩ | ⟨m, rfl, he⟩
  · simp only at h
    obtain ⟨⟨r, self1⟩, hmd, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases Result.ok_injective h
    cases hres
    exact ⟨ds, [], by simp, by rw [he]; exact .nil, hmd⟩
  · simp only at h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
    cases r with
    | Err _ =>
      cases Result.ok_injective hsv
      simp only at h
      cases Result.ok_injective h
      cases hres
    | Ok _ =>
      simp only at hsv
      obtain ⟨r1, hr1, hsv⟩ := bind_eq_ok hsv
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hsv
        simp only at h
        cases Result.ok_injective h
        cases hres
      | Ok val =>
        simp only at hsv
        obtain ⟨ds1, hpush, hsv⟩ := bind_eq_ok hsv
        cases Result.ok_injective hsv
        simp only at h
        obtain ⟨ds', new, heq, hf, hmd⟩ := ih _ _ _ _ _ _ _ h inp' hres
        obtain ⟨hn1, hp1, hty1, hk1, hu1, hpa1, -, hcell, -, -⟩ := signature_into_decl_ok hr1
        refine ⟨ds', (val, m.value) :: new, by rw [heq, Layered.Nbe.vec_push hpush]; simp, ?_, hmd⟩
        rw [he]
        exact .cons ⟨hn1, hp1, hty1, hk1, hu1, hpa1, rfl, hcell⟩ hf

/-- `Input::mutual_definition_block` (`declaration.rs:310-338`): an unsafe or partial block writes every
member, built from its record, as an admissible row after checks that keep the input's core fields; the
name tables stay. -/
theorem mutual_definition_block_ok {inp inp' : parse.Input} {defs : alloc.vec.Vec declaration.MutualDefinition}
    {sf : declaration.Safety} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (h : declaration.Input.mutual_definition_block inp defs sf = ok (.Ok (), inp')) :
    ∃ (u p : Bool) (decls : alloc.vec.Vec (env.Decl × U32)) (selfE : parse.Input),
      ((sf = .Unsafe ∧ u = true ∧ p = false) ∨ (sf = .Partial ∧ u = false ∧ p = true)) ∧
      List.Forall₂ (FromDef inp.env u p) defs.val decls.val ∧
      InputInstallCoreEq selfE inp ∧ SPOnly selfE inp ∧ inp' = { selfE with env := inp'.env, count := inp'.count } ∧
      EnvOK inp'.t inp'.env ctx (decls.val.foldl (fun r q => Function.update r q.1.name (some q.1)) rows) ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      ∀ (n : U32) (d : env.Decl), rows n = some d → (decls.val.foldl (fun (r : U32 → Option env.Decl) q => Function.update r q.1.name (some q.1)) rows) n = some d := by
  have fin : ∀ (u p : Bool) (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition) res,
      alloc.vec.IntoIteratorVec.into_iter defs = ok iter →
      declaration.Input.mutual_definition_block_loop iter inp sf u p
        (alloc.vec.Vec.with_capacity (env.Decl × U32) (alloc.vec.Vec.len defs)) = ok res →
      res = .inl (.Ok (), inp') →
      ∃ (decls : alloc.vec.Vec (env.Decl × U32)) (selfE : parse.Input),
        List.Forall₂ (FromDef inp.env u p) defs.val decls.val ∧
        InputInstallCoreEq selfE inp ∧ SPOnly selfE inp ∧ inp' = { selfE with env := inp'.env, count := inp'.count } ∧
        EnvOK inp'.t inp'.env ctx (decls.val.foldl (fun r q => Function.update r q.1.name (some q.1)) rows) ∧
        inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
        inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
        ∀ (n : U32) (d : env.Decl), rows n = some d → (decls.val.foldl (fun (r : U32 → Option env.Decl) q => Function.update r q.1.name (some q.1)) rows) n = some d := by
    intro u p iter res hii hl hres
    have hiv : iter.val = defs.val := by
      unfold alloc.vec.IntoIteratorVec.into_iter at hii
      cases Result.ok_injective hii
      rfl
    obtain ⟨ds', new, heq, hf, hmd⟩ := mutual_block_loop_ok _ _ _ _ _ _ _ hl inp' hres
    have hnew : ds'.val = new := by simpa [alloc.vec.Vec.with_capacity] using heq
    rw [hiv, ← hnew] at hf
    have hgood' : ∀ q ∈ ds'.val, ∃ m ∈ defs.val, FromDef inp.env u p m q := fun q hq =>
      forall₂_exists_left hf q hq
    obtain ⟨selfE, hcE, hspE, heq, hE2, hnm, hmap, hkeys, hint, hold⟩ := mutual_definitions_ok hok hE (fun q hq => by
      obtain ⟨m, -, hn, -, -, hk, -, -, hv, x, hx⟩ := hgood' q hq
      exact ⟨⟨m.hints, by rw [hk, hv]⟩, arenaCell_some_lt hE.namesWF hx⟩) hmd
    have ht : inp'.t = inp.t := by rw [heq]; exact hcE.1
    exact ⟨ds', selfE, hf, hcE, hspE, heq, by rw [ht]; exact hE2, hnm, hmap, hkeys, hint, hold⟩
  unfold declaration.Input.mutual_definition_block at h
  unwind h
  all_goals first
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1
        (mutual_block_loop_err _ _ _ _ _ _ _ (by assumption) _ rfl)
    | (obtain ⟨decls, selfE, hg, hc, hsp, he, hE2, hn⟩ := fin _ _ _ _ (by assumption) (by assumption)
         (by cases Result.ok_injective h; rfl)
       exact ⟨_, _, decls, selfE, .inl ⟨rfl, rfl, rfl⟩, hg, hc, hsp, he, hE2, hn⟩)
    | (obtain ⟨decls, selfE, hg, hc, hsp, he, hE2, hn⟩ := fin _ _ _ _ (by assumption) (by assumption)
         (by cases Result.ok_injective h; rfl)
       exact ⟨_, _, decls, selfE, .inr ⟨rfl, rfl, rfl⟩, hg, hc, hsp, he, hE2, hn⟩)

#print axioms mutual_definition_block_ok

/-- `mutual_definition_block` (`declaration.rs:310-338`) changes only the environment, the package count and
the string-package flag: every other part of the input, the term store, the views, the dependency tables
and the ingest tables among them, stays. -/
theorem mutual_definition_block_frame {inp inp' : parse.Input} {defs : alloc.vec.Vec declaration.MutualDefinition}
    {sf : declaration.Safety} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (h : declaration.Input.mutual_definition_block inp defs sf = ok (.Ok (), inp')) :
    inp' = { inp with env := inp'.env, count := inp'.count, string_package := inp'.string_package } := by
  obtain ⟨-, -, -, selfE, -, -, -, ⟨sp, hsp⟩, heq, -⟩ := mutual_definition_block_ok hok hE h
  have hs : inp'.string_package = sp := by rw [heq, hsp]
  rw [hs]
  rw [heq, hsp]

#print axioms mutual_definition_block_frame

end Layered.Check
