import Layered.Check.GenerateInnerOk
import Layered.Check.InductiveClosed
import Layered.Check.ReserveNames
import Layered.Check.Uniform

/-!
# Checking an Inductive Block

The steps of `inductive.rs:check_block` around the block's generation: the string literal checks,
which keep the environment, the terms and the checking store; the recursor names reserved for the
block's types; and the inductive metadata rows that replace the formers' rows once the block is
generated.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The metadata row `install_inductive_metadata` installs for the family `ik.1` with index level `ik.2`. -/
def MetaRow (recursive reflexive : Bool) (nested : Usize) (result : U32) (ik : inductive.Ind × U32)
    (d : env.Decl) : Prop :=
  ∃ ident : alloc.sync.Arc env.Identity, d = { ik.1.d with
    kind := (env.Kind.Inductive ik.1.params ik.1.indices ik.1.ctors recursive reflexive nested ik.1.all result ik.2),
    identity := some ident }

theorem RowOK.metaRow {t : term.Terms} {ev : env.Environment} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {ik : inductive.Ind × U32} {d : env.Decl} (hd : MetaRow recursive reflexive nested result ik d)
    (hf : DeclFacts t ev ik.1.d) (hres : result.val < arenaLen t.u.levels) : RowOK t ev d := by
  obtain ⟨ident, rfl⟩ := hd
  obtain ⟨hty, hsafe, hname⟩ := hf
  refine ⟨hty, ?_, ?_, ?_, ?_, hsafe, hname, ?_⟩
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk; exact hres
  · intro _ _ _ hk; cases hk
  · intro _ hk; cases hk

/-- `inductive::install_inductive_metadata` loop (`inductive.rs:2925-2955`): each family's row is
replaced by its metadata row, keeping the environment invariant. -/
theorem install_inductive_metadata_loop_ok (recursive reflexive : Bool) (nested : Usize) (result : U32)
    {t : term.Terms} {ctx : synthetic.Context} :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp res : parse.Input),
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = ok res →
      ∀ rows, EnvOK t inp.env ctx rows → result.val < arenaLen t.u.levels →
      (∀ i ∈ sliceRest iter.fst, DeclFacts t inp.env i.d) →
      res = { inp with env := res.env } ∧ res.env.names = inp.env.names ∧ res.env.name_map = inp.env.name_map ∧
      res.env.name_keys = inp.env.name_keys ∧ res.env.name_intern = inp.env.name_intern ∧
      ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested result) ((sliceRest iter.fst).zip (sliceRest iter.snd)) ds ∧
        EnvOK t res.env ctx
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp res h rows hE hres hfs
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨i1, index, rfl, hfst, hsnd⟩
  · simp only at h1
    cases Result.ok_injective h1
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz]
    exact ⟨rfl, rfl, rfl, rfl, rfl, [], .nil, hE⟩
  · simp only at h1
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
    obtain ⟨a, -, h5⟩ := bind_eq_ok h4
    obtain ⟨inp1, hrep, h6⟩ := bind_eq_ok h5
    have hdd := decl_clone_eq hd
    subst d
    rw [vec_clone_ok (fun _ => rfl)] at hv hv1
    have hvv := Result.ok_injective hv
    have hvv1 := Result.ok_injective hv1
    subst v v1
    rw [hfst] at hfs
    have hrowd : MetaRow recursive reflexive nested result (i1, index)
        { i1.d with
          kind := (env.Kind.Inductive i1.params i1.indices i1.ctors recursive reflexive nested i1.all result index),
          identity := some a } := ⟨a, rfl⟩
    have hrow := RowOK.metaRow hrowd (hfs i1 List.mem_cons_self) hres
    obtain ⟨hE1, hinp1⟩ := EnvOK.replace hE hrep hrow
    obtain ⟨-, hnames, hmap, hkeys, hint, -⟩ := replace_rows hE.table hrep
    obtain ⟨hres', hn2, hm2, hk2, hi2, ds, hds, hE2⟩ := ih iter1 inp1 res h6 _ hE1 hres (fun i hi => by
      obtain ⟨h1, h2, h3⟩ := hfs i (List.mem_cons_of_mem _ hi)
      exact ⟨h1, fun text hc ht => h2 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3⟩)
    refine ⟨by rw [hres', hinp1], by rw [hn2, hnames], by rw [hm2, hmap], by rw [hk2, hkeys], by rw [hi2, hint], _ :: ds,
      by rw [hfst, hsnd, List.zip_cons_cons]; exact .cons hrowd hds, by simpa using hE2⟩

/-- `inductive::install_inductive_metadata` (`inductive.rs:2925-2955`): the formers' rows are replaced by
their metadata rows, keeping the environment invariant, and only the environment changes. -/
theorem install_inductive_metadata_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {index_levels : Slice U32} {rows : U32 → Option env.Decl}
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels = ok inp')
    (hE : EnvOK t inp.env ctx rows) (hres : result.val < arenaLen t.u.levels)
    (hfs : ∀ i ∈ inds.val, DeclFacts t inp.env i.d) :
    inp' = { inp with env := inp'.env } ∧ inp'.env.names = inp.env.names ∧
      inp'.env.name_map = inp.env.name_map ∧ inp'.env.name_keys = inp.env.name_keys ∧
      inp'.env.name_intern = inp.env.name_intern ∧ ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested result) (inds.val.zip index_levels.val) ds ∧
        EnvOK t inp'.env ctx
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨hinp, hn, hm, hk, hi, ds, hds, hE2⟩ :=
    install_inductive_metadata_loop_ok recursive reflexive nested result _ inp inp' h2 rows hE hres
      (by simpa [sliceRest] using hfs)
  exact ⟨hinp, hn, hm, hk, hi, ds, by simpa [sliceRest] using hds, hE2⟩

#print axioms install_inductive_metadata_ok

/-- `inductive::reserved_recursor_names` loop (`inductive.rs:796-802`): each type gets a recursor name,
interned into the environment, and only the environment changes. -/
theorem reserved_recursor_names_loop_ok :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = ok out →
      out.1.val.length = recnames.val.length + (sliceRest iter).length ∧ out.2 = { inp with env := out.2.env } ∧
      DeclsKept inp.env out.2.env ∧ NamesGrow inp.env out.2.env ∧ NamesKeep inp.env out.2.env ∧
      NewCells inp.env out.2.env := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨rfl, rfl, DeclsKept.refl _, NamesGrow.refl _, NamesKeep.refl _, NewCells.refl _⟩
  | some n =>
    simp only at h1
    have hcons : sliceRest iter = n :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns hsn
    obtain ⟨hlen, hout, hk2, hg2, hkeep2, hc2⟩ := ih iter1 { inp with env := e } recnames1 out h3
    refine ⟨?_, by rw [hout], hk.trans hk2, hg.trans hg2, hkeep.trans hkeep2, hc.trans hkeep hc2 hkeep2⟩
    rw [hlen, Layered.Nbe.vec_push hpush, hcons]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- `inductive::reserved_recursor_names` (`inductive.rs:796-802`): one recursor name per type, interned
into the environment, which keeps the environment invariant; only the environment changes. -/
theorem reserved_recursor_names_ok {t : term.Terms} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (h : inductive.reserved_recursor_names inp names = ok (recnames, inp')) (hE : EnvOK t inp.env ctx rows) :
    recnames.val.length = names.val.length ∧ inp' = { inp with env := inp'.env } ∧
      ArenaExtends inp.env.names inp'.env.names ∧ EnvOK t inp'.env ctx rows := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hlen, hout, hk, hg, hkeep, hc⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') h1
  exact ⟨by simpa [sliceRest, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using hlen, hout,
    (hkeep hE.namesWF).2, hE.intern hk hg hkeep hc⟩

#print axioms reserved_recursor_names_ok

/-- The input an early-exit loop over an input ends with. -/
def litOut : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) →
    parse.Input
  | .inl i => i
  | .inr p => p.2

/-- The fields the dependency check reads beside the environment and the terms: the views, the recording
flag and the two dependency tables. -/
def DepFields (a b : parse.Input) : Prop :=
  a.views = b.views ∧ a.recording_deps = b.recording_deps ∧ a.dependencies = b.dependencies ∧
    a.dep_graph.owner = b.dep_graph.owner

theorem DepFields.refl (a : parse.Input) : DepFields a a := ⟨rfl, rfl, rfl, rfl⟩

theorem DepFields.trans {a b c : parse.Input} (h1 : DepFields a b) (h2 : DepFields b c) : DepFields a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

/-- An input step keeps the environment, the terms, the checking store and the dependency fields. -/
def InputFrame (i i' : parse.Input) : Prop :=
  i'.env = i.env ∧ i'.t = i.t ∧ i'.checks = i.checks ∧ DepFields i' i

theorem InputFrame.refl (i : parse.Input) : InputFrame i i := ⟨rfl, rfl, rfl, DepFields.refl i⟩

theorem InputFrame.trans {a b c : parse.Input} (h1 : InputFrame a b) (h2 : InputFrame b c) : InputFrame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem string_literal_support_input {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = ok (r, self')) : InputFrame self self' := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact InputFrame.refl _)

theorem check_string_literals_loop_input (i : parse.Input) :
    ∀ (ret : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) s,
      parse.Input.check_string_literals_loop ret i seen = ok s → InputFrame i (litOut s) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih ret seen s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact InputFrame.refl _ | exact string_literal_support_input ‹_›)
    | exact ih _ _ _ h

/-- `Input::check_string_literals` keeps the environment, the terms and the checking store. -/
theorem check_string_literals_input {self self' : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_string_literals self root = ok (r, self')) : InputFrame self self' := by
  unfold parse.Input.check_string_literals at h
  split at h
  · cases Result.ok_injective h; exact InputFrame.refl _
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
    have hf := check_string_literals_loop_input _ _ _ s hs
    cases s with
    | inl i => cases Result.ok_injective h3; exact hf
    | inr p => cases Result.ok_injective h3; exact hf

theorem check_block_literals_loop0_input :
    ∀ iter (input : parse.Input) s, inductive.check_block_literals_loop0 iter input = ok s →
      InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputFrame.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_input hcs
    cases r with
    | Ok _ => exact hf.trans (ih iter1 input1 s h2)
    | Err _ => cases Result.ok_injective h2; exact hf

theorem check_block_literals_rules_input (recs : alloc.vec.Vec inductive.Rec) (n : U32) (ps : alloc.vec.Vec U32)
    (ty : U32) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 : U32) (u pa : Bool)
    (id : Option (alloc.sync.Arc env.Identity)) (all : alloc.vec.Vec U32)
    (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ iter2 (input : parse.Input) s,
      inductive.check_block_literals_loop1_loop0 iter2 input recs n ps ty i i1 i2 i3 rules b i4 u pa id all iter1
        = ok s → InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1_loop0
  intro loop ih iter2 input s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputFrame.refl _)
    | exact (check_string_literals_input ‹_›).trans (ih _ _ _ h)
    | (cases Result.ok_injective h; exact check_string_literals_input ‹_›)

theorem check_block_literals_loop1_input :
    ∀ iter (input : parse.Input) recs s, inductive.check_block_literals_loop1 iter input recs = ok s →
      InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1
  intro loop ih iter input recs s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputFrame.refl _
  | some r =>
    simp only at h1
    obtain ⟨⟨r1, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_input hcs
    obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h3
      exact hf
    | Ok _ =>
      simp only at hs1
      split at hs1
      · obtain ⟨_, -, hs2⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2', hs3⟩ := bind_eq_ok hs2
        have hf2 := check_block_literals_rules_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s2 hs2'
        cases s2 with
        | inl input2 =>
          cases Result.ok_injective hs3
          exact hf.trans (hf2.trans (ih _ _ _ s h3))
        | inr p =>
          cases Result.ok_injective hs3
          cases Result.ok_injective h3
          exact hf.trans hf2
      · cases Result.ok_injective hs1
        exact hf.trans (ih _ _ _ s h3)

/-- `inductive::check_block_literals` (`inductive.rs:640-655`) keeps the environment, the terms and the
checking store. -/
theorem check_block_literals_input {input input' : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recursors : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_block_literals input inds ctors recursors = ok (r, input')) : InputFrame input input' := by
  unfold inductive.check_block_literals at h
  iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  have hf := check_block_literals_loop0_input _ _ s hs
  cases s with
  | inr p => cases Result.ok_injective h1; exact hf
  | inl input1 =>
    simp only at h1
    cases recursors with
    | Generated => cases Result.ok_injective h1; exact hf
    | Export recs =>
      simp only at h1
      obtain ⟨_, -, h2⟩ := bind_eq_ok h1
      obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
      have hf1 := check_block_literals_loop1_input _ _ _ s1 hs1
      cases s1 with
      | inl input2 => cases Result.ok_injective h3; exact hf.trans hf1
      | inr p => cases Result.ok_injective h3; exact hf.trans hf1

#print axioms check_block_literals_input

/-- `inductive::generate` (`inductive.rs:968-975`) accepts what `generate_inner` accepts. -/
theorem generate_ok {inp out : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {x : alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32}
    (h : inductive.generate inp inds ctors recnames = ok (.Ok x, out)) :
    inductive.generate_inner inp inds ctors recnames = ok (.Ok x, out) := by
  unfold inductive.generate at h
  obtain ⟨⟨r, inp1⟩, hgi, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  obtain ⟨r1, hme, h2⟩ := bind_eq_ok h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
  cases r with
  | Err _ =>
    unfold core.result.Result.map_err at hme
    obtain ⟨_, _, hme⟩ := bind_eq_ok hme
    cases Result.ok_injective hme
  | Ok v =>
    unfold core.result.Result.map_err at hme
    cases Result.ok_injective hme
    exact hgi

/-- `inductive::generate_nested` (`inductive.rs:2858-2918`) on a block of generated recursors: the
nested pass builds its state and replaces the constructors' nested occurrences; when it finds none,
the block is generated by `generate_inner` on the input the pass leaves, with no nested types. -/
theorem generate_nested_flat {input out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32} {decls : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {nested : Usize} {res : U32} {ils : alloc.vec.Vec U32}
    (h : inductive.generate_nested input inds ctors recnames .Generated =
      ok (.Ok (decls, recursive, reflexive, nested, res, ils), out)) :
    ∃ (nst nst1 : inductive.Nested) (inp1 inp2 : parse.Input),
      inductive.Nested.new input inds ctors = ok (.Ok nst, inp1) ∧
      inductive.Nested.replace_ctors nst inp1 = ok (.Ok (), nst1, inp2) ∧
      (nst1.mapping.val = [] → nested = 0#usize ∧
        inductive.generate_inner inp2 inds ctors recnames = ok (.Ok (decls, recursive, reflexive, res, ils), out)) := by
  unfold inductive.generate_nested at h
  obtain ⟨⟨r, inp1⟩, hnew, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h1)).1
  | Ok nst =>
  simp only at h1
  obtain ⟨⟨r1, nst1, inp2⟩, hrc, h2⟩ := bind_eq_ok h1
  try simp only [Aeneas.Std.uncurry_apply_pair] at h2
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h2)).1
  | Ok u =>
  cases u
  refine ⟨nst, nst1, inp1, inp2, hnew, hrc, fun hmap => ?_⟩
  simp only at h2
  obtain ⟨r2, -, h3⟩ := bind_eq_ok h2
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h3)).1
  | Ok _ =>
  simp only at h3
  obtain ⟨s, hs, h4⟩ := bind_eq_ok h3
  cases Result.ok_injective hs
  simp only at h4
  have hlen : alloc.vec.Vec.len nst1.mapping = 0#usize :=
    UScalar.eq_of_val_eq (by change nst1.mapping.val.length = (0#usize).val; rw [hmap]; rfl)
  simp only [hlen, ↓reduceIte] at h4
  obtain ⟨⟨r3, inp3⟩, hgen, h5⟩ := bind_eq_ok h4
  try simp only [Aeneas.Std.uncurry_apply_pair] at h5
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
  | Ok val2 =>
  obtain ⟨g1, g2, g3, g4, g5⟩ := val2
  have h6 := Result.ok_injective h5
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h6
  obtain ⟨⟨rfl, rfl, rfl, hnn, rfl, rfl⟩, rfl⟩ := h6
  exact ⟨by rw [← hnn], generate_ok hgen⟩

/-- `inductive::generate_nested` (`inductive.rs:2886-2900`) with supplied recursors only adds a check of the
nested count, so an accepted run is the run with generated recursors. -/
theorem generate_nested_export {input out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32} {records : inductive.BlockRecords}
    {x : alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32}
    (h : inductive.generate_nested input inds ctors recnames records = ok (.Ok x, out)) :
    inductive.generate_nested input inds ctors recnames .Generated = ok (.Ok x, out) := by
  cases records with
  | Generated => exact h
  | Export recs =>
  unfold inductive.generate_nested at h ⊢
  obtain ⟨⟨r, i1⟩, hr, h⟩ := bind_eq_ok h
  rw [hr, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok nst =>
  simp only at h ⊢
  obtain ⟨⟨r1, n1, i2⟩, hr1, h⟩ := bind_eq_ok h
  rw [hr1, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
  simp only at h ⊢
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
  rw [hr2, bind_ok]
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
  simp only at h ⊢
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  rw [bind_ok]
  cases s with
  | inl u =>
    cases u
    exact h
  | inr p =>
    unwind hs
    all_goals first
      | (cases Result.ok_injective hs
         simp only at h
         cases (Prod.mk.inj (Result.ok_injective h)).1)
      | cases Result.ok_injective hs

/-- Every live engine over the terms `t`, the environment `ev` and the known names `kn` has a ghost under
which the store `s` satisfies the store invariant in the engine's world. -/
def StoreInvAt (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) (s : nbe.Store) : Prop :=
  ∀ en : nbe.Engine, en.t = t → en.env = ev → en.context = synthetic.Context.LIVE → en.known = kn →
    ∃ G, StoreInv (engineWorld en) G s ev

/-- The nested pass of `generate_nested` on a block it finds no nested occurrence in
(`inductive.rs:2120-2170`): `Nested::new` opens the block's parameters in a checker over the input and
`replace_ctors` rebuilds the constructors' types, so only the terms, which grow and keep their
invariants, and the checking store, which keeps the store invariant in the world of the grown terms,
change. -/
def NestedPassFrame : Prop :=
  ∀ (rows : U32 → Option env.Decl) (inp inp1 inp2 : parse.Input) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (nst nst1 : inductive.Nested) (kn : nbe.Known),
    StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
    EnvOK inp.t inp.env synthetic.Context.LIVE rows → nbe.Known.new inp.env synthetic.Context.LIVE = ok kn →
    StoreInvAt inp.t inp.env kn inp.checks →
    inductive.Nested.new inp inds ctors = ok (.Ok nst, inp1) →
    inductive.Nested.replace_ctors nst inp1 = ok (.Ok (), nst1, inp2) → nst1.mapping.val = [] →
    inp2 = { inp with t := inp2.t, checks := inp2.checks } ∧
      ArenaExtends inp.t.scope.nodes inp2.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp2.t.u.levels ∧
      StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
      StoreInvAt inp2.t inp.env kn inp2.checks

#print axioms generate_nested_flat

/-- `inductive::reserved_recursor_names` interns the structural names `X.rec` over environments whose
name tables are consistent: a name already interned is found again without touching the name map, and a
new one gets a fresh name and its display text, which is none of the known constants' texts. So the
name tables stay consistent, the known constants are unchanged, native authorization persists, and the
recursor names are interned names whose texts are not reserved. -/
def RecursorNamesFrame : Prop :=
  ∀ (inp inp' : parse.Input) (names : Slice U32) (recnames : alloc.vec.Vec U32), NameTablesOK inp.env →
    inductive.reserved_recursor_names inp names = ok (recnames, inp') →
    nbe.Known.new inp'.env synthetic.Context.LIVE = nbe.Known.new inp.env synthetic.Context.LIVE ∧
    NameTablesOK inp'.env ∧
    (∀ rn ∈ recnames.val, rn.val < arenaLen inp'.env.names ∧
      ∀ text, arenaCell inp'.env.names rn.val = some text → text ∉ reservedTexts) ∧
    ∀ (t t' : term.Terms) (rs rs' : U32 → Option env.Decl) (m : U32),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t inp.env synthetic.Context.LIVE rs →
      EnvOK t' inp'.env synthetic.Context.LIVE rs' →
      ArenaExtends t.scope.nodes t'.scope.nodes → ArenaExtends t.u.levels t'.u.levels →
      (∀ m d, rs m = some d → rs' m = some d) →
      NativeMatch t inp.env synthetic.Context.LIVE m →
      NativeMatch t' inp'.env synthetic.Context.LIVE m

/-- A recursor name: an interned name whose text is not reserved. -/
def RecGood (ev : env.Environment) (rn : U32) : Prop :=
  rn.val < arenaLen ev.names ∧ ∀ text, arenaCell ev.names rn.val = some text → text ∉ reservedTexts

theorem RecGood.mono {ev ev' : env.Environment} {rn : U32} (h : RecGood ev rn) (hw : InMemoryArenaWF ev.names)
    (hw' : InMemoryArenaWF ev'.names) (hx : ArenaExtends ev.names ev'.names) : RecGood ev' rn := by
  obtain ⟨hlt, hs⟩ := h
  refine ⟨Nat.lt_of_lt_of_le hlt (arenaLen_le_of_extends hw hw' hx), fun text hc => ?_⟩
  obtain ⟨x, hx0⟩ := arenaCell_of_lt hw hlt
  obtain rfl := Option.some.inj (hc.symm.trans (hx _ _ hx0))
  exact hs text hx0

/-- `inductive::reserved_recursor_names` loop (`inductive.rs:796-802`) on consistent name tables keeps
them consistent, leaves the known texts' lookups as they were, grows the key arena, and interns recursor
names. -/
theorem reserved_recursor_names_loop_tables :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = ok out → NameTablesOK inp.env →
      NameTablesOK out.2.env ∧ (∀ K ∈ knownTexts, nameGet out.2.env (toStr K) = nameGet inp.env (toStr K)) ∧
      ArenaExtends inp.env.name_keys out.2.env.name_keys ∧
      ((∀ rn ∈ recnames.val, RecGood inp.env rn) → ∀ rn ∈ out.1.val, RecGood out.2.env rn) := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    exact ⟨hnt, fun _ _ => rfl, ArenaExtends.refl _, fun h => h⟩
  | some n =>
    simp only at h1
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', hget, hcell, hxk⟩ := str_name_tables hnt hsn
    obtain ⟨-, -, hkeep, -⟩ := str_name_interns hsn
    obtain ⟨hntO, hknO, hxkO, hgoodO⟩ := ih iter1 { inp with env := e } recnames1 out h3 hnt'
    refine ⟨hntO, fun K hK => ?_, hxk.trans hxkO, fun hgood => hgoodO fun rn hrn => ?_⟩
    · rw [hknO K hK]
      rcases hget (toStr K) with he | ⟨d, hd, hdK, -⟩
      · exact he
      · exact absurd hdK.symm (recDisplay_safe hd (List.mem_append_left _ hK))
    · rw [Layered.Nbe.vec_push hpush, List.mem_append, List.mem_singleton] at hrn
      rcases hrn with hrn | rfl
      · exact (hgood rn hrn).mono hnt.1 hnt'.1 (hkeep hnt.1).2
      · exact rec_name_unreserved hnt' hcell

/-- `inductive::reserved_recursor_names` keeps native authorization: interning the recursor names over
consistent name tables leaves an authorized name authorized over grown terms and rows. -/
def RecursorNamesAuthFrame : Prop :=
  ∀ (inp inp' : parse.Input) (names : Slice U32) (recnames : alloc.vec.Vec U32), NameTablesOK inp.env →
    inductive.reserved_recursor_names inp names = ok (recnames, inp') →
    ∀ (t t' : term.Terms) (rs rs' : U32 → Option env.Decl) (m : U32),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t inp.env synthetic.Context.LIVE rs →
      EnvOK t' inp'.env synthetic.Context.LIVE rs' →
      ArenaExtends t.scope.nodes t'.scope.nodes → ArenaExtends t.u.levels t'.u.levels →
      (∀ m d, rs m = some d → rs' m = some d) →
      NativeMatch t inp.env synthetic.Context.LIVE m →
      NativeMatch t' inp'.env synthetic.Context.LIVE m

/-- `inductive::reserved_recursor_names` keeps consistent name tables consistent and the known constants,
and interns names whose texts are not reserved. -/
theorem recursorNamesFrame_of (hRA : RecursorNamesAuthFrame) : RecursorNamesFrame := by
  intro inp inp' names recnames hnt h
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hntO, hknO, hxkO, hgoodO⟩ := reserved_recursor_names_loop_tables _ inp _ (recnames, inp') h1 hnt
  refine ⟨known_new_of_texts hknO _, hntO, fun rn hrn => hgoodO (fun r hr => by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hr) rn hrn, ?_⟩
  have hfull : inductive.reserved_recursor_names inp names = ok (recnames, inp') := by
    unfold inductive.reserved_recursor_names
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
    exact h1
  exact hRA inp inp' names recnames hnt hfull

#print axioms recursorNamesFrame_of

/-- The world of an engine over the environment with the recursor names interned extends the world of
the same engine over the environment before. -/
theorem recursor_names_world (hRN : RecursorNamesFrame) {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hnt : NameTablesOK inp.env) (h : inductive.reserved_recursor_names inp names = ok (recnames, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows) {en : nbe.Engine} (ht : en.t = inp.t)
    (hev : en.env = inp'.env) (hctx : en.context = synthetic.Context.LIVE) :
    WorldExtends (engineWorld { en with env := inp.env }) (engineWorld en) := by
  obtain ⟨-, -, hnx, hE'⟩ := reserved_recursor_names_ok h hE
  obtain ⟨-, -, -, hauth⟩ := hRN _ _ _ _ hnt h
  exact engineWorld_extends_grow (by rw [ht]; exact ArenaExtends.refl _) (by rw [ht]; exact ArenaExtends.refl _)
    hE.table (by rw [hev]; exact hE'.table) (fun _ _ h => h) hE.namesWF (by rw [hev]; exact hE'.namesWF)
    (by rw [hev]; exact hnx) rfl
    (fun n ha => by
      change NativeMatch en.t inp.env en.context n at ha
      rw [ht, hctx] at ha
      rw [ht, hev, hctx]
      exact hauth _ _ _ _ n hok hlw hE hE' (ArenaExtends.refl _) (ArenaExtends.refl _) (fun _ _ h => h) ha)

/-- The store invariant carries across the interning of the recursor names. -/
theorem StoreInvAt.recursor_names (hRN : RecursorNamesFrame) {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32} {kn : nbe.Known}
    (hnt : NameTablesOK inp.env) (h : inductive.reserved_recursor_names inp names = ok (recnames, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (hst : StoreInvAt inp.t inp.env kn inp.checks) :
    StoreInvAt inp.t inp'.env kn inp.checks := by
  intro en ht hev hctx hkn
  obtain ⟨G, hG⟩ := hst { en with env := inp.env } ht rfl hctx hkn
  obtain ⟨-, -, -, hE'⟩ := reserved_recursor_names_ok h hE
  exact ⟨G, (StoreInv.env_grow hG hE hE' (fun _ _ h => h)).mono_world
    (recursor_names_world hRN hnt h hok hlw hE ht hev hctx)⟩

/-- `builtins::validate` (`builtins.rs:68-137`) grows the term store, keeping its invariants: it checks a
reserved declaration's signature on a fresh checker over the terms. -/
def BuiltinsValidateFrame : Prop :=
  ∀ (t t' : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
    builtins.validate t ev ctx d = ok (r, t') →
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      ArenaExtends t.scope.nodes t'.scope.nodes ∧ ArenaExtends t.u.levels t'.u.levels

/-- The term store of an input grows, keeping its invariants. -/
def TermsGrow (t t' : term.Terms) : Prop :=
  StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      ArenaExtends t.scope.nodes t'.scope.nodes ∧ ArenaExtends t.u.levels t'.u.levels

theorem TermsGrow.refl (t : term.Terms) : TermsGrow t t := fun hok hlw hinst =>
  ⟨hok, hlw, hinst, ArenaExtends.refl _, ArenaExtends.refl _⟩

theorem TermsGrow.trans {a b c : term.Terms} (h1 : TermsGrow a b) (h2 : TermsGrow b c) : TermsGrow a c :=
  fun hok hlw hinst =>
    let ⟨hok1, hlw1, hinst1, hn1, hl1⟩ := h1 hok hlw hinst
    let ⟨hok2, hlw2, hinst2, hn2, hl2⟩ := h2 hok1 hlw1 hinst1
    ⟨hok2, hlw2, hinst2, hn1.trans hn2, hl1.trans hl2⟩

theorem ValidateChain.grow (hbv : BuiltinsValidateFrame) {t t' : term.Terms} (h : ValidateChain t t') :
    TermsGrow t t' := by
  induction h with
  | refl => exact TermsGrow.refl _
  | step hv _ ih => exact TermsGrow.trans (fun hok hlw hinst => hbv _ _ _ _ _ _ hv hok hlw hinst) ih

/-- `inductive::check_block` loop (`inductive.rs:595-597`): the used names gain the generated ones. -/
theorem check_block_loop_mem :
    ∀ (iter : core.slice.iter.Iter env.Decl)
      (used used' : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      inductive.check_block_loop iter used = ok used' →
      ∀ q, SetMem used' q ↔ SetMem used q ∨ q ∈ (sliceRest iter).map (·.name) := by
  partial_induct inductive.check_block_loop
  intro loop ih iter used used' h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    intro q; rw [hnil]; simp
  | some d =>
    simp only at h1
    have hcons : sliceRest iter = d :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    obtain ⟨⟨b, used1⟩, hins, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨-, -, hmem⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hins
    intro q
    rw [ih iter1 used1 used' h2 q, hmem q, hcons]
    simp only [List.map_cons, List.mem_cons]
    tauto

/-- The world of an engine over grown terms extends the world of the same engine over the terms before. -/
theorem terms_grow_world (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {t t' : term.Terms}
    {ev : env.Environment} (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels)
    (hE : EnvOK t ev synthetic.Context.LIVE rows) (hE' : EnvOK t' ev synthetic.Context.LIVE rows)
    (hxN : ArenaExtends t.scope.nodes t'.scope.nodes) (hxL : ArenaExtends t.u.levels t'.u.levels)
    {en : nbe.Engine} (ht : en.t = t') (hev : en.env = ev) (hctx : en.context = synthetic.Context.LIVE) :
    WorldExtends (engineWorld { en with t := t }) (engineWorld en) :=
  engineWorld_extends_grow (by rw [ht]; exact hxN) (by rw [ht]; exact hxL) (by rw [hev]; exact hE.table)
    (by rw [hev]; exact hE'.table) (fun _ _ h => h) (by rw [hev]; exact hE.namesWF) (by rw [hev]; exact hE'.namesWF)
    (ArenaExtends.refl _) rfl
    (fun n ha => by
      change NativeMatch t en.env en.context n at ha
      rw [ht, hev, hctx]
      rw [hev, hctx] at ha
      rw [hF t t' ev synthetic.Context.LIVE rows n hok hlw hE hxN hxL]
      exact ha)

theorem StoreInvAt.terms_grow (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {t t' : term.Terms}
    {ev : env.Environment} {kn : nbe.Known} {s : nbe.Store} (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels) (hE : EnvOK t ev synthetic.Context.LIVE rows)
    (hE' : EnvOK t' ev synthetic.Context.LIVE rows) (hxN : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hxL : ArenaExtends t.u.levels t'.u.levels) (h : StoreInvAt t ev kn s) : StoreInvAt t' ev kn s := by
  intro en ht hev hctx hkn
  obtain ⟨G, hG⟩ := h { en with t := t } rfl hev hctx hkn
  exact ⟨G, hG.mono_world (terms_grow_world hF hok hlw hE hE' hxN hxL ht hev hctx)⟩

/-- The recursor records a block supplies. -/
def suppliedRecs : inductive.BlockRecords → List inductive.Rec
  | .Generated => []
  | .Export recs => recs.val

/-- The tail of `inductive::check_block` (`inductive.rs:593-602`): the metadata rows replace the
formers' and `validate_all` revisits the names `used`. Once the input satisfies the environment
invariant over some rows, the metadata rows keep it, and every name of `used` has a row that is safe
when its text is reserved. -/
theorem block_tail_ok (hbv : BuiltinsValidateFrame) {inX input5 out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32} {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hinst : inductive.install_inductive_metadata inX (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = ok input5)
    (hval : inductive.validate_all input5 used = ok (.Ok (), out)) :
    ∀ R : U32 → Option env.Decl, StoreOK inX.t.u.levels inX.t.scope → LevelArenaWF inX.t.u.levels →
      InstOK inX.t → EnvOK inX.t inX.env synthetic.Context.LIVE R →
      res.val < arenaLen inX.t.u.levels → (∀ i ∈ inds.val, DeclFacts inX.t inX.env i.d) →
      ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
        out.checks = inX.checks ∧ out.env.names = inX.env.names ∧ out.env.name_map = inX.env.name_map ∧
        out.env.name_keys = inX.env.name_keys ∧ out.env.name_intern = inX.env.name_intern ∧
        (NameTablesOK inX.env → NameTablesOK out.env) ∧ StoreOK out.t.u.levels out.t.scope ∧
        LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
        ArenaExtends inX.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends inX.t.u.levels out.t.u.levels ∧
        EnvOK out.t out.env synthetic.Context.LIVE
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
        ∀ n, SetMem used n →
          ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
            = some d ∧ ∀ text, arenaCell out.env.names n.val = some text → text ∈ reservedTexts →
              d.unsafe_ = false ∧ d.«partial» = false := by
  intro R hokR hlwR hinstR hER hres' hfsR
  obtain ⟨hinp5, hn5, hm5, hk5, hi5, ds, hds, hE5⟩ := install_inductive_metadata_ok hinst hER hres'
    (fun i hi => hfsR i (by rw [vec_deref_val] at hi; exact hi))
  rw [vec_deref_val, vec_deref_val] at hds
  obtain ⟨hev6, hck6, hch6, hsafe6⟩ := validate_all_safe hval hE5.table hE5.namesWF
  have ht5 : input5.t = inX.t := by rw [hinp5]
  have hc5 : input5.checks = inX.checks := by rw [hinp5]
  obtain ⟨hok6, hlw6, hinst6, hxN6, hxL6⟩ :=
    hch6.grow hbv (by rw [ht5]; exact hokR) (by rw [ht5]; exact hlwR) (by rw [ht5]; exact hinstR)
  rw [ht5] at hxN6 hxL6
  have hE6 : EnvOK out.t out.env synthetic.Context.LIVE
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) := by
    rw [hev6]; exact hE5.grow hxN6 hlwR.mem hlw6.mem hxL6
  refine ⟨ds, hds, by rw [hck6, hc5], by rw [hev6, hn5], by rw [hev6, hm5], by rw [hev6, hk5],
    by rw [hev6, hi5], fun hnt => hnt.congr (by rw [hev6, hn5]) (by rw [hev6, hm5]) (by rw [hev6, hk5])
      (by rw [hev6, hi5]), hok6, hlw6, hinst6, hxN6, hxL6, hE6, fun n hmem => ?_⟩
  obtain ⟨d, hd, hs⟩ := hsafe6 n hmem
  exact ⟨d, hd, fun text hc ht => hs text (by rw [← hev6]; exact hc) ht⟩

#print axioms block_tail_ok

/-- `inductive::check_block` (`inductive.rs:559-602`), up to `generate_nested`, for generated or
supplied recursors. The block's types and supplied recursors are closed, its names distinct and
untaken, its metadata and constructor parameters uniform, and its recursor names fresh; the recursor
names are interned, keeping the environment invariant, the known constants, the store invariant and
the string fallback pin, and they are unreserved interned names. `generate_nested` runs on the input
with the recursor names. With generated recursors, the generated recursors' names join the names
`validate_all` revisits; with supplied ones, the block's flags match the computed ones and `verify_recs`
runs before the metadata rows. -/
theorem check_block_front (hRA : RecursorNamesAuthFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    {recursors : inductive.BlockRecords}
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = ok kn)
    (hstI : StoreInvAt input.t input.env kn input.checks) (hntI : NameTablesOK input.env)
    (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header recursors = ok (.Ok (), out)) :
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (i0 : inductive.Ind)
      (used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (∀ rc ∈ suppliedRecs recursors, TermClosed input.t rc.d.ty ∧
        ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, TermClosed input.t rule.rhs) ∧
      (blockNames inds.val ctors.val (suppliedRecs recursors)).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val (suppliedRecs recursors),
        env.Environment.taken input.env n = ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (arenaCell input.t.scope.nodes) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false)
            (inductive.literal_has_occ input.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = input.t ∧ input3.checks = input.checks ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK input.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = ok kn ∧ StoreInvAt input.t input3.env kn input.checks ∧
      inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) recursors = ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
      (∃ input1 : parse.Input, input1.t = input.t ∧ input1.env = input.env ∧ input1.checks = input.checks ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = ok (recnames, input3)) ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧
      (∀ q, SetMem used q ↔ q ∈ blockNames inds.val ctors.val (suppliedRecs recursors)) ∧
      (recursors = .Generated →
        ∃ (used1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (input5 : parse.Input),
          (∀ q, SetMem used1 q ↔ SetMem used q ∨ q ∈ decls.val.map (·.name)) ∧
          inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
            (alloc.vec.Vec.deref ils) = ok input5 ∧
          inductive.validate_all input5 used1 = ok (.Ok (), out)) ∧
      (∀ recs, recursors = .Export recs →
        (∀ i ∈ inds.val, i.recursive = recursive ∧ i.reflexive = reflexive) ∧
        ∃ input5 input6 : parse.Input,
          inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls)
            (alloc.vec.Vec.deref header.names) = ok (.Ok (), input5) ∧
          inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
            (alloc.vec.Vec.deref ils) = ok input6 ∧
          inductive.validate_all input6 used = ok (.Ok (), out)) ∧
      DepFields input3 input ∧
      ∃ (input1 : parse.Input) (s2 : Slice inductive.Ind) (s3 : Slice inductive.Ctor)
        (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
        inductive.check_block_literals input s2 s3 recursors = ok (r, input1) ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = ok (recnames, input3) := by
  have hRN := recursorNamesFrame_of hRA
  unfold inductive.check_block at h
  obtain ⟨r, hcl, h1⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h1)).1
  | Ok u0 =>
  cases u0
  try simp only at h1
  obtain ⟨⟨r1, input1⟩, hlit, h2⟩ := bind_eq_ok h1
  try simp only [Aeneas.Std.uncurry_apply_pair] at h2
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h2)).1
  | Ok u1 =>
  cases u1
  try simp only at h2
  obtain ⟨s4, hs4, h3⟩ := bind_eq_ok h2
  have hS4 : ∀ x, s4 = .inl x → x.1 = input1 ∧ x.2.1 = recursors ∧
      ∃ sl : Slice inductive.Rec, sl.val = suppliedRecs recursors ∧
        inductive.reserve_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) sl = ok (.Ok x.2.2) := by
    intro x hx
    subst hx
    cases recursors with
    | Generated =>
      obtain ⟨s7, hs7, hs5⟩ := bind_eq_ok hs4
      obtain ⟨r2, hres, hs6⟩ := bind_eq_ok hs5
      cases r2 with
      | Err _ => cases Result.ok_injective hs6
      | Ok u =>
        cases Result.ok_injective hs6
        simp only [lift] at hs7
        cases Result.ok_injective hs7
        exact ⟨rfl, rfl, _, rfl, hres⟩
    | Export recs =>
      obtain ⟨r2, hres, hs6⟩ := bind_eq_ok hs4
      cases r2 with
      | Err _ => cases Result.ok_injective hs6
      | Ok u =>
        cases Result.ok_injective hs6
        exact ⟨rfl, rfl, _, vec_deref_val recs, hres⟩
  have hS4e : ∀ p, s4 = .inr p → ∃ e, p.1 = .Err e := by
    intro p hp
    subst hp
    cases recursors with
    | Generated =>
      obtain ⟨_, -, hs5⟩ := bind_eq_ok hs4
      obtain ⟨r2, -, hs6⟩ := bind_eq_ok hs5
      cases r2 with
      | Err e => cases Result.ok_injective hs6; exact ⟨e, rfl⟩
      | Ok _ => cases Result.ok_injective hs6
    | Export recs =>
      obtain ⟨r2, -, hs6⟩ := bind_eq_ok hs4
      cases r2 with
      | Err e => cases Result.ok_injective hs6; exact ⟨e, rfl⟩
      | Ok _ => cases Result.ok_injective hs6
  cases s4 with
  | inr p =>
    obtain ⟨e, he⟩ := hS4e p rfl
    have hp := Result.ok_injective h3
    subst hp
    cases he
  | inl x =>
  obtain ⟨input2, recursors1, used⟩ := x
  obtain ⟨h21, h22, sl, hsl, hres⟩ := hS4 _ rfl
  simp only at h21 h22
  subst input2
  subst recursors1
  try simp only at h3
  obtain ⟨i, hi, h4⟩ := bind_eq_ok h3
  obtain ⟨r3, hmeta, h5⟩ := bind_eq_ok h4
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
  | Ok u3 =>
  cases u3
  try simp only at h5
  obtain ⟨r4, hcp, h6⟩ := bind_eq_ok h5
  cases r4 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h6)).1
  | Ok u4 =>
  cases u4
  try simp only at h6
  obtain ⟨r5, -, h7⟩ := bind_eq_ok h6
  cases r5 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h7)).1
  | Ok u5 =>
  cases u5
  try simp only at h7
  obtain ⟨⟨recnames, input3⟩, hrrn, h8⟩ := bind_eq_ok h7
  try simp only [Aeneas.Std.uncurry_apply_pair] at h8
  obtain ⟨r6, hcrn, h9⟩ := bind_eq_ok h8
  cases r6 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h9)).1
  | Ok u6 =>
  cases u6
  try simp only at h9
  obtain ⟨⟨r7, input4⟩, hgn, h10⟩ := bind_eq_ok h9
  try simp only [Aeneas.Std.uncurry_apply_pair] at h10
  cases r7 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h10)).1
  | Ok val =>
  obtain ⟨generated, recursive, reflexive, nested, result, index_levels⟩ := val
  try simp only at h10
  -- the block checks
  obtain ⟨hcI, hcC, hcR⟩ := check_block_closed_ok hokI hcl
  rw [vec_deref_val] at hcI hcC
  obtain ⟨he1, ht1, hc1, hd1⟩ := check_block_literals_input hlit
  obtain ⟨hnd, htk, hused⟩ := reserve_names_sound hres
  rw [hsl, vec_deref_val, vec_deref_val] at hnd htk hused
  rw [he1] at htk
  have hi0 : inds.val[0]? = some i := by simpa using vec_index hi
  have hmeta' := check_ind_metadata_sound hmeta
  rw [vec_deref_val, vec_deref_val, vec_deref_val] at hmeta'
  have hcp' := check_ctor_params_sound (by rw [ht1]; exact hokI.terms.nodesWF) hnp
    (fun c hc => by
      rw [vec_deref_val] at hc
      obtain ⟨raw, hr, -⟩ := hcC c hc
      exact ⟨raw, by rw [ht1]; exact hr⟩) hcp
  rw [vec_deref_val, vec_deref_val, vec_deref_val, vec_deref_val, ht1, he1] at hcp'
  -- the recursor names
  have hE1 : EnvOK input1.t input1.env synthetic.Context.LIVE rows := by rw [ht1, he1]; exact hEI
  have hnt1 : NameTablesOK input1.env := by rw [he1]; exact hntI
  obtain ⟨hlenR, hinp3, hnx3, hE3⟩ := reserved_recursor_names_ok hrrn hE1
  obtain ⟨hKR, hnt3, hrecR, -⟩ := hRN _ _ _ _ hnt1 hrrn
  have hcrn' := check_recursor_names_sound hcrn
  rw [vec_deref_val, vec_deref_val, vec_deref_val] at hcrn'
  have ht3 : input3.t = input.t := by rw [hinp3]; exact ht1
  have hc3 : input3.checks = input.checks := by rw [hinp3]; exact hc1
  have hK3 : nbe.Known.new input3.env synthetic.Context.LIVE = ok kn := by
    rw [hKR, he1]; exact hKI
  have hst3 : StoreInvAt input.t input3.env kn input.checks := by
    have := StoreInvAt.recursor_names hRN hnt1 hrrn (by rw [ht1]; exact hokI) (by rw [ht1]; exact hlwI) hE1
      (by rw [ht1, he1, hc1]; exact hstI)
    rw [ht1, hc1] at this
    exact this
  rw [vec_deref_val] at hlenR
  rw [he1] at hnx3
  rw [ht1] at hE3
  refine ⟨input3, recnames, input4, generated, recursive, reflexive, nested, result, index_levels, i, used,
    hi0, hcI, hcC, fun rc hrc => ?_, hnd, htk, hmeta', hcp', hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hst3, hgn,
    ⟨input1, ht1, he1, hc1, hrrn⟩, hnt3, hrecR, hused, fun hG => ?_, fun recs hE => ?_,
    by rw [hinp3]; exact hd1, input1, _, _, _, hlit, hrrn⟩
  · cases recursors with
    | Generated => cases hrc
    | Export rs =>
      obtain ⟨h1', h2'⟩ := hcR rs rfl rc hrc
      exact ⟨h1', h2'⟩
  · subst hG
    obtain ⟨iter, hiter, h11⟩ := bind_eq_ok h10
    obtain ⟨used1, hloop, h12⟩ := bind_eq_ok h11
    obtain ⟨input5, hinst, h13⟩ := bind_eq_ok h12
    obtain ⟨⟨r8, input6⟩, hval, h14⟩ := bind_eq_ok h13
    try simp only [Aeneas.Std.uncurry_apply_pair] at h14
    obtain ⟨r9, hme, h15⟩ := bind_eq_ok h14
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h15)
    have hval' : inductive.validate_all input5 used1 = ok (.Ok (), input6) := by
      cases r8 with
      | Err _ =>
        unfold core.result.Result.map_err at hme
        obtain ⟨_, _, hme⟩ := bind_eq_ok hme
        cases Result.ok_injective hme
      | Ok u8 => cases u8; exact hval
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter
    cases Result.ok_injective hiter
    have hu1 := check_block_loop_mem _ _ _ hloop
    exact ⟨used1, input5, fun q => by rw [hu1 q]; simp [sliceRest, alloc.vec.Vec.val], hinst, hval'⟩
  · subst hE
    obtain ⟨i1, hi1, h11⟩ := bind_eq_ok h10
    obtain ⟨⟨b, c'⟩, hany, h12⟩ := bind_eq_ok h11
    try simp only [Aeneas.Std.uncurry_apply_pair] at h12
    cases b with
    | true =>
      simp only [↓reduceIte] at h12
      unwind h12
      all_goals simp at h12
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h12
    have hflags : ∀ ind ∈ inds.val, ind.recursive = recursive ∧ ind.reflexive = reflexive := by
      unfold core.slice.Slice.iter at hi1
      cases Result.ok_injective hi1
      intro ind hind
      exact any_false (Q := fun i : inductive.Ind => i.recursive = recursive ∧ i.reflexive = reflexive)
        (p0 := (recursive, reflexive)) slice_pops
        (fun x b p' hx => by
          simp only [inductive.check_block.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool.call_mut] at hx
          try simp only [Aeneas.Std.uncurry_apply_pair] at hx
          split at hx
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
            exact ⟨rfl, fun hb => by cases hb⟩
          · rename_i hne
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
            exact ⟨rfl, fun hb => ⟨by simpa using hne, by simpa using hb⟩⟩) _ _ _ hany rfl ind
        (by simpa [sliceRest, vec_deref_val] using hind)
    obtain ⟨⟨r7, input5⟩, hvr, h13⟩ := bind_eq_ok h12
    try simp only [Aeneas.Std.uncurry_apply_pair] at h13
    obtain ⟨r8, hme, h14⟩ := bind_eq_ok h13
    cases r8 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h14)).1
    | Ok u8 =>
    cases u8
    try simp only at h14
    have hvr' : inductive.verify_recs input4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref generated)
        (alloc.vec.Vec.deref header.names) = ok (.Ok (), input5) := by
      cases r7 with
      | Err _ =>
        unfold core.result.Result.map_err at hme
        obtain ⟨_, _, hme⟩ := bind_eq_ok hme
        cases Result.ok_injective hme
      | Ok u7 => cases u7; exact hvr
    obtain ⟨input6, hinst, h15⟩ := bind_eq_ok h14
    obtain ⟨⟨r9, input7⟩, hval, h16⟩ := bind_eq_ok h15
    try simp only [Aeneas.Std.uncurry_apply_pair] at h16
    obtain ⟨r10, hme2, h17⟩ := bind_eq_ok h16
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h17)
    have hval' : inductive.validate_all input6 used = ok (.Ok (), input7) := by
      cases r9 with
      | Err _ =>
        unfold core.result.Result.map_err at hme2
        obtain ⟨_, _, hme2⟩ := bind_eq_ok hme2
        cases Result.ok_injective hme2
      | Ok u9 => cases u9; exact hval
    exact ⟨hflags, input5, input6, hvr', hinst, hval'⟩

#print axioms check_block_front

/-- `check_block_front` for generated recursors, with the metadata rows and `validate_all` read off. -/
theorem check_block_front_generated (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = ok kn)
    (hstI : StoreInvAt input.t input.env kn input.checks) (hntI : NameTablesOK input.env)
    (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header .Generated = ok (.Ok (), out)) :
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (blockNames inds.val ctors.val []).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val [], env.Environment.taken input.env n = ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (arenaCell input.t.scope.nodes) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false)
            (inductive.literal_has_occ input.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = input.t ∧ input3.checks = input.checks ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK input.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = ok kn ∧ StoreInvAt input.t input3.env kn input.checks ∧
      inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) .Generated = ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
      (∃ input1 : parse.Input, input1.t = input.t ∧ input1.env = input.env ∧ input1.checks = input.checks ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = ok (recnames, input3)) ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧ DepFields input3 input ∧
      (∃ (used1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (input5 : parse.Input),
        inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
          (alloc.vec.Vec.deref ils) = ok input5 ∧
        inductive.validate_all input5 used1 = ok (.Ok (), out)) ∧
      (∀ R : U32 → Option env.Decl, StoreOK out4.t.u.levels out4.t.scope → LevelArenaWF out4.t.u.levels →
        InstOK out4.t → EnvOK out4.t out4.env synthetic.Context.LIVE R →
        res.val < arenaLen out4.t.u.levels → (∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) →
        ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
          out.checks = out4.checks ∧ out.env.names = out4.env.names ∧ out.env.name_map = out4.env.name_map ∧
          out.env.name_keys = out4.env.name_keys ∧ out.env.name_intern = out4.env.name_intern ∧
          (NameTablesOK out4.env → NameTablesOK out.env) ∧ StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
          ArenaExtends out4.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends out4.t.u.levels out.t.u.levels ∧
          EnvOK out.t out.env synthetic.Context.LIVE
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
          ∀ n, n ∈ blockNames inds.val ctors.val [] ∨ n ∈ decls.val.map (·.name) →
            ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
              = some d ∧ ∀ text, arenaCell out.env.names n.val = some text → text ∈ reservedTexts →
                d.unsafe_ = false ∧ d.«partial» = false) := by
  obtain ⟨input3, recnames, out4, decls, recursive, reflexive, nested, res, ils, i0, used, hi0, hcI, hcC, -, hnd, htk,
    hmeta', hcp', hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hst3, hgn, hrrn, hnt3, hrecR, hused, hG, -, hd3, -⟩ :=
    check_block_front hRA hokI hlwI hEI hKI hstI hntI hnp h
  obtain ⟨used1, input5, hu1, hinst, hval⟩ := hG rfl
  refine ⟨input3, recnames, out4, decls, recursive, reflexive, nested, res, ils, i0, hi0, hcI, hcC, hnd, htk,
    hmeta', hcp', hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hst3, hgn, hrrn, hnt3, hrecR, hd3,
    ⟨used1, input5, hinst, hval⟩, fun R hokR hlwR hinstR hER hres' hfsR => ?_⟩
  obtain ⟨ds, hds, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hsafe⟩ :=
    block_tail_ok hbv hinst hval R hokR hlwR hinstR hER hres' hfsR
  exact ⟨ds, hds, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun n hn => hsafe n
    ((hu1 n).mpr (hn.imp (fun hn => (hused n).mpr hn) id))⟩

#print axioms check_block_front_generated

/-- `inductive::check_block` (`inductive.rs:559-602`) on a block of generated recursors. The block's
types are closed, its names distinct and untaken, its metadata and constructor parameters uniform, and
its recursor names fresh; the recursor names are interned, keeping the environment invariant, the known
constants and the store invariant. When the nested pass finds no nested occurrence, the block is
`generate_inner`'s run on the input the pass leaves, which satisfies the invariants `generate_inner_ok`
reads; and once that run's output satisfies the environment invariant over some rows, the metadata rows
replacing the formers' keep it. -/
theorem check_block_generated_ok (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels)
    (hinstI : InstOK input.t) (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = ok kn)
    (hstI : StoreInvAt input.t input.env kn input.checks) (hntI : NameTablesOK input.env)
    (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header .Generated = ok (.Ok (), out)) :
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (inp2 out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (blockNames inds.val ctors.val []).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val [], env.Environment.taken input.env n = ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (arenaCell input.t.scope.nodes) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false)
            (inductive.literal_has_occ input.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = input.t ∧ input3.checks = input.checks ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK input.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = ok kn ∧ StoreInvAt input.t input3.env kn input.checks ∧
      (nst1.mapping.val = [] → nested = 0#usize ∧
        inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) = ok (.Ok (decls, recursive, reflexive, res, ils), out4) ∧
        inp2.env = input3.env ∧ ArenaExtends input.t.scope.nodes inp2.t.scope.nodes ∧
        ArenaExtends input.t.u.levels inp2.t.u.levels ∧
        StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
        EnvOK inp2.t inp2.env synthetic.Context.LIVE rows ∧
        nbe.Known.new inp2.env synthetic.Context.LIVE = ok kn ∧ StoreInvAt inp2.t inp2.env kn inp2.checks ∧
        NameTablesOK inp2.env ∧
        ∀ rn ∈ recnames.val, rn.val < arenaLen inp2.env.names ∧
          ∀ text, arenaCell inp2.env.names rn.val = some text → text ∉ reservedTexts) ∧
      (∀ R : U32 → Option env.Decl, StoreOK out4.t.u.levels out4.t.scope → LevelArenaWF out4.t.u.levels →
        InstOK out4.t → EnvOK out4.t out4.env synthetic.Context.LIVE R →
        res.val < arenaLen out4.t.u.levels → (∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) →
        ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
          out.checks = out4.checks ∧ out.env.names = out4.env.names ∧ out.env.name_map = out4.env.name_map ∧
          out.env.name_keys = out4.env.name_keys ∧ out.env.name_intern = out4.env.name_intern ∧
          (NameTablesOK out4.env → NameTablesOK out.env) ∧ StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
          ArenaExtends out4.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends out4.t.u.levels out.t.u.levels ∧
          EnvOK out.t out.env synthetic.Context.LIVE
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
          ∀ n, n ∈ blockNames inds.val ctors.val [] ∨ n ∈ decls.val.map (·.name) →
            ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
              = some d ∧ ∀ text, arenaCell out.env.names n.val = some text → text ∈ reservedTexts →
                d.unsafe_ = false ∧ d.«partial» = false) := by
  obtain ⟨input3, recnames, input4, generated, recursive, reflexive, nested, result, index_levels, i,
    hi0, hcI, hcC, hnd, htk, hmeta', hcp', hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hst3, hgn, -, hnt3, hrecR, -, -,
    htail⟩ := check_block_front_generated hRA hbv hokI hlwI hEI hKI hstI hntI hnp h
  obtain ⟨nst, nst1, inp1', inp2, hnew, hrc, hflat⟩ := generate_nested_flat hgn
  refine ⟨input3, recnames, nst1, inp2, input4, generated, recursive, reflexive, nested, result, index_levels, i,
    hi0, hcI, hcC, hnd, htk, hmeta', hcp', hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hst3, fun hmap => ?_, htail⟩
  obtain ⟨hnn, hgi⟩ := hflat hmap
  obtain ⟨hinp2, hxN2, hxL2, hok2, hlw2, hinst2, hst2⟩ :=
    hNP rows input3 inp1' inp2 _ _ nst nst1 kn (by rw [ht3]; exact hokI) (by rw [ht3]; exact hlwI)
      (by rw [ht3]; exact hinstI) (by rw [ht3]; exact hE3) hK3 (by rw [ht3, hc3]; exact hst3)
      hnew hrc hmap
  have hev2 : inp2.env = input3.env := by rw [hinp2]
  rw [ht3] at hxN2 hxL2
  exact ⟨hnn, hgi, hev2, hxN2, hxL2, hok2, hlw2, hinst2,
    by rw [hev2]; exact hE3.grow hxN2 hlwI.mem hlw2.mem hxL2, by rw [hev2]; exact hK3, by rw [hev2]; exact hst2,
    by rw [hev2]; exact hnt3, by rw [hev2]; exact hrecR⟩

#print axioms check_block_generated_ok

end Layered.Check
