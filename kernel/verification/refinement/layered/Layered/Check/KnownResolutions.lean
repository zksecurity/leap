import Layered.Check.SpellingSearch
import Layered.Check.Iter

/-! # Resolution of the builtin names in a live or captured checking context -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem synthetic_resolve_eq_context_new_call_framing {ev : env.Environment}
    {gen : U64} {names : Array (Option U32) spellingSlotCount} {k0 : nbe.Known} {text : Str}
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} :
    synthetic.resolve ev { generation := gen, names := names, known := k0, live := false, «opaque» := mask } text =
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call names text := by
  unfold synthetic.resolve
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1

private theorem resolved_calls {T : Type} (f : core.ops.function.Fn T Str (Option U32))
    {x : T} {k : nbe.Known} (h : nbe.Known.resolved f x = Result.ok k) :
    List.Forall₂ (fun text o => f.call x text = Result.ok o) (knownTexts.map toStr) (knownOptions k) := by
  unfold nbe.Known.resolved at h
  iterate 20 obtain ⟨_, hcall, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp only [knownTexts, List.map_cons, List.map_nil, knownOptions, nbe.EAGER_REDUCE_NAME] at *
  iterate 20 refine List.Forall₂.cons (by assumption) ?_
  exact .nil

private theorem call_at {R : Str → Option U32 → Prop} {xs ys} (calls : List.Forall₂ R xs ys)
    {i : Nat} {text o} (ht : xs[i]? = some text) (ho : ys[i]? = some o) : R text o := by
  induction calls generalizing i with
  | nil => simp at ht
  | cons h _ ih =>
    cases i with
    | zero => simp_all
    | succ i => exact ih ht ho

/-- A captured key records all twenty resolutions in the constructed context. -/
theorem knownResolutions_of_context_new {ev : env.Environment} {gen names ctx}
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hc : synthetic.Context.new gen names mask = Result.ok ctx) : KnownResolutions ev ctx ctx.known := by
  unfold synthetic.Context.new at hc
  obtain ⟨k, hk, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  intro i text o ht ho
  rw [synthetic_resolve_eq_context_new_call_framing]
  exact call_at (resolved_calls _ hk) ht ho


/-- A query resolves its live key in the input returned by its flush and guard. -/
theorem knownResolutions_of_live_known {inp : parse.Input} {k : nbe.Known}
    (hk : parse.Input.live_known inp = Result.ok k) : KnownResolutions inp.env synthetic.Context.LIVE k := by
  simp only [parse.Input.live_known, nbe.Known.new, synthetic.known, synthetic.Context.LIVE, ↓reduceIte] at hk
  intro i text o ht ho
  obtain ⟨idx, hi, _⟩ := synthetic_position_total_framing text
  unfold synthetic.resolve
  rw [hi, bind_ok]
  simp only [synthetic.Context.LIVE, ↓reduceIte]
  exact call_at (resolved_calls _ hk) ht ho

/-- Reading the context returns the input's current context. -/
theorem input_context_eq {inp : parse.Input} {ctx : alloc.sync.Arc synthetic.Context}
    (h : parse.views.Input.context inp = Result.ok ctx) : ctx = inp.context := by
  unfold parse.views.Input.context at h
  exact (Result.ok_injective h).symm

private theorem u64_checked_add_expect {a b z : U64} {m : Str}
    (h : core.option.Option.expect (U64.checked_add a b) m = Result.ok z) : z.val = a.val + b.val := by
  have hadd := U64.checked_add_bv_spec a b
  cases hca : U64.checked_add a b with
  | none => rw [hca] at h; simp [core.option.Option.expect] at h
  | some z' =>
    rw [hca] at h hadd
    simp [core.option.Option.expect] at h
    subst h
    exact hadd.2.1

private theorem context_new_generation {gen : U64} {names : Array (Option U32) 31#usize}
    {c : synthetic.Context} {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hc : synthetic.Context.new gen names mask = Result.ok c) : c.generation = gen := by
  unfold synthetic.Context.new at hc
  obtain ⟨_, _, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  rfl

theorem clone_opaque_mask (mask : Option (alloc.sync.Arc synthetic.OpaqueMask)) :
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArc synthetic.OpaqueMask) mask =
      Result.ok mask := by
  cases mask <;> simp [core.option.Option.Insts.CoreCloneClone.clone, alloc.sync.Arc.clone]

theorem refreshed_mask_eq (ctx : synthetic.Context) (force : Bool)
    (mask : Option (alloc.sync.Arc synthetic.OpaqueMask)) :
    synthetic.Context.refreshed_mask ctx force mask = .ok (if force then mask else ctx.«opaque») := by
  cases force <;> simp only [synthetic.Context.refreshed_mask, clone_opaque_mask, Bool.false_eq_true, ↓reduceIte]

/-- Direct queries and quotient checks use live names and the entered module's visibility. -/
def liveContext (mask : Option (alloc.sync.Arc synthetic.OpaqueMask)) : synthetic.Context :=
  { synthetic.Context.LIVE with «opaque» := mask }

theorem input_live_context (s : parse.Input) :
    parse.views.Input.live_context s = .ok (liveContext s.views.current_opaque) := by
  unfold parse.views.Input.live_context
  rw [clone_opaque_mask, bind_ok]
  unfold liveContext synthetic.Context.LIVE
  rfl

/-- A context refresh that constructs a context does so at the incremented generation, above the earlier
counter, and the new context's resolutions follow from the constructor. -/
private theorem refresh_context_fresh {inp out : parse.Input} {names : Array (Option U32) 31#usize}
    {i1 : U64} {c : synthetic.Context}
    (hi1 : core.option.Option.expect (U64.checked_add inp.generations 1#u64)
      (toStr "spelling context generation overflow") = Result.ok i1)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hc : synthetic.Context.new i1 names mask = Result.ok c)
    (hout : out = { inp with context := alloc.sync.Arc.new c, generations := i1 }) :
    out = { inp with context := out.context, generations := out.generations } ∧
    (KnownResolutions inp.env inp.context inp.context.known →
      KnownResolutions out.env out.context out.context.known) ∧
    inp.generations.val ≤ out.generations.val ∧
    inp.generations.val < out.context.generation.val := by
  subst hout
  have hv := u64_checked_add_expect hi1
  have hg := context_new_generation hc
  have : (1#u64 : U64).val = 1 := rfl
  refine ⟨rfl, fun _ => knownResolutions_of_context_new hc, ?_, ?_⟩
  · change inp.generations.val ≤ i1.val
    omega
  · change inp.generations.val < c.generation.val
    rw [hg]
    omega

/-- A context refresh changes only the context and the generation counter. It either keeps the
context or constructs one at the incremented generation, whose twenty resolutions follow from the
constructor. -/
theorem refresh_context_progress {inp out : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context inp force = Result.ok out) :
    out = { inp with context := out.context, generations := out.generations } ∧
    (KnownResolutions inp.env inp.context inp.context.known →
      KnownResolutions out.env out.context out.context.known) ∧
    inp.generations.val ≤ out.generations.val ∧
    (out.context = inp.context ∨ inp.generations.val < out.context.generation.val) := by
  unfold parse.views.Input.refresh_context at h
  simp only [lift, bind_ok, refreshed_mask_eq] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  obtain ⟨names1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    obtain ⟨fields, key, le, lt⟩ := refresh_context_fresh hi1 hc (Result.ok_injective h).symm
    exact ⟨fields, key, le, .inr lt⟩
  · obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      exact ⟨rfl, id, le_refl _, .inl rfl⟩
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      obtain ⟨fields, key, le, lt⟩ := refresh_context_fresh hi1 hc (Result.ok_injective h).symm
      exact ⟨fields, key, le, .inr lt⟩

/-- A forced context refresh (`refresh_context(true)`, as rollback and mask changes call it) always builds a
context at a generation above the earlier counter. -/
theorem refresh_context_forced {inp out : parse.Input}
    (h : parse.views.Input.refresh_context inp true = Result.ok out) :
    inp.generations.val < out.context.generation.val := by
  unfold parse.views.Input.refresh_context at h
  simp only [lift, bind_ok, refreshed_mask_eq] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  obtain ⟨names1, -, h⟩ := bind_eq_ok h
  simp only [↓reduceIte] at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  exact (refresh_context_fresh hi1 hc (Result.ok_injective h).symm).2.2.2



theorem KnownResolutions.knownOK {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    (h : KnownResolutions ev ctx kn) : KnownOK ev ctx kn := by
  intro o s mem
  simp only [knownSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h 0 _ _ rfl rfl
  · exact h 1 _ _ rfl rfl
  · exact h 2 _ _ rfl rfl
  · exact h 3 _ _ rfl rfl
  · exact h 4 _ _ rfl rfl
  · exact h 5 _ _ rfl rfl
  · exact h 6 _ _ rfl rfl
  · exact h 7 _ _ rfl rfl
  · exact h 8 _ _ rfl rfl
  · exact h 9 _ _ rfl rfl
  · exact h 10 _ _ rfl rfl
  · exact h 11 _ _ rfl rfl
  · exact h 14 _ _ rfl rfl
  · exact h 15 _ _ rfl rfl
  · exact h 16 _ _ rfl rfl
  · exact h 17 _ _ rfl rfl
  · exact h 18 _ _ rfl rfl
  · exact h 19 _ _ rfl rfl

/-- An accepted `Input::insert_decl` is an accepted `Environment::insert` of the same row: both wrap the row in an `Arc`
and call `insert_arc`, and the refresh after a spelling does not change the environment. Route: unfold both sides to
`insert_arc`; `refresh_context_progress` for the spelling branch's record. -/
theorem insert_decl_env {inp out : parse.Input} {d : env.Decl}
    (h : parse.Input.insert_decl inp d = Result.ok (.Ok (), out)) :
    env.Environment.insert inp.env d = Result.ok (.Ok (), out.env) := by
  unfold parse.Input.insert_decl at h
  unfold env.Environment.insert
  simp only [lift, bind_ok] at h ⊢
  unfold parse.Input.insert_decl_arc at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨⟨r, e⟩, hins, h⟩ := bind_eq_ok h
  rw [hins]
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b
    · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
    · simp only [↓reduceIte] at h
      obtain ⟨self1, hr, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).2
      obtain ⟨hrec, -⟩ := refresh_context_progress hr
      rw [hrec]

private theorem byte_checks_all {xs : List Bool} {r : core.array.iter.IntoIter Bool 12#usize}
    (h : core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all
      nbe.string_schema.byte_shape.closure_16.Insts.CoreOpsFunctionFnMutTupleBoolBool ⟨xs⟩ () =
        Result.ok (true, r)) (mem : false ∈ xs) : False := by
  obtain ⟨p, q, eq⟩ := all_mem xs () r h false mem
  change Result.ok (false, p) = Result.ok (true, q) at eq
  cases (Prod.mk.inj (Result.ok_injective eq)).1

private theorem byte_safe_present {ev : env.Environment} {n : Option U32} {d : env.Decl}
    (h : nbe.string_schema.safe ev n = Result.ok (some d)) : n.isSome = true := by
  unfold nbe.string_schema.safe at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases n
  · cases Result.ok_injective h
  · rfl

private theorem byte_ctor_eq {x y : Option U32}
    (eq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 x y = Result.ok true) :
    x = y := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at eq
  cases x <;> cases y <;> simp at eq ⊢
  exact eq

private def SafeRead (ev : env.Environment) (slot : Option U32) : Prop :=
  ∃ d, nbe.string_schema.safe ev slot = Result.ok (some d)

private theorem byte_shape_reads {t : term.Terms} {ev : env.Environment} {k : nbe.Known}
    (h : nbe.string_schema.byte_array t ev k = Result.ok true) :
    (∀ slot ∈ [k.nat, k.nat_zero, k.nat_succ, k.list, k.list_nil, k.list_cons,
       k.uint8, k.uint8_of_nat, k.array, k.array_mk, k.byte_array], SafeRead ev slot) ∧
    ∃ d ctor, nbe.string_schema.structure ev d 1#usize = Result.ok (some ctor) ∧
      some ctor.name = k.byte_array_mk := by
  unfold nbe.string_schema.byte_array at h
  obtain ⟨o, shape, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h
  | some _ =>
    unfold nbe.string_schema.byte_shape at shape
    obtain ⟨o, h0, shape⟩ := bind_eq_ok shape
    rcases o with _ | d0 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, h1, shape⟩ := bind_eq_ok shape
    rcases o with _ | d1 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, h2, shape⟩ := bind_eq_ok shape
    rcases o with _ | d2 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, h3, shape⟩ := bind_eq_ok shape
    rcases o with _ | d3 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, h4, shape⟩ := bind_eq_ok shape
    rcases o with _ | d4 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, h5, shape⟩ := bind_eq_ok shape
    rcases o with _ | d5 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, h6, shape⟩ := bind_eq_ok shape
    rcases o with _ | d6 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, h7, shape⟩ := bind_eq_ok shape
    rcases o with _ | d7 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, h8, shape⟩ := bind_eq_ok shape
    rcases o with _ | d8 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, h9, shape⟩ := bind_eq_ok shape
    rcases o with _ | d9 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, h10, shape⟩ := bind_eq_ok shape
    rcases o with _ | d10 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, read, shape⟩ := bind_eq_ok shape
    rcases o with _ | ctor <;> [cases Result.ok_injective shape; skip]
    constructor
    · intro slot mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, h0⟩
      · exact ⟨_, h1⟩
      · exact ⟨_, h2⟩
      · exact ⟨_, h3⟩
      · exact ⟨_, h4⟩
      · exact ⟨_, h5⟩
      · exact ⟨_, h6⟩
      · exact ⟨_, h7⟩
      · exact ⟨_, h8⟩
      · exact ⟨_, h9⟩
      · exact ⟨_, h10⟩
    refine ⟨_, _, read, ?_⟩
    iterate 9 obtain ⟨_, _, shape⟩ := bind_eq_ok shape
    obtain ⟨same, eq, shape⟩ := bind_eq_ok shape
    cases same with
    | true => exact byte_ctor_eq eq
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at shape
      iterate 10 obtain ⟨_, _, shape⟩ := bind_eq_ok shape
      obtain ⟨iter, make, shape⟩ := bind_eq_ok shape
      obtain ⟨⟨b, rest⟩, check, final⟩ := bind_eq_ok shape
      cases b
      · cases Result.ok_injective final
      · unfold Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at make
        cases Result.ok_injective make
        exact (byte_checks_all check (by simp [Array.make])).elim

/-- All six byte-specific names resolve when the canonical schema succeeds. -/
theorem byte_names_present {t : term.Terms} {ev : env.Environment} {k : nbe.Known}
    (h : nbe.string_schema.byte_array t ev k = Result.ok true) :
    k.array.isSome = true ∧ k.array_mk.isSome = true ∧ k.byte_array.isSome = true ∧
    k.byte_array_mk.isSome = true ∧ k.uint8.isSome = true ∧ k.uint8_of_nat.isSome = true := by
  obtain ⟨reads, _, ctor, _, key⟩ := byte_shape_reads h
  have present {slot : Option U32} (read : SafeRead ev slot) : slot.isSome = true := by
    obtain ⟨_, call⟩ := read
    exact byte_safe_present call
  exact ⟨present (reads _ (by simp)), present (reads _ (by simp)), present (reads _ (by simp)),
    by rw [← key]; rfl, present (reads _ (by simp)), present (reads _ (by simp))⟩

open Leap.EndStatement in
private theorem safe_slot {ev : env.Environment} {slot : Option U32} {d : env.Decl}
    (h : nbe.string_schema.safe ev slot = Result.ok (some d)) :
    ∃ n, slot = some n ∧ lookupDeclInMap ev.decls n = Result.ok (some d) ∧
      d.unsafe_ = false ∧ d.«partial» = false := by
  unfold nbe.string_schema.safe at h
  simp only [env.Environment.impl.decls, bind_ok] at h
  cases slot with
  | none => cases Result.ok_injective h
  | some n =>
    obtain ⟨row, found, h⟩ := bind_eq_ok h
    cases row with
    | none => cases Result.ok_injective h
    | some row =>
      simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.as_ref, bind_ok] at h
      cases hu : row.unsafe_ <;> cases hp : row.«partial» <;>
        simp [hu, hp, core.bool.Bool.then_some] at h
      subst d
      exact ⟨n, rfl, found, hu, hp⟩

private theorem structure_read {ev : env.Environment} {d ctor : env.Decl}
    (read : nbe.string_schema.structure ev d 1#usize = Result.ok (some ctor)) :
    ∃ n, nbe.string_schema.safe ev (some n) = Result.ok (some ctor) := by
  unfold nbe.string_schema.structure at read
  unwind read
  all_goals
    simp [core.bool.Bool.then_some] at read
  obtain ⟨_, rfl⟩ := read
  exact ⟨_, by assumption⟩

open Leap.EndStatement in
theorem byteSchema_supported_safe {t : term.Terms} {ev : env.Environment} {kn : nbe.Known}
    (named : ∀ n d, lookupDeclInMap ev.decls n = Result.ok (some d) → d.name = n)
    (hs : nbe.string_schema.byte_array t ev kn = Result.ok true) :
    ∀ slot ∈ [kn.list, kn.list_nil, kn.list_cons, kn.nat, kn.nat_zero, kn.nat_succ,
              kn.byte_array, kn.byte_array_mk, kn.array, kn.array_mk, kn.uint8, kn.uint8_of_nat],
      ∃ h d, slot = some h ∧ lookupDeclInMap ev.decls h = Result.ok (some d) ∧
        d.unsafe_ = false ∧ d.«partial» = false := by
  obtain ⟨reads, _, ctor, ctorRead, key⟩ := byte_shape_reads hs
  obtain ⟨n, read⟩ := structure_read ctorRead
  obtain ⟨h, rfl', decl, _, _⟩ := safe_slot read
  have ctorName := named h ctor decl
  have byteCtor : SafeRead ev kn.byte_array_mk := by
    rw [← key, ctorName, ← Option.some.inj rfl']
    exact ⟨ctor, read⟩
  intro slot mem
  suffices SafeRead ev slot by
    obtain ⟨d, call⟩ := this
    obtain ⟨n, good⟩ := safe_slot call
    exact ⟨n, d, good⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact byteCtor | exact reads _ (by simp)

open Leap.EndStatement in
theorem strSchema_supported_safe {t : term.Terms} {ev : env.Environment} {kn : nbe.Known}
    (named : ∀ n d, lookupDeclInMap ev.decls n = Result.ok (some d) → d.name = n)
    (hs : nbe.string_schema.supported t ev kn = Result.ok true) :
    ∀ slot ∈ [kn.string, kn.string_of_list, kn.char_, kn.char_of_nat, kn.list, kn.list_nil,
              kn.list_cons, kn.nat, kn.nat_zero, kn.nat_succ, kn.byte_array, kn.byte_array_mk,
              kn.array, kn.array_mk, kn.uint8, kn.uint8_of_nat],
      ∃ h d, slot = some h ∧ lookupDeclInMap ev.decls h = Result.ok (some d) ∧
        d.unsafe_ = false ∧ d.«partial» = false := by
  unfold nbe.string_schema.supported at hs
  obtain ⟨o, shape, hs⟩ := bind_eq_ok hs
  cases o with
  | none => cases Result.ok_injective hs
  | some _ =>
    change nbe.string_schema.byte_array t ev kn = Result.ok true at hs
    have byteSafe := byteSchema_supported_safe named hs
    unfold nbe.string_schema.string_shape at shape
    obtain ⟨o, str, shape⟩ := bind_eq_ok shape
    rcases o with _ | d0 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, _, shape⟩ := bind_eq_ok shape
    rcases o with _ | d1 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, char, shape⟩ := bind_eq_ok shape
    rcases o with _ | d2 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, ofNat, shape⟩ := bind_eq_ok shape
    rcases o with _ | d3 <;> [cases Result.ok_injective shape; skip]
    obtain ⟨o, ofList, shape⟩ := bind_eq_ok shape
    rcases o with _ | d4 <;> [cases Result.ok_injective shape; skip]
    intro slot mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨n, good⟩ := safe_slot str
      exact ⟨n, _, good⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨n, good⟩ := safe_slot ofList
      exact ⟨n, _, good⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨n, good⟩ := safe_slot char
      exact ⟨n, _, good⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨n, good⟩ := safe_slot ofNat
      exact ⟨n, _, good⟩
    exact byteSafe _ mem

/-- The canonical string package requires the byte-array spellings beyond the string core. -/
theorem string_byte_slots {input : parse.Input} {k : nbe.Known}
    (calls : nbe.Known.resolved
      parse.Input.string_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32 input = Result.ok k)
    (accepted : nbe.canonical_string_package input.t input.env k = Result.ok true) :
    ∀ text ∈ [toStr "ByteArray", toStr "ByteArray.mk", toStr "Array", toStr "Array.mk",
      toStr "UInt8", toStr "UInt8.ofNat"], ∃ n, parse.views.Input.spelling input text = Result.ok (some n) := by
  unfold nbe.canonical_string_package nbe.string_schema.supported at accepted
  obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
  dsimp only at accepted
  split at accepted
  · obtain ⟨a, am, b, bm, u, un⟩ := byte_names_present accepted
    have present {text : Str} {slot : Option U32}
        (hc : parse.views.Input.spelling input text = Result.ok slot)
        (hp : slot.isSome = true) : ∃ n, parse.views.Input.spelling input text = Result.ok (some n) := by
      cases slot with
      | none => cases hp
      | some n => exact ⟨n, hc⟩
    unfold nbe.Known.resolved at calls
    obtain ⟨_, ca, calls⟩ := bind_eq_ok calls
    obtain ⟨_, cam, calls⟩ := bind_eq_ok calls
    obtain ⟨_, cb, calls⟩ := bind_eq_ok calls
    obtain ⟨_, cbm, calls⟩ := bind_eq_ok calls
    obtain ⟨_, cu, calls⟩ := bind_eq_ok calls
    obtain ⟨_, cun, calls⟩ := bind_eq_ok calls
    iterate 14 obtain ⟨_, _, calls⟩ := bind_eq_ok calls
    cases Result.ok_injective calls
    intro text mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact present cb b
    · exact present cbm bm
    · exact present ca a
    · exact present cam am
    · exact present cu u
    · exact present cun un
  · cases Result.ok_injective accepted

end Layered.Check
