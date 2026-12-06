import Layered.Check.RecursorDeclarations
import Layered.Check.EnvOps

/-!
# Generating a Block (`inductive.rs`: `generate_inner`)

The phases of `generate_inner` on a block without nested occurrences: the type formers and the
constructors' parameter domains are checked, the formers and the constructors are declared, the
recursors are generated and declared, and their computation rules installed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

/-! ### `check_ctor_param_domains` -/

include hF in
/-- The closure of `inductive.rs:check_ctor_param_domains`: below `np` binders it returns the next
parameter after typing the binder's domain and converting it with the parameter's type; at `np` it
stops the walk. -/
theorem param_domains_closure_ok {G : Ghost} {Δ : Ctx} {np : Usize} {params : Slice U32} {c0 : inductive.Ctor}
    {ck ck' : check.Checker} {count : Usize} {a b : U32} {o : Option U32} {s' : inductive.check_ctor_param_domains.closure}
    (h : inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      (np, params, c0) (ck, count, a, b) = ok (.Ok o, ck', s'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) :
    s' = (np, params, c0) ∧ ck'.gadgets = ck.gadgets ∧ ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧
      (count = np → o = none) ∧ (count ≠ np → ∃ p, params.val[count.val]? = some p ∧ o = some p) := by
  unfold inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at h
  change (if count = np then _ else _) = _ at h
  split at h
  · rename_i heq
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨rfl, rfl, G, QuotePost.refl hinv ho, fun _ => rfl, fun hne => absurd heq hne⟩
  · rename_i hne
    obtain ⟨p, hp, h⟩ := bind_eq_ok h
    obtain ⟨pt, hpt, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr x =>
      simp only at h
      cases Result.ok_injective h
      split at hs1
      · obtain ⟨⟨r0, ckI⟩, -, hs1⟩ := bind_eq_ok hs1
        cases r0 with
        | Ok _ => cases Result.ok_injective hs1
        | Err _ => cases Result.ok_injective hs1
      · cases Result.ok_injective hs1
    | inl ckB =>
      have hq0 : ∃ G0, QuotePost rows G Δ ck.en ckB.en G0 ∧ ckB.gadgets = ck.gadgets := by
        split at hs1
        · obtain ⟨⟨r0, ckI⟩, hinf, hs1'⟩ := bind_eq_ok hs1
          cases r0 with
          | Err _ => cases Result.ok_injective hs1'
          | Ok _ =>
            cases Result.ok_injective hs1'
            obtain ⟨G0, hq0, hckI, -⟩ := infer_sort_post hF hinv ho hinf
            exact ⟨G0, hq0, (congrArg check.Checker.gadgets hckI).trans rfl⟩
        · cases Result.ok_injective hs1
          exact ⟨G, QuotePost.refl hinv ho, rfl⟩
      obtain ⟨G0, hq0, hgB⟩ := hq0
      simp only at h
      obtain ⟨⟨rd, ckD⟩, hdq, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases rd with
      | Err _ => cases Result.ok_injective h
      | Ok bv =>
        cases bv with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          unwind h
          all_goals cases Result.ok_injective h
        | true =>
          simp only [↓reduceIte] at h
          have h' := Result.ok_injective h
          simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
          obtain ⟨rfl, rfl, rfl⟩ := h'
          obtain ⟨G3, -, -, hp3, hckD, -, -, -⟩ := checker_defeq_true (engineWorld ckB.en) hq0.inv hdq
          exact ⟨rfl, ((congrArg check.Checker.gadgets hckD).trans rfl).trans hgB, G3, hq0.trans (QuotePost.of_engine hq0.outer hp3), fun heq => absurd heq hne,
            fun _ => ⟨p, Layered.Nbe.slice_index_usize_eq hp, rfl⟩⟩

#print axioms param_domains_closure_ok

include hF in
/-- `Checker::telescope` with the closure of `check_ctor_param_domains`: an accepted walk over a
constructor type keeps the checker invariant. -/
theorem param_domains_tele_loop_ok (np : Usize) (params : Slice U32) (c0 : inductive.Ctor) :
    ∀ (self : check.Checker) (next : inductive.check_ctor_param_domains.closure) (values : alloc.vec.Vec U32)
      (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = ok out → next = (np, params, c0) →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld self.en) G Δ self.en → OuterOK rows self.en →
        self.en.«meta».val = [] →
      ∀ rb, RawTermDenotes (arenaCell self.en.t.scope.nodes) body rb →
      ∀ pqs, List.Forall₂ (VarOK self.en.t.scope.nodes self.en.locals) params.val pqs →
      ∀ m, m ≤ params.val.length → values.val = params.val.take m →
      ck'.gadgets = self.gadgets ∧ ∃ G', QuotePost rows G Δ self.en ck'.en G' := by
  partial_induct check.Checker.telescope_loop
  intro loop ih self next values body out h hnext vs rest ck' hout G Δ hinv ho hmeta rb hrb pqs hps m hm hvals
  subst next hout
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs4
  cases Result.ok_injective hs4
  simp only [lift] at hi2
  cases Result.ok_injective hi2
  have hcell := arena_index_cell ho.store.terms.nodesWF hn
  rw [cast_usize_val] at hcell
  have hdv : (alloc.vec.Vec.deref values).val = params.val.take m := by
    rw [← hvals]; simp [alloc.vec.Vec.deref]
  have hlen : values.val.length = m := by rw [hvals]; simp; omega
  have hargs : List.Forall₂ (RawTermDenotes (arenaCell self.en.t.scope.nodes)) (alloc.vec.Vec.deref values).val
      ((pqs.take m).map fun q => RawTerm.free q.1) := by
    rw [hdv]; exact varOK_args (forall₂_take' m hps)
  have hloc : (alloc.vec.Vec.deref values).val ≠ [] → self.en.locals.val ≠ [] := by
    intro hne hnil
    rw [hdv] at hne
    obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨q, hq⟩ := forall₂_mem_left hps (List.mem_of_mem_take (by rw [hp]; exact List.mem_cons_self))
    have := hq.lt_len
    rw [hnil] at this
    simp at this
  cases n with
  | Pi a b =>
    obtain ⟨ra, rb1, rfl, hra, hrb1⟩ := raw_inv hcell hrb
    obtain ⟨⟨d, t⟩, hsm, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hqS, -⟩ := subst_many_post hF hinv ho hmeta hloc hra hargs hsm
    obtain ⟨⟨⟨r, self1⟩, next1⟩, hcm, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r3, ck3, s3⟩, ho3c, hcm⟩ := bind_eq_ok hcm
    have hcm' := Result.ok_injective hcm
    simp only [Prod.mk.injEq] at hcm'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcm'
    cases r3 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok o =>
      obtain ⟨rfl, hg3, G1, hq1, hnone, hsome⟩ := param_domains_closure_ok hF ho3c hqS.inv hqS.outer
      have hm1 : ck3.en.«meta».val = [] := by rw [hq1.meta]; exact hmeta
      cases o with
      | none =>
        simp only at h
        obtain ⟨⟨rest0, t1⟩, hsm2, h⟩ := bind_eq_ok h
        try simp only [Aeneas.Std.uncurry_apply_pair] at h
        have h' := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
        have hq01 := hqS.trans hq1
        obtain ⟨hqS2, -⟩ := subst_many_post hF hq1.inv hq1.outer hm1
          (fun hne => by obtain ⟨ad, had⟩ := hq01.locals; rw [had]; simp [hloc hne])
          (hrb.mono hq01.xN) (hargs.imp fun _ _ h => h.mono hq01.xN) hsm2
        exact ⟨hg3, G1, hq01.trans hqS2⟩
      | some v =>
        simp only at h
        obtain ⟨values1, hv1, h⟩ := bind_eq_ok h
        have hv1v := Layered.Nbe.vec_push hv1
        have hcnt : alloc.vec.Vec.len values ≠ np := fun heq => by cases hnone heq
        obtain ⟨p, hp, hpv⟩ := hsome hcnt
        cases hpv
        have hlv : (alloc.vec.Vec.len values).val = m := by simp [alloc.vec.Vec.len, hlen]
        rw [hlv] at hp
        obtain ⟨hlt, hpe⟩ := List.getElem?_eq_some_iff.mp hp
        have hq01 := hqS.trans hq1
        obtain ⟨hg', G', hq'⟩ := ih _ _ _ _ _ h rfl vs rest ck' rfl G1 Δ hq1.inv hq1.outer hm1 rb1
          (hrb1.mono hq01.xN) pqs (hps.imp fun _ _ hv => hv.grow hq01.xN hq01.locals) (m + 1) (by omega)
          (by rw [hv1v, hvals, List.take_add_one, List.getElem?_eq_getElem hlt, hpe]; rfl)
        exact ⟨hg'.trans hg3, G', hq01.trans hq'⟩
  | _ =>
    all_goals
      obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
      obtain ⟨hqS, -⟩ := subst_many_post hF hinv ho hmeta hloc hrb hargs hsm
      exact ⟨rfl, G, hqS⟩

include hF in
/-- `inductive::check_ctor_param_domains` loop (`inductive.rs:1131-1150`): every constructor's walk
keeps the checker invariant. -/
theorem check_ctor_param_domains_loop_ok (params : Slice U32) (np : Usize) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (ck : check.Checker)
      (out : (core.result.Result Unit (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.check_ctor_param_domains_loop params iter ck np = ok out →
      ∀ ck', out = (.Ok (), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en → ck.en.«meta».val = [] →
      (∀ c ∈ sliceRest iter, c.d.ty.val < arenaLen ck.en.t.scope.nodes) →
      ∀ pqs, List.Forall₂ (VarOK ck.en.t.scope.nodes ck.en.locals) params.val pqs →
      ck'.gadgets = ck.gadgets ∧ ∃ G', QuotePost rows G Δ ck.en ck'.en G' := by
  partial_induct inductive.check_ctor_param_domains_loop
  intro loop ih iter ck out h ck' hout G Δ hinv ho hmeta htys pqs hps
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨rfl, G, QuotePost.refl hinv ho⟩
  | some c =>
    simp only at h
    obtain ⟨⟨r, ck1⟩, htel, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨vs, rest⟩ := val
      simp only at h
      have hc : c ∈ sliceRest iter := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at ho1; simp at ho1
        | cons x xs => rw [hr] at ho1; simp at ho1; rw [ho1]; exact List.mem_cons_self
      obtain ⟨rc, hrc⟩ := ho.decodes (htys c hc)
      unfold check.Checker.telescope at htel
      obtain ⟨hg1, G1, hq1⟩ := param_domains_tele_loop_ok hF np params c ck _ _ _ _ htel rfl vs rest ck1 rfl G Δ hinv ho
        hmeta rc hrc pqs hps 0 (Nat.zero_le _) (by simp [alloc.vec.Vec.new])
      obtain ⟨hg', G', hq'⟩ := ih iter1 ck1 _ h ck' rfl G1 Δ hq1.inv hq1.outer (by rw [hq1.meta]; exact hmeta)
        (fun c' hc' => lt_of_lt_of_le (htys c' (by rw [hrest] at hc'; exact List.mem_of_mem_tail hc'))
          (arenaLen_le_of_extends ho.store.terms.nodesWF hq1.outer.store.terms.nodesWF hq1.xN))
        pqs (hps.imp fun _ _ hv => hv.grow hq1.xN hq1.locals)
      exact ⟨hg'.trans hg1, G', hq1.trans hq'⟩

include hF in
/-- `inductive::check_ctor_param_domains` (`inductive.rs:1131-1150`) keeps the checker invariant. -/
theorem check_ctor_param_domains_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ctors : Slice inductive.Ctor}
    {params : Slice U32} {np : Usize}
    (h : inductive.check_ctor_param_domains ck ctors params np = ok (.Ok (), ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (htys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen ck.en.t.scope.nodes)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope.nodes ck.en.locals) params.val pqs) :
    ck'.gadgets = ck.gadgets ∧ ∃ G', QuotePost rows G Δ ck.en ck'.en G' := by
  unfold inductive.check_ctor_param_domains at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact check_ctor_param_domains_loop_ok hF params np _ ck _ h ck' rfl G Δ hinv ho hmeta
    (by simpa [sliceRest] using htys) pqs hps

#print axioms param_domains_tele_loop_ok
#print axioms check_ctor_param_domains_ok

include hF in
/-- `inductive::check_formers_and_domains` (`inductive.rs:979-989`): the type formers are certified
as `check_type_formers_ok` states, read after the constructors' parameter domains are checked. -/
theorem check_formers_and_domains_ok {G : Ghost} {Δ : Ctx} {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    {out : (core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) ×
      check.Checker × alloc.vec.Vec U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (htys : ∀ ind ∈ inds.val, ind.d.ty.val < arenaLen ck.en.t.scope.nodes)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen ck.en.t.scope.nodes)
    (hcls : ∀ ind ∈ inds.val, RawScoped ck.en.t.scope.nodes ind.d.ty (fun _ => False))
    (hparams : params.val = []) (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (h : inductive.check_formers_and_domains ck inds ctors np params = ok out) :
    ∀ res ils, out.1 = .Ok (res, ils) →
      ∃ G' ul, QuotePost rows G Δ ck.en out.2.1.en G' ∧ LvlEval (arenaCell out.2.1.en.t.u.levels) res ul ∧
        (∀ ind ∈ inds.val,
          FormerCert (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2 np.val
            ind.d.ty (np.val + ind.indices.val) ul) ∧
        (∃ pqs, OpenedRun out.2.1.en.t.scope.nodes out.2.1.en.locals out.2.2.val pqs ∧
          TeleScoped (fun _ => False) pqs) ∧
        GadgetsInv out.2.1.en.t rows out.2.1.gadgets ∧ (∀ g, ck.gadgets = some g → out.2.1.gadgets = some g) ∧
        (inds.val ≠ [] → out.2.2.val.length = np.val) ∧ ils.val.length = inds.val.length ∧
        ∀ S, NamesFresh (engineWorld ck.en) S → (∀ ind ∈ inds.val, RawNamed ck.en.t.scope.nodes ind.d.ty S) →
          ∀ s (hs : s < inds.val.length), ∃ xs, xs.length = np.val + (inds.val[s]'hs).indices.val ∧
            FormerCertClean (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2
              (fun c => S c = false) (inds.val[s]'hs).d.ty np.val xs ul ∧
            (∀ k (hk : k < xs.length) xi, arenaCell out.2.1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
              ∀ ty val, out.2.1.en.locals.val[xi.val]? = some (ty, val) → val = none) ∧
            ∀ k (hk : k < xs.length), BinderPolarity (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets
              (decide (s = 0)) np.val k (xs[k]'hk) := by
  intro res ils hout
  unfold inductive.check_formers_and_domains at h
  obtain ⟨⟨r, ck1, params1⟩, htf, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r with
  | Err _ => cases Result.ok_injective h; cases hout
  | Ok v =>
    simp only at h
    obtain ⟨⟨r1, ck2⟩, hpd, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r1 with
    | Err _ => cases Result.ok_injective h; cases hout
    | Ok _ =>
      cases Result.ok_injective h
      obtain ⟨G1, ul, hq1, hres, hall, ⟨pqs, hrun, hTP⟩, hgI1, hmono1, hlen, hils, hallC⟩ :=
        check_type_formers_ok hF hinv ho hmeta htys hcls hparams hgI htf res ils hout
      have hq01 := hq1
      obtain ⟨hg2, G2, hq2⟩ := check_ctor_param_domains_ok hF hpd hq1.inv hq1.outer (by rw [hq1.meta]; exact hmeta)
        (fun c hc => lt_of_lt_of_le (hctys c hc)
          (arenaLen_le_of_extends ho.store.terms.nodesWF hq1.outer.store.terms.nodesWF hq1.xN))
        (by simpa [alloc.vec.Vec.deref] using hrun.1)
      refine ⟨G2, ul, hq1.trans hq2, LvlEval.mono hq2.xL hres, fun ind hind => (hall ind hind).mono hq2.wx
        hq2.ghost.locals hq2.xN hq2.xL hq2.locals (List.prefix_refl _) (fun g0 h0 => hg2.trans h0),
        ⟨pqs, hrun.grow hq2.xN hq2.locals, hTP⟩, by rw [hg2]; exact hgI1.mono hq2.xN hq2.xL,
        fun g0 h0 => hg2.trans (hmono1 g0 h0), hlen, hils, fun S hfr hN s hs => ?_⟩
      obtain ⟨xs, hl, hc, hvf, hpol⟩ := hallC S hfr hN s hs
      exact ⟨xs, hl, hc.mono hq2.wx hq2.ghost.locals hq2.xN hq2.xL hq2.locals (List.prefix_refl _)
        (fun g0 h0 => hg2.trans h0) hq1.outer.store, binders_valueFree_grow hvf hc.binder_cells hq2.xN hq2.locals,
        fun k hk => (hpol k hk).mono hq2.wx hq2.ghost.locals hq2.xN hq2.locals (fun g0 h0 => hg2.trans h0)⟩

#print axioms check_formers_and_domains_ok

/-! ### `has_recursive_ctor` -/

/-- The domains of the Π binders a term starts with. -/
def piDoms : RawTerm → List RawTerm
  | .pi a b => a :: piDoms b
  | _ => []

/-- `inductive::has_recursive_binder` loop (`inductive.rs:1187-1195`): a walk that finds no
occurrence of `names` certifies that no leading Π domain has one. -/
theorem has_recursive_binder_loop_false (names : Slice U32) (t : term.Terms) (ev : env.Environment)
    (ctx : synthetic.Context) :
    ∀ ty, inductive.has_recursive_binder_loop names t ev ctx ty = ok false → InMemoryArenaWF t.scope.nodes →
      ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) ty raw → ∀ a ∈ piDoms raw,
        ¬ Occ names.val (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
          (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true) a := by
  partial_induct inductive.has_recursive_binder_loop
  intro loop ih ty h hw raw hr a ha
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs4
  cases Result.ok_injective hs4
  simp only [lift] at hi2
  cases Result.ok_injective hi2
  have hcell := arena_index_cell hw hn
  rw [cast_usize_val] at hcell
  cases n with
  | Pi a' b' =>
    obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hr
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases b1 with
    | true => cases Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact has_occ_false hw hra hb1
      · exact ih b' h hw rb hrb a ha
  | _ =>
    all_goals
      cases hr <;> first
        | (rename_i _ _ hc; rw [hcell] at hc; cases hc; done)
        | (simp [piDoms] at ha)

/-- `inductive::has_recursive_ctor` loop (`inductive.rs:1179-1186`). -/
theorem has_recursive_ctor_loop_false (names : Slice U32) (t : term.Terms) (ev : env.Environment)
    (ctx : synthetic.Context) :
    ∀ iter, inductive.has_recursive_ctor_loop names iter t ev ctx = ok false → InMemoryArenaWF t.scope.nodes →
      ∀ c ∈ sliceRest iter, ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) c.d.ty raw → ∀ a ∈ piDoms raw,
        ¬ Occ names.val (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
          (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true) a := by
  partial_induct inductive.has_recursive_ctor_loop
  intro loop ih iter h hw c hc raw hr a ha
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases hr' : sliceRest iter with
    | nil => rw [hr'] at hc; cases hc
    | cons x xs => rw [hr'] at ho1; simp at ho1
  | some c1 =>
    simp only at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true => cases Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hr' : sliceRest iter with
      | nil => rw [hr'] at ho1; simp at ho1
      | cons x xs =>
        rw [hr'] at ho1 hc hrest
        simp at ho1
        subst ho1
        rcases List.mem_cons.mp hc with rfl | hc
        · exact has_recursive_binder_loop_false names t ev ctx _ hb hw raw hr a ha
        · exact ih iter1 h hw c (by rw [hrest]; exact hc) raw hr a ha

/-- `inductive::has_recursive_ctor` (`inductive.rs:1179-1186`): when it reports no recursive
constructor, no leading Π domain of any constructor type has an occurrence of `names`. -/
theorem has_recursive_ctor_false {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {ctors : Slice inductive.Ctor} {names : Slice U32} (hw : InMemoryArenaWF t.scope.nodes)
    (h : inductive.has_recursive_ctor t ev ctx ctors names = ok false) :
    ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) c.d.ty raw → ∀ a ∈ piDoms raw,
      ¬ Occ names.val (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
          (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true) a := by
  unfold inductive.has_recursive_ctor at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  intro c hc
  exact has_recursive_ctor_loop_false names t ev ctx _ h hw c (by simpa [sliceRest] using hc)

#print axioms has_recursive_ctor_false

/-! ### Declaring the formers and the constructors -/

/-- A declaration's own facts that make it admissible: its type is closed, a reserved name is safe
and total, and its name is interned. -/
def DeclFacts (t : term.Terms) (ev : env.Environment) (d : env.Decl) : Prop :=
  TermClosed t d.ty ∧
    (∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts →
      d.unsafe_ = false ∧ d.«partial» = false) ∧
    d.name.val < arenaLen ev.names

/-- The row `declare_constructors` installs for a constructor. -/
def ctorRow (np : Usize) (c : inductive.Ctor) : env.Decl :=
  { c.d with kind := .Constructor c.induct np c.fields }

theorem RowOK.ctorRow {t : term.Terms} {ev : env.Environment} {np : Usize} {c : inductive.Ctor}
    (hd : DeclFacts t ev c.d) (hf : c.fields.val ≤ 2 ^ 32) : RowOK t ev (ctorRow np c) := by
  obtain ⟨hty, hsafe, hname⟩ := hd
  refine ⟨hty, ?_, ?_, ?_, ?_, hsafe, hname, ?_⟩
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk; exact hf
  · intro _ hk; cases hk

/-- `inductive::declare_constructors` loop (`inductive.rs:3002-3013`): the constructor rows are
installed in order and keep the environment invariant. -/
theorem declare_constructors_loop_ok (np : Usize) {t : term.Terms} {ctx : synthetic.Context} :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_constructors_loop iter inp np = ok res → res.1 = .Ok () →
      ∀ rows, EnvOK t inp.env ctx rows →
      (∀ c ∈ sliceRest iter, DeclFacts t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32) →
      res.2 = { inp with env := res.2.env } ∧ res.2.env.names = inp.env.names ∧
        res.2.env.name_map = inp.env.name_map ∧ res.2.env.name_keys = inp.env.name_keys ∧
        res.2.env.name_intern = inp.env.name_intern ∧
        (∀ (n : U32) (d : env.Decl), rows n = some d → ((sliceRest iter).foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name
          (some (ctorRow np c))) rows) n = some d) ∧
        EnvOK t res.2.env ctx ((sliceRest iter).foldl (fun r c => Function.update r c.d.name
          (some (ctorRow np c))) rows) := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter inp res h hok rows hE hcs
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, hE⟩
  | some c =>
    simp only at h
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd
    subst this
    obtain ⟨⟨r, e⟩, hins, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases Result.ok_injective h; cases hok
    | Ok _ =>
      simp only at h
      have hcons : sliceRest iter = c :: sliceRest iter1 := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at ho1; simp at ho1
        | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
      obtain ⟨hdf, hf⟩ := hcs c (by rw [hcons]; exact List.mem_cons_self)
      have hrow : RowOK t inp.env (ctorRow np c) := RowOK.ctorRow hdf hf
      have hE' := hE.insert hins hrow
      obtain ⟨hnone, -, hnames, hmap, hkeys, hint⟩ := env_insert_rows hE.table hins
      obtain ⟨hres, hn2, hm2, hk2, hi2, hsub2, hE2⟩ := ih iter1 { inp with env := e } res h hok _ hE' (fun c' hc' => by
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hcs c' (by rw [hcons]; exact List.mem_cons_of_mem _ hc')
        exact ⟨⟨h1, fun text hc ht => h2 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3⟩, h4⟩)
      rw [hcons, List.foldl_cons]
      refine ⟨by rw [hres], by rw [hn2]; exact hnames, by rw [hm2]; exact hmap, by rw [hk2]; exact hkeys,
        by rw [hi2]; exact hint, fun n d hn => hsub2 n d ?_, hE2⟩
      have hnone' : rows c.d.name = none := hnone
      have hne : n ≠ c.d.name := fun he => by rw [he, hnone'] at hn; cases hn
      exact (Function.update_of_ne hne _ rows).trans hn

/-- `inductive::declare_constructors` (`inductive.rs:3002-3013`). -/
theorem declare_constructors_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {ctors : Slice inductive.Ctor} {np : Usize} {rows : U32 → Option env.Decl}
    (h : inductive.declare_constructors inp ctors np = ok (.Ok (), inp')) (hE : EnvOK t inp.env ctx rows)
    (hcs : ∀ c ∈ ctors.val, DeclFacts t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32) :
    inp' = { inp with env := inp'.env } ∧ inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      (∀ (n : U32) (d : env.Decl), rows n = some d → (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c))) rows) n
        = some d) ∧
      EnvOK t inp'.env ctx (ctors.val.foldl (fun r c => Function.update r c.d.name (some (ctorRow np c))) rows) := by
  unfold inductive.declare_constructors at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  simpa [sliceRest] using declare_constructors_loop_ok np _ inp _ h rfl rows hE (by simpa [sliceRest] using hcs)

#print axioms declare_constructors_ok

theorem try_get_cell {α : Type} {a : verified_arena.Arena α} {i : Usize} {x : α}
    (h : verified_arena.Arena.try_get a i = ok (some x)) : arenaCell a i.val = some x := by
  unfold arenaCell
  split
  · dsimp only
    rename_i hle
    have hEq : Usize.ofNatCore i.val (by
        have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
          simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
          have : 0 < 2 ^ System.Platform.numBits := by positivity
          omega
        omega) = i := UScalar.eq_of_val_eq rfl
    have h' : verified_arena.Arena.try_get a (Usize.ofNatCore i.val (by
        have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
          simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
          have : 0 < 2 ^ System.Platform.numBits := by positivity
          omega
        omega)) = ok (some x) := by rw [hEq]; exact h
    split
    · rename_i hex
      have hspec := h'.symm.trans (Classical.choose_spec hex)
      exact (Result.ok_injective hspec).symm
    · rename_i hnex
      exact absurd ⟨_, h'⟩ hnex
  · rename_i hgt
    exact absurd (by scalar_tac) hgt

theorem ctors_of_loop_val (induct : U32) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (names : alloc.vec.Vec U32) (out : alloc.vec.Vec U32),
      inductive.ctors_of_loop iter induct names = ok out →
      out.val = names.val ++ ((sliceRest iter).filter fun c => decide (c.induct = induct)).map (·.d.name) := by
  partial_induct inductive.ctors_of_loop
  intro loop ih iter names out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    simp
  | some c =>
    have hcons : sliceRest iter = c :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    simp only at h
    rw [hcons]
    split at h
    · rename_i hci
      obtain ⟨names1, hn1, h⟩ := bind_eq_ok h
      rw [ih iter1 names1 out h, Layered.Nbe.vec_push hn1, List.filter_cons_of_pos (by simpa using hci)]
      simp
    · rename_i hci
      rw [ih iter1 names out h, List.filter_cons_of_neg (by simpa using hci)]

theorem vec_u32_ne_false {v1 v2 : alloc.vec.Vec U32}
    (h : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 v1 v2 = ok false) : v1.val = v2.val := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne at h
  split at h
  · rename_i hlen
    have hu : ∀ x y : U32, core.cmp.PartialEqU32.ne x y = ok (!decide (x = y)) := fun _ _ => rfl
    have key : ∀ (xs ys : List U32), xs.length = ys.length →
        List.anyM (fun x => match x with | (x0, x1) => core.cmp.PartialEqU32.ne x0 x1) (xs.zip ys) = ok false →
        xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys hl _; cases ys with | nil => rfl | cons _ _ => simp at hl
      | cons x xs ih =>
        intro ys hl hany
        cases ys with
        | nil => simp at hl
        | cons y ys =>
          rw [List.zip_cons_cons, List.anyM_cons] at hany
          change (core.cmp.PartialEqU32.ne x y >>= fun b => if b = true then pure true else
            List.anyM (fun x : U32 × U32 => match x with | (x0, x1) => core.cmp.PartialEqU32.ne x0 x1)
              (xs.zip ys)) = ok false at hany
          rw [hu x y, bind_tc_ok] at hany
          by_cases hxy : x = y
          · subst hxy
            simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hany
            rw [ih ys (by simpa using hl) hany]
          · simp only [hxy, decide_false, Bool.not_false, ↓reduceIte] at hany
            have hp : (pure true : Result Bool) = ok true := rfl
            rw [hp] at hany
            exact absurd (Result.ok_injective hany) (by decide)
    exact key _ _ (by simpa [alloc.vec.Vec.length] using hlen) h
  · cases Result.ok_injective h

/-- The row `declare_checked_inductives` installs for the family `ik.1` with index level `ik.2`. -/
def IndRow (np : Usize) (recursive : Bool) (names : Slice U32) (result : U32) (ik : inductive.Ind × U32)
    (d : env.Decl) : Prop :=
  ∃ (nv : alloc.vec.Vec U32) (ident : alloc.sync.Arc env.Identity), nv.val = names.val ∧
    d = { ik.1.d with
      kind := (env.Kind.Inductive np ik.1.indices ik.1.ctors recursive ik.1.reflexive ik.1.nested nv result ik.2),
      identity := some ident }

theorem RowOK.indRow {t : term.Terms} {ev : env.Environment} {np : Usize} {recursive : Bool} {names : Slice U32}
    {result : U32} {ik : inductive.Ind × U32} {d : env.Decl} (hd : IndRow np recursive names result ik d)
    (hf : DeclFacts t ev ik.1.d) (hres : result.val < arenaLen t.u.levels) : RowOK t ev d := by
  obtain ⟨nv, ident, -, rfl⟩ := hd
  obtain ⟨hty, hsafe, hname⟩ := hf
  refine ⟨hty, ?_, ?_, ?_, ?_, hsafe, hname, ?_⟩
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk; exact hres
  · intro _ _ _ hk; cases hk
  · intro _ hk; cases hk

/-- `inductive::declare_checked_inductives` loop (`inductive.rs:1210-1233`): each family's constructor
list is the block's constructors of that family, in order, and its row is installed, keeping the
environment invariant. -/
theorem declare_checked_inductives_loop_ok (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (names : Slice U32) (recursive : Bool) (result : U32) {t : term.Terms} {ctx : synthetic.Context}
    {i0 : inductive.Ind} (hi0 : inds.val[0]? = some i0) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp : parse.Input) (out : _root_.Sum parse.Input ((core.result.Result Unit (error_ast.Error
        error.Diagnostic)) × parse.Input)),
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = ok out →
      ∀ inp', out = .inl inp' →
      ∀ rows, EnvOK t inp.env ctx rows → result.val < arenaLen t.u.levels →
      (∀ i ∈ sliceRest iter.fst, DeclFacts t inp.env i.d) →
      inp' = { inp with env := inp'.env } ∧ inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      (∀ i ∈ (sliceRest iter.fst).take (sliceRest iter.snd).length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      ∃ ds, List.Forall₂ (IndRow i0.params recursive names result) ((sliceRest iter.fst).zip (sliceRest iter.snd)) ds ∧
        (∀ (n : U32) (d0 : env.Decl), rows n = some d0 →
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) n = some d0) ∧
        EnvOK t inp'.env ctx (ds.foldl (fun r d => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp out h inp' hout rows hE hres hfs
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨i1, index, rfl, hfst, hsnd⟩
  · simp only at h
    cases Result.ok_injective h
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    have ht : (sliceRest iter.fst).take (sliceRest iter.snd).length = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz, ht]
    exact ⟨rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), [], .nil, (fun _ _ h => h), hE⟩
  · simp only at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    obtain ⟨sres, hs, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      simp only [↓reduceIte] at hs
      obtain ⟨e, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      simp only at h
      cases Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      have hvv : v.val = (ctors.val.filter fun c => decide (c.induct = i1.d.name)).map (·.d.name) := by
        unfold inductive.ctors_of at hv
        obtain ⟨it, hit, hv⟩ := bind_eq_ok hv
        unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
        cases Result.ok_injective hit
        simpa [sliceRest, alloc.vec.Vec.new] using ctors_of_loop_val i1.d.name _ _ _ hv
      have hctors : i1.ctors.val = (ctors.val.filter fun c => decide (c.induct = i1.d.name)).map (·.d.name) := by
        rw [← hvv, vec_u32_ne_false hb]
      obtain ⟨d, hd, hs⟩ := bind_eq_ok hs
      have := decl_clone_eq hd
      subst this
      obtain ⟨v1, hv1, hs⟩ := bind_eq_ok hs
      rw [vec_clone_ok (fun _ => rfl)] at hv1
      cases Result.ok_injective hv1
      obtain ⟨v2, -, hs⟩ := bind_eq_ok hs
      obtain ⟨a, -, hs⟩ := bind_eq_ok hs
      obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
      have hi2' : i2 = i0 := by
        have := Layered.Nbe.slice_index_usize_eq hi2
        rw [show (0#usize : Usize).val = 0 from rfl, hi0] at this
        exact (Option.some.inj this).symm
      subst i2
      obtain ⟨v3, hv3, hs⟩ := bind_eq_ok hs
      have hv3v : v3.val = names.val := by
        have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 names (fun _ _ => rfl)
        rw [hv3, WP.spec_ok] at hsp
        exact (congrArg Slice.val hsp).symm
      obtain ⟨⟨r, e⟩, hins, hs⟩ := bind_eq_ok hs
      try simp only [Aeneas.Std.uncurry_apply_pair] at hs
      cases r with
      | Err _ =>
        cases Result.ok_injective hs
        simp only at h
        cases Result.ok_injective h
      | Ok _ =>
        cases Result.ok_injective hs
        simp only at h
        rw [hfst] at hfs
        have hrowd : IndRow i0.params recursive names result (i1, index)
            { i1.d with
              kind := (env.Kind.Inductive i0.params i1.indices i1.ctors recursive i1.reflexive i1.nested v3 result index),
              identity := some a } := ⟨v3, a, hv3v, rfl⟩
        have hrow := RowOK.indRow hrowd (hfs i1 List.mem_cons_self) hres
        have hE' := hE.insert hins hrow
        obtain ⟨hnone, -, hnames, hmap, hkeys, hint⟩ := env_insert_rows hE.table hins
        obtain ⟨hinp, hn2, hm2, hk2, hi2, hcs, ds, hds, hsub2, hE2⟩ := ih iter1 { inp with env := e } _ h inp' rfl _ hE' hres (fun i hi => by
          obtain ⟨h1, h2, h3⟩ := hfs i (List.mem_cons_of_mem _ hi)
          exact ⟨h1, fun text hc ht => h2 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3⟩)
        refine ⟨by rw [hinp], by rw [hn2]; exact hnames, by rw [hm2]; exact hmap, by rw [hk2]; exact hkeys,
          by rw [hi2]; exact hint, fun i hi => ?_, _ :: ds, by rw [hfst, hsnd, List.zip_cons_cons]; exact .cons hrowd hds,
          fun n d hn => ?_, by simpa using hE2⟩
        swap
        · simp only [List.foldl_cons]
          refine hsub2 n d ?_
          have hne : n ≠ i1.d.name := fun he => by rw [he] at hn; rw [hn] at hnone; cases hnone
          rw [Function.update_of_ne hne]; exact hn
        rw [hfst, hsnd] at hi
        simp only [List.length_cons, List.take_succ_cons] at hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hctors
        · exact hcs i hi

#print axioms declare_checked_inductives_loop_ok

/-- `declare_checked_inductives`' loop stops early only with an error. -/
theorem declare_checked_inductives_loop_err (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (names : Slice U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp : parse.Input) (recursive : Bool) (result : U32)
      (out : _root_.Sum parse.Input ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input)),
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = ok out →
      ∀ r inp', out = .inr (r, inp') → ∃ e, r = .Err e := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp recursive result out h0 r inp' hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  try simp only [Aeneas.Std.uncurry_apply_pair] at hA
  cases o with
  | none => cases Result.ok_injective hA; cases hout
  | some p =>
    obtain ⟨i1, index⟩ := p
    simp only at hA
    obtain ⟨v, -, hA⟩ := bind_eq_ok hA
    obtain ⟨b, -, hA⟩ := bind_eq_ok hA
    obtain ⟨sres, hs, hA⟩ := bind_eq_ok hA
    cases sres with
    | inl p1 =>
      obtain ⟨r1, e1⟩ := p1
      simp only at hA
      cases Result.ok_injective hA
      cases hout
      unwind hs
      all_goals
        cases Result.ok_injective hs
        try exact ⟨_, rfl⟩
    | inr t =>
      obtain ⟨i2, b1, i3, z⟩ := t
      simp only at hA
      exact ih _ _ _ _ _ hA r inp' hout

/-- `inductive::declare_checked_inductives` (`inductive.rs:1198-1233`): the result universe exists,
each family's constructor list is the block's constructors of that family, and the families' rows
are installed, keeping the environment invariant. -/
theorem declare_checked_inductives_ok {ctx : synthetic.Context} {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice U32} {recursive : Bool}
    {result : U32} {index_levels : Slice U32} {rows : U32 → Option env.Decl} {i0 : inductive.Ind}
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result index_levels = ok (.Ok (), inp'))
    (hE : EnvOK inp.t inp.env ctx rows) (hlw : InMemoryArenaWF inp.t.u.levels) (hi0 : inds.val[0]? = some i0)
    (hfs : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d) :
    inp' = { inp with env := inp'.env } ∧ inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      result.val < arenaLen inp.t.u.levels ∧
      (∀ i ∈ inds.val.take index_levels.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      ∃ ds, List.Forall₂ (IndRow i0.params recursive names result) (inds.val.zip index_levels.val) ds ∧
        (∀ (n : U32) (d0 : env.Decl), rows n = some d0 →
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) n = some d0) ∧
        EnvOK inp.t inp'.env ctx (ds.foldl (fun r d => Function.update r d.name (some d)) rows) := by
  unfold inductive.declare_checked_inductives at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  simp only [lift] at hi
  cases Result.ok_injective hi
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  change (if core.option.Option.is_none o then _ else _) = _ at h
  split at h
  · obtain ⟨e, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  rename_i hnone
  obtain ⟨x, rfl⟩ : ∃ x, o = some x := by
    cases o with
    | none => simp [core.option.Option.is_none] at hnone
    | some x => exact ⟨x, rfl⟩
  have hres : result.val < arenaLen inp.t.u.levels := by
    have := arenaCell_some_lt hlw (try_get_cell ho)
    rwa [cast_usize_val] at this
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi1
  cases Result.ok_injective hi1
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨sres, hs, h⟩ := bind_eq_ok h
  cases sres with
  | inr p =>
    cases Result.ok_injective h
    obtain ⟨e, he⟩ := declare_checked_inductives_loop_err inds ctors names _ _ _ _ _ hs _ _ rfl
    cases he
  | inl inp2 =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    obtain ⟨hinp, hn, hm, hk, hi, hcs, ds, hds, hsub, hE2⟩ := declare_checked_inductives_loop_ok inds ctors names recursive result hi0 _ inp _
      hs inp2 rfl rows hE hres (by simpa [sliceRest] using hfs)
    exact ⟨hinp, hn, hm, hk, hi, hres, by simpa [sliceRest] using hcs, ds, by simpa [sliceRest] using hds, hsub, hE2⟩

#print axioms declare_checked_inductives_ok

/-! ### `eliminates_only_into_prop` -/

theorem readsVal_sort_inv {R : Rd} {v : nbe.V} {l : U32} {b : CVal} (hs : R.slotVal v = some (.«Sort» l))
    (h : ReadsVal R v b) : ∃ u, b = .sort u ∧ R.LvlReads l u := by
  cases h with
  | sort h1 h2 => rw [hs] at h1; cases h1; exact ⟨_, rfl, h2⟩
  | neutral h1 _ _ => rw [hs] at h1; cases h1
  | lam h1 _ => rw [hs] at h1; cases h1
  | pi h1 _ => rw [hs] at h1; cases h1
  | lamType h1 _ _ => rw [hs] at h1; cases h1
  | nat h1 _ => rw [hs] at h1; cases h1
  | str h1 => rw [hs] at h1; cases h1
  | unused h1 => rw [hs] at h1; cases h1

/-- `Checker::is_prop` (`check.rs:366-370`): the checker's engine is a post-state of `Inv`, and a
`true` answer certifies that the term infers to a type whose weak head is `Prop`. -/
theorem checker_is_prop_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e : U32} {b : Bool}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (h : check.Checker.is_prop ck e = ok (.Ok b, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      (b = true → ∃ τ, Replays (engineWorld ck'.en) G'.locals Δ (.infer .io CEnv.empty e τ) ∧
        Replays (engineWorld ck'.en) G'.locals Δ (.whnf τ (.sort .zero))) := by
  have hroot : EnvRep (EngineRd ck.en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
  unfold check.Checker.is_prop at h
  obtain ⟨⟨r, en⟩, hit, h⟩ := bind_eq_ok h
  unfold nbe.Engine.infer_term at hit
  obtain ⟨⟨ri, eni⟩, hinf, hit⟩ := bind_eq_ok hit
  obtain ⟨G1, hp1, hinfOut⟩ := engine_infer_sound (engineWorld ck.en) hinv hroot CEnv.Below.root hrootA hinf
  cases ri with
  | Err _ =>
    obtain ⟨_, rfl⟩ := verdict_err hit
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    obtain ⟨rfl, rfl⟩ := verdict_ok hit
    obtain ⟨τ, hvR, hvSc, hvUs, hvEv⟩ := hinfOut
    have hvEv' : Evidence (engineWorld ck.en) G1.locals (evalOrigin (engineWorld ck.en) Δ G.handles nbe.ROOT e)
        (.infer .io CEnv.empty e τ) := hvEv
    have heA : (evalOrigin (engineWorld ck.en) Δ G.handles nbe.ROOT e).Allows Δ := evalOrigin_allows_of_env hrootA
    obtain ⟨⟨r1, en1⟩, hsz, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold nbe.Engine.is_sort_zero at hsz
    obtain ⟨⟨rw, enw⟩, hwh, hsz⟩ := bind_eq_ok hsz
    obtain ⟨G2, hp2, hwOut⟩ := engine_whnf_sound (engineWorld ck.en) hp1.inv hvR (hvSc _ CEnv.Below.root)
      (hvUs Δ heA) hwh
    cases rw with
    | Err _ =>
      obtain ⟨⟨r2, en2⟩, hver, hsz⟩ := bind_eq_ok hsz
      obtain ⟨_, rfl⟩ := verdict_err hver
      cases Result.ok_injective hsz
    | Ok w =>
      obtain ⟨⟨r2, en2⟩, hver, hz2⟩ := bind_eq_ok hsz
      obtain ⟨rfl, rfl⟩ := verdict_ok hver
      obtain ⟨bv, hbR, -, hbUs, hbEv⟩ := hwOut
      obtain ⟨vw, hvw, hz3⟩ := bind_eq_ok hz2
      obtain ⟨v2, hv2, hz4⟩ := bind_eq_ok hz3
      obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv2
      have hp12 := hp1.trans hp2
      cases v2 with
      | «Sort» l =>
        try simp only at hz4
        obtain ⟨⟨bb, en3⟩, hleq, hz5⟩ := bind_eq_ok hz4
        obtain ⟨u, rfl, hl⟩ := readsVal_sort_inv hsv hbR
        have hzero : (EngineRd en2).LvlReads 0#u32 Lvl.zero := LvlEval.zero_of_wf hp2.inv.levels
        obtain ⟨hp3, hsound, -⟩ := Inv.of_level_eq hp2.inv hl hzero hleq
        have hq := QuotePost.of_engine ho (hp12.trans hp3)
        cases bb with
        | true =>
          cases Result.ok_injective hz5
          refine ⟨G2, hq, rfl, fun _ => ⟨τ, ?_, ?_⟩⟩
          · exact (Replays.of_frames (fun Δ' hf => Evidence.oreplay hvEv' (fun _ h => h) hp2.ghost.locals Δ' hf)
              heA).mono hq.wx (fun _ _ _ h => h)
          · rw [← hsound rfl]
            exact (Replays.of_frames (fun Δ' hf => Evidence.oreplay hbEv hvUs (fun _ _ _ h => h) Δ' hf)
              heA).mono hq.wx (fun _ _ _ h => h)
        | false =>
          cases Result.ok_injective hz5
          exact ⟨G2, hq, rfl, fun h => by cases h⟩
      | _ =>
        all_goals
          cases Result.ok_injective hz4
          exact ⟨G2, QuotePost.of_engine ho hp12, rfl, fun h => by cases h⟩

/-- A field handle whose local's type is a proposition: it infers to a type whose weak head is
`Prop`. -/
def PropField (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (f : U32) : Prop :=
  ∃ (i ft : U32) (o : Option U32) (τ : CVal), arenaCell en.t.scope.nodes f.val = some (.Free i) ∧
    en.locals.val[i.val]? = some (ft, o) ∧ Replays W T Δ (.infer .io CEnv.empty ft τ) ∧
    Replays W T Δ (.whnf τ (.sort .zero))

theorem PropField.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine} {f : U32}
    (h : PropField W T Δ en f) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends en.t.scope.nodes en'.t.scope.nodes)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) : PropField W' T' Δ en' f := by
  obtain ⟨i, ft, o, τ, hc, hl, h1, h2⟩ := h
  obtain ⟨added, hadd⟩ := hloc
  refine ⟨i, ft, o, τ, hn _ _ hc, ?_, h1.mono hX hg, h2.mono hX hg⟩
  rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1]
  exact hl

theorem intoIter_next_cases {α : Type} {it it' : alloc.vec.into_iter.IntoIter α} {o : Option α}
    (h : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o, it')) :
    (o = none ∧ it.val = []) ∨ ∃ q, o = some q ∧ it.val = q :: it'.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · rename_i heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨rfl, heq⟩
  · rename_i hd tl heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr ⟨hd, rfl, by rw [alloc.vec.Vec.from_val]; exact heq⟩

/-- `inductive::has_unfixed_data_field` loop (`inductive.rs:1383-1389`): no unfixed data field among the
remaining fields means each of them is an argument of the return type or a proposition. -/
theorem has_unfixed_data_field_loop_ok (ra : small_args.Arguments) (hra : ArgsOK ra) :
    ∀ (iter : alloc.vec.into_iter.IntoIter U32) (ck : check.Checker) (found : Bool)
      (out : _root_.Sum (check.Checker × Bool) ((core.result.Result Bool (error_ast.Error error.Diagnostic)) ×
        check.Checker)),
      inductive.has_unfixed_data_field_loop iter ck ra found = ok out →
      ∀ ck' found', out = .inl (ck', found') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
      ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧
        (found' = false → found = false ∧ ∀ f ∈ iter.val, f ∈ argsVal ra ∨
          PropField (engineWorld ck'.en) G'.locals Δ ck'.en f) := by
  partial_induct inductive.has_unfixed_data_field_loop
  intro loop ih iter ck found out h ck' found' hout G Δ hinv ho
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases intoIter_next_cases hnext with ⟨rfl, hnil⟩ | ⟨f, rfl, hcons⟩
  · simp only at h
    have h' := Result.ok_injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨G, QuotePost.refl hinv ho, fun hf => ⟨hf, by rw [hnil]; simp⟩⟩
  · simp only at h
    obtain ⟨ft, hft, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, ck1⟩, hip, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨i, lo, hcf, hlf⟩ := annotation_ok ho.store.terms.nodesWF hft
    cases r with
    | Err _ => cases Result.ok_injective h
    | Ok val =>
      obtain ⟨G1, hq1, -, hprop⟩ := checker_is_prop_ok hinv ho hip
      have hf1 : f ∈ argsVal ra ∨ (val = true ∧ PropField (engineWorld ck1.en) G1.locals Δ ck1.en f) ∨ val = false := by
        cases val with
        | true =>
          obtain ⟨τ, h1, h2⟩ := hprop rfl
          obtain ⟨ad, had⟩ := hq1.locals
          exact .inr (.inl ⟨rfl, i, ft, lo, τ, hq1.xN _ _ hcf,
            by rw [had, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hlf).1]; exact hlf, h1, h2⟩)
        | false => exact .inr (.inr rfl)
      cases val with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨G', hq', hres⟩ := ih iter1 ck1 found _ h ck' found' rfl G1 Δ hq1.inv hq1.outer
        refine ⟨G', hq1.trans hq', fun hf => ?_⟩
        obtain ⟨hfd, hrest⟩ := hres hf
        refine ⟨hfd, fun g hg => ?_⟩
        rw [hcons] at hg
        rcases List.mem_cons.mp hg with rfl | hg
        · rcases hf1 with hf1 | ⟨-, hpf⟩ | hf1
          · exact .inl hf1
          · exact .inr (hpf.mono hq'.wx hq'.ghost.locals hq'.xN hq'.locals)
          · cases hf1
        · exact hrest g hg
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
        obtain ⟨bc, hbc, h⟩ := bind_eq_ok h
        have hslv := args_deref hra hsl
        have hbcv := contains_val hbc
        cases bc with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨G', hq', hres⟩ := ih iter1 ck1 found _ h ck' found' rfl G1 Δ hq1.inv hq1.outer
          refine ⟨G', hq1.trans hq', fun hf => ?_⟩
          obtain ⟨hfd, hrest⟩ := hres hf
          refine ⟨hfd, fun g hg => ?_⟩
          rw [hcons] at hg
          rcases List.mem_cons.mp hg with rfl | hg
          · left
            rw [← hslv]
            simpa using hbcv.symm
          · exact hrest g hg
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨G', hq', hres⟩ := ih iter1 ck1 true _ h ck' found' rfl G1 Δ hq1.inv hq1.outer
          refine ⟨G', hq1.trans hq', fun hf => ?_⟩
          exact absurd (hres hf).1 (by simp)

/-- `has_unfixed_data_field`'s loop stops early only with an error. -/
theorem has_unfixed_data_field_loop_err (ra : small_args.Arguments) :
    ∀ (iter : alloc.vec.into_iter.IntoIter U32) (ck : check.Checker) (found : Bool)
      (out : _root_.Sum (check.Checker × Bool) ((core.result.Result Bool (error_ast.Error error.Diagnostic)) ×
        check.Checker)),
      inductive.has_unfixed_data_field_loop iter ck ra found = ok out →
      ∀ r ck', out = .inr (r, ck') → ∃ e, r = .Err e := by
  partial_induct inductive.has_unfixed_data_field_loop
  intro loop ih iter ck found out h r ck' hout
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none => cases Result.ok_injective h; cases hout
  | some f =>
    simp only at h
    obtain ⟨ft, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, ck1⟩, -, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r0 with
    | Err e =>
      cases Result.ok_injective h
      cases hout
      exact ⟨e, rfl⟩
    | Ok val =>
      cases val with
      | true =>
        simp only [↓reduceIte] at h
        exact ih _ _ _ _ h r ck' hout
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨sl, -, h⟩ := bind_eq_ok h
        obtain ⟨bc, -, h⟩ := bind_eq_ok h
        cases bc with
        | true => simp only [↓reduceIte] at h; exact ih _ _ _ _ h r ck' hout
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact ih _ _ _ _ h r ck' hout

/-- The fields of a constructor with type reading `rc`, opened after its `np` parameters `pqs` as fresher
locals, up to a return type that is not a Π: each is an argument of the return type or a proposition. -/
def FieldsFixedOrProp (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (rc : RawTerm) (np : Nat)
    (pqs : List (U32 × RawTerm)) : Prop :=
  ∃ (fields : alloc.vec.Vec U32) (ret : U32) (rbP rbF : RawTerm) (fqs : List (U32 × RawTerm))
    (gs : Option inductive.Gadgets),
    PeelRaw rc np rbP ∧ OpenedRun en.t.scope.nodes en.locals fields.val fqs ∧
    FieldPeel gs (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0) [] fqs rbF ∧ (∀ a b, rbF ≠ .pi a b) ∧
    (∀ p ∈ pqs, ∀ q ∈ fqs, p.1.val < q.1.val) ∧
    RawTermDenotes (arenaCell en.t.scope.nodes) ret (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0) ∧
    ∀ f ∈ fields.val, (∃ args : small_args.Arguments, ArgsOK args ∧
        List.Forall₂ (RawTermDenotes (arenaCell en.t.scope.nodes)) (argsVal args)
          (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2 ∧ f ∈ argsVal args) ∨
      PropField W T Δ en f

include hF in
/-- `inductive::has_unfixed_data_field` (`inductive.rs:1379-1390`): when the constructor has no unfixed
data field, each of its fields is an argument of its return type or a proposition. -/
theorem has_unfixed_data_field_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {c : inductive.Ctor}
    {params : Slice U32} {b : Bool}
    (h : inductive.has_unfixed_data_field ck c params = ok (.Ok b, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    {rc : RawTerm} (hrc : RawTermDenotes (arenaCell ck.en.t.scope.nodes) c.d.ty rc)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope.nodes ck.en.locals) params.val pqs) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧
      (b = false → FieldsFixedOrProp (engineWorld ck'.en) G'.locals Δ ck'.en rc params.val.length pqs) := by
  unfold inductive.has_unfixed_data_field at h
  obtain ⟨⟨r, ck1⟩, hcf, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    obtain ⟨fields, ret⟩ := val
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨hd, ra⟩, hsp, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    unfold alloc.vec.IntoIteratorVec.into_iter at hiter
    cases Result.ok_injective hiter
    obtain ⟨sres, hs, h⟩ := bind_eq_ok h
    obtain ⟨G1, rbP, fqs, rbF, hq1, hm1, -, -, hpeel, -, hrun, hfresh, hfp, hnpi, hret⟩ :=
      ctor_fields_ok hF hcf hinv ho hmeta hrc hps
    obtain ⟨hraOK, -, hraR⟩ := terms_spine_spec hq1.outer.store.terms.nodesWF hret hsp
    cases sres with
    | inr p =>
      cases Result.ok_injective h
      obtain ⟨e, he⟩ := has_unfixed_data_field_loop_err ra _ ck1 false _ hs _ _ rfl
      cases he
    | inl p =>
      obtain ⟨c1, found⟩ := p
      simp only at h
      cases Result.ok_injective h
      obtain ⟨G', hq', hres⟩ := has_unfixed_data_field_loop_ok ra hraOK _ ck1 false _ hs ck' b rfl G1 Δ
        hq1.inv hq1.outer
      refine ⟨G', hq1.trans hq', fun hb => ?_⟩
      obtain ⟨-, hall⟩ := hres hb
      refine ⟨fields, ret, rbP, rbF, fqs, _, hpeel, hrun.grow hq'.xN hq'.locals, hfp, hnpi, fun p hp q hq => ?_,
        hret.mono hq'.xN, fun f hf =>
        (hall f hf).imp (fun hm => ⟨ra, hraOK, hraR.imp fun _ _ h => h.mono hq'.xN, hm⟩) id⟩
      obtain ⟨v, hv⟩ := forall₂_mem_right hps hp
      exact Nat.lt_of_lt_of_le hv.lt_len (hfresh q hq)

include hF in
/-- `inductive::eliminates_only_into_prop` (`inductive.rs:1078-1093`): the recursor may eliminate into
any universe when the block's universe is never zero, or the block is a single type with no
constructor, or with one constructor whose fields are each an argument of its return type or a
proposition. -/
theorem eliminates_only_into_prop_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {params : Slice U32} {result : U32} {b : Bool}
    (h : inductive.eliminates_only_into_prop ck inds ctors params result = ok (.Ok b, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen ck.en.t.scope.nodes)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope.nodes ck.en.locals) params.val pqs) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧
      (b = false → term.Terms.positive ck.en.t result = ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
        (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧ RawTermDenotes (arenaCell ck.en.t.scope.nodes) c0.d.ty rc ∧
          FieldsFixedOrProp (engineWorld ck'.en) G'.locals Δ ck'.en rc params.val.length pqs)) := by
  unfold inductive.eliminates_only_into_prop at h
  obtain ⟨bp, hbp, h⟩ := bind_eq_ok h
  cases bp with
  | true =>
    simp only [not_true_eq_false, ↓reduceIte] at h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    exact ⟨G, QuotePost.refl hinv ho, fun _ => .inl hbp⟩
  | false =>
    simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hi1
      have hil : inds.val.length = 1 := by
        have := congrArg UScalar.val hi1
        simpa [Slice.len] using this
      split at h
      · rename_i hc1
        have hcl : ctors.val.length = 1 := by
          have := congrArg UScalar.val hc1
          simpa [Slice.len] using this
        obtain ⟨c0, hc0, h⟩ := bind_eq_ok h
        have hc0v := Layered.Nbe.slice_index_usize_eq hc0
        have hctors : ctors.val = [c0] := by
          match hcs : ctors.val, hcl, hc0v with
          | [x], _, hx => simp at hx; rw [hx]
        obtain ⟨rc, hrc⟩ := ho.decodes (hctys c0 (by rw [hctors]; simp))
        obtain ⟨G', hq', hfix⟩ := has_unfixed_data_field_ok hF h hinv ho hmeta hrc hps
        exact ⟨G', hq', fun hb => .inr (.inr ⟨hil, c0, rc, hctors, hrc, hfix hb⟩)⟩
      · rename_i hc1
        have h' := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        refine ⟨G, QuotePost.refl hinv ho, fun hb => .inr (.inl ⟨hil, ?_⟩)⟩
        have hle : ctors.val.length ≤ 1 := by simpa using hb
        have hne : ctors.val.length ≠ 1 := fun heq => hc1 (UScalar.eq_of_val_eq (by simpa [Slice.len] using heq))
        have : ctors.val.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
    · have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨G, QuotePost.refl hinv ho, fun hb => by simp at hb⟩

#print axioms has_unfixed_data_field_ok
#print axioms eliminates_only_into_prop_ok

#print axioms checker_is_prop_ok

/-! ### Declaring the recursors and installing their rules -/

/-- A declaration with the rules of a recursor dropped. -/
def clearRules (d : env.Decl) : env.Decl :=
  match d.kind with
  | .Recursor i i1 i2 i3 _ b i4 => { d with kind := .Recursor i i1 i2 i3 (alloc.vec.Vec.new env.Rule) b i4 }
  | _ => d

theorem clone_decls_val : ∀ (l : List env.Decl) out,
    List.clone env.Decl.Insts.CoreCloneClone.clone l = ok out → out.val = l := by
  intro l
  induction l with
  | nil => intro out h; cases Result.ok_injective h; rfl
  | cons d rest ih =>
    intro out h
    simp only [List.clone, List.mapM_with_length] at h
    obtain ⟨tail, htail, h⟩ := bind_eq_ok h
    obtain ⟨hd, hhd, h⟩ := bind_eq_ok h
    have h1 := ih _ htail
    have h2 := decl_clone_eq hhd
    cases Result.ok_injective h
    simp only [h1, h2]

theorem without_rules_loop_val (orig : List env.Decl) :
    ∀ (iter : core.slice.iter.IterMut env.Decl) (back : core.slice.iter.IterMut env.Decl → core.slice.iter.IterMut env.Decl)
      (out : core.slice.iter.IterMut env.Decl),
      inductive.without_rules_loop iter back = ok out → iter.slice.val = orig → ∀ expected,
      (∀ final : core.slice.iter.IterMut env.Decl, final.slice.val.length = orig.length →
        (∀ j (hj : j < orig.length), iter.i ≤ j → final.slice.val[j]? = some (clearRules (orig[j]'hj))) →
        (back final).slice.val = expected) →
      out.slice.val = expected := by
  partial_induct inductive.without_rules_loop
  intro loop ih iter back out h hsl expected hk
  unfold core.slice.iter.IteratorIterMut.next at h
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : iter.i < orig.length := by rw [← hsl]; simpa [Slice.len] using hlt
    try simp only [bind_ok] at h
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    have hx : iter.slice[iter.i] = orig[iter.i]'hlt' := List.getElem_of_eq hsl _
    have hstep : ∀ final : core.slice.iter.IterMut env.Decl, final.slice.val.length = orig.length →
        (∀ j (hj : j < orig.length), iter.i + 1 ≤ j → final.slice.val[j]? = some (clearRules (orig[j]'hj))) →
        ∀ y, y = clearRules (orig[iter.i]'hlt') →
        (back { final with slice := final.slice.setAtNat iter.i y }).slice.val = expected := by
      intro final hlen hfin y hy
      apply hk _ (by simp [Slice.setAtNat, Slice.from_val, hlen])
      intro j hj hij
      simp only [Slice.setAtNat, Slice.from_val]
      by_cases hji : iter.i = j
      · subst hji; rw [List.getElem?_set_self (by omega), hy]
      · rw [List.getElem?_set_ne hji]; exact hfin j hj (by omega)
    revert h
    cases hk' : iter.slice[iter.i].kind with
    | Recursor i i1 i2 i3 rules b i4 =>
      intro h
      try simp only [alloc.vec.Vec.clear, bind_ok] at h
      refine ih _ _ out h hsl expected fun final hlen hfin => hstep final hlen hfin _ ?_
      rw [← hx]
      simp [clearRules, hk']
    | _ =>
      all_goals
        intro h

        refine ih _ _ out h hsl expected fun final hlen hfin => hstep final hlen hfin _ ?_
        rw [← hx]
        simp [clearRules, hk']
  · rename_i hge
    try simp only [bind_ok] at h
    cases Result.ok_injective h
    apply hk iter (by rw [hsl])
    intro j hj hij
    have : iter.i < iter.slice.len := by simp [Slice.len, hsl]; omega
    exact absurd this hge

/-- `inductive::without_rules` (`inductive.rs:1723-1731`) drops every recursor's rules. -/
theorem without_rules_val {recs : Slice env.Decl} {out : alloc.vec.Vec env.Decl}
    (h : inductive.without_rules recs = ok out) : out.val = recs.val.map clearRules := by
  unfold inductive.without_rules at h
  obtain ⟨copied, hcopy, h⟩ := bind_eq_ok h
  unfold alloc.slice.Slice.to_vec Slice.clone at hcopy
  obtain ⟨sl, hsl, hcopy⟩ := bind_eq_ok hcopy
  obtain ⟨l, hl, hsl⟩ := bind_eq_ok hsl
  have hsame := clone_decls_val _ _ hl
  cases Result.ok_injective hsl
  cases Result.ok_injective hcopy
  simp only [MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    core.slice.Slice.iter_mut, bind_ok] at h
  try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  simp only [bind_ok] at h
  obtain ⟨res, hloop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have := without_rules_loop_val recs.val _ _ res hloop (by simpa [Slice.from_val] using hsame)
    (recs.val.map clearRules) (fun final hlen hfin => by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < recs.val.length
      · rw [hfin j hj (Nat.zero_le _)]; simp [hj]
      · have h1 : recs.val.length ≤ j := by omega
        rw [List.getElem?_eq_none (by rw [hlen]; exact h1), List.getElem?_eq_none (by simpa using h1)])
  simpa [alloc.vec.Vec.val, alloc.vec.Vec.deref, Slice.from_val] using this

theorem RowOK.clear_rules {t : term.Terms} {ev : env.Environment} {d : env.Decl} (h : RowOK t ev d) :
    RowOK t ev (clearRules d) := by
  unfold clearRules
  split
  · rename_i i i1 i2 i3 rules b i4 hk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    refine ⟨h1, ?_, ?_, ?_, ?_, h6, h7, ?_⟩
    · intro _ _ hk'; cases hk'
    · intro _ _ _ _ rules' _ _ r hk' hr; cases hk'; simp [alloc.vec.Vec.new] at hr
    · intro _ _ _ _ _ _ _ _ _ hk'; cases hk'
    · intro _ _ _ hk'; cases hk'
    · intro _ hk'; cases hk'
  · exact h

/-- `inductive::replace` keeps the environment invariant when the new row is admissible. -/
theorem EnvOK.replace {t : term.Terms} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {d : env.Decl}
    (hE : EnvOK t inp.env ctx rows) (h : inductive.replace inp d = ok inp') (hrow : RowOK t inp.env d) :
    EnvOK t inp'.env ctx (Function.update rows d.name (some d)) ∧ inp' = { inp with env := inp'.env } := by
  obtain ⟨hty, hval, hrhs, hres, hfields, hsafe, hnamed, hquot⟩ := hrow
  obtain ⟨htab, hnames, hmap, -, -, -⟩ := replace_rows hE.table h
  have hinp : inp' = { inp with env := inp'.env } := by
    unfold inductive.replace at h
    simp only [lift, alloc.sync.Arc.new, bind_ok] at h
    obtain ⟨e1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl
  have hres' : ∀ text, synthetic.resolve inp'.env ctx text = synthetic.resolve inp.env ctx text := by
    intro text
    unfold synthetic.resolve
    simp only [env.Environment.impl.name_map, hmap]
  have row : ∀ n d', Function.update rows d.name (some d) n = some d' →
      (n = d.name ∧ d' = d) ∨ rows n = some d' := by
    intro n d' hn
    by_cases e : n = d.name
    · subst e; simp at hn; exact .inl ⟨rfl, hn.symm⟩
    · rw [Function.update_of_ne e] at hn; exact .inr hn
  refine ⟨⟨htab, fun n d' hn => ?_, fun n d' val hints hn hk' => ?_,
    fun n d' np ni nm nmin rules k' ind r hn hk' hm => ?_,
    fun n d' np ni ctors rec refl nst all res idx hn hk' => ?_, fun n d' parent cparams fields hn hk' => ?_,
    fun n d' text hn hc ht => ?_, fun text n ht hr => ?_, fun n d' hn => ?_, hnames ▸ hE.namesWF,
    fun n d' q hn hk' => ?_⟩, hinp⟩
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hty
    · exact hE.tyClosed n d' e
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hval val hints hk'
    · exact hE.valueClosed n d' val hints e hk'
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hrhs np ni nm nmin rules k' ind r hk' hm
    · exact hE.rhsClosed n d' np ni nm nmin rules k' ind r e hk' hm
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hres np ni ctors rec refl nst all res idx hk'
    · exact hE.resLevel n d' np ni ctors rec refl nst all res idx e hk'
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hfields parent cparams fields hk'
    · exact hE.ctorFields n d' parent cparams fields e hk'
  · rw [hnames] at hc
    rcases row n d' hn with ⟨rfl, rfl⟩ | e
    · exact hsafe text hc ht
    · exact hE.reservedSafe n d' text e hc ht
  · rw [hres'] at hr
    rw [hnames]
    exact hE.reservedNamed text n ht hr
  · rw [hnames]
    rcases row n d' hn with ⟨rfl, -⟩ | e
    · exact hnamed
    · exact hE.rowsNamed n d' e
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hquot q hk'
    · exact hE.quotKind n d' q e hk'

/-- `inductive::install_rules` loop (`inductive.rs:1734-1739`): the full recursor rows replace their
rule-free ones, keeping the environment invariant. -/
theorem install_rules_loop_ok {t : term.Terms} {ctx : synthetic.Context} :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp res : parse.Input),
      inductive.install_rules_loop iter inp = ok res →
      ∀ rows, EnvOK t inp.env ctx rows → (∀ d ∈ sliceRest iter, RowOK t inp.env d) →
      res = { inp with env := res.env } ∧ res.env.names = inp.env.names ∧ res.env.name_map = inp.env.name_map ∧
        res.env.name_keys = inp.env.name_keys ∧ res.env.name_intern = inp.env.name_intern ∧ EnvOK t res.env ctx ((sliceRest iter).foldl (fun r d => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp res h rows hE hrows
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨rfl, rfl, rfl, rfl, rfl, hE⟩
  | some d =>
    have hcons : sliceRest iter = d :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    simp only at h
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd1
    subst d1
    obtain ⟨inp1, hrep, h⟩ := bind_eq_ok h
    have hrow := hrows d (by rw [hcons]; exact List.mem_cons_self)
    obtain ⟨hE1, hinp1⟩ := EnvOK.replace hE hrep hrow
    obtain ⟨-, hnames, hmap, hkeys, hint, -⟩ := replace_rows hE.table hrep
    obtain ⟨hres, hn2, hm2, hk2, hi2, hE2⟩ := ih iter1 inp1 res h _ hE1 (fun d' hd' => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrows d' (by rw [hcons]; exact List.mem_cons_of_mem _ hd')
      exact ⟨h1, h2, h3, h4, h5, fun text hc ht => h6 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h7,
        h8⟩)
    rw [hcons, List.foldl_cons]
    refine ⟨?_, by rw [hn2, hnames], by rw [hm2, hmap], by rw [hk2, hkeys], by rw [hi2, hint], hE2⟩
    rw [hres, hinp1]

/-- `inductive::install_rules` (`inductive.rs:1734-1739`): the full recursor rows replace their rule-free
ones and the checking store is reset. -/
theorem install_rules_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {recs : Slice env.Decl} {rows : U32 → Option env.Decl}
    (h : inductive.install_rules inp recs = ok inp') (hE : EnvOK t inp.env ctx rows)
    (hrows : ∀ d ∈ recs.val, RowOK t inp.env d) :
    inp'.t = inp.t ∧ inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      nbe.Store.Insts.CoreDefaultDefault.default = ok inp'.checks ∧
      EnvOK t inp'.env ctx (recs.val.foldl (fun r d => Function.update r d.name (some d)) rows) ∧
      inp' = { inp with env := inp'.env, checks := inp'.checks } := by
  unfold inductive.install_rules at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨inp1, hloop, h⟩ := bind_eq_ok h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hres, hn, hm, hk, hi, hE2⟩ := install_rules_loop_ok _ inp inp1 hloop rows hE (by simpa [sliceRest] using hrows)
  exact ⟨by rw [hres], hn, hm, hk, hi, hst, by simpa [sliceRest] using hE2, by rw [hres]⟩

theorem declare_loop_frame :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter inp = ok res → res.1 = .Ok () → ∀ rows, EnvRows inp.env rows →
        res.2 = { inp with env := res.2.env } ∧ res.2.env.names = inp.env.names ∧
          res.2.env.name_map = inp.env.name_map ∧ res.2.env.name_keys = inp.env.name_keys ∧
          res.2.env.name_intern = inp.env.name_intern ∧
          ∀ (n : U32) (d0 : env.Decl), rows n = some d0 → n ∉ (sliceRest iter).map (·.name) := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h hok rows hrows
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hnx, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at hnx; simp at hnx
    rw [hnil]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ h => by cases h⟩
  | some d =>
    simp only at h
    obtain ⟨d1, hd1, hA⟩ := bind_eq_ok h
    obtain ⟨⟨r, e⟩, hins, hB⟩ := bind_eq_ok hA
    try simp only [Aeneas.Std.uncurry_apply_pair] at hB
    have := decl_clone_eq hd1
    subst d1
    cases r with
    | Err _ => cases Result.ok_injective hB; cases hok
    | Ok u =>
      cases u
      obtain ⟨hnone, htab, hn, hm, hk, hint⟩ := env_insert_rows hrows hins
      obtain ⟨h1, h2, h3, h4, h4', h5⟩ := ih iter1 { inp with env := e } res hB hok _ htab
      have hcons : sliceRest iter = d :: sliceRest iter1 := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at hnx; simp at hnx
        | cons x xs => rw [hr] at hnx hrest; simp at hnx; rw [hnx, hrest]; rfl
      refine ⟨by rw [h1], by rw [h2]; exact hn, by rw [h3]; exact hm, by rw [h4]; exact hk, by rw [h4']; exact hint,
        fun n d0 hn0 => ?_⟩
      have hne : n ≠ d.name := fun he => by rw [he, hnone] at hn0; cases hn0
      rw [hcons, List.map_cons, List.mem_cons, not_or]
      exact ⟨hne, h5 n d0 ((Function.update_of_ne hne _ rows).trans hn0)⟩

/-- `inductive::declare` (`inductive.rs:3014-3019`): admissible rows are installed in order, keeping
the environment invariant, and only the environment changes. -/
theorem declare_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input} {decls : Slice env.Decl}
    {rows : U32 → Option env.Decl}
    (h : inductive.declare inp decls = ok (.Ok (), inp')) (hE : EnvOK t inp.env ctx rows)
    (hrows : ∀ d ∈ decls.val, RowOK t inp.env d) :
    inp' = { inp with env := inp'.env } ∧ inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → n ∉ decls.val.map (·.name)) ∧
      EnvOK t inp'.env ctx (decls.val.foldl (fun r d => Function.update r d.name (some d)) rows) := by
  unfold inductive.declare at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨h1, h2, h3, h4, h4', h5⟩ := declare_loop_frame _ inp _ h rfl rows hE.table
  exact ⟨h1, h2, h3, h4, h4', by simpa [sliceRest] using h5, by simpa using declare_loop_envOK _ inp _ h rfl rows hE (by simpa using hrows)⟩

#print axioms declare_ok

#print axioms without_rules_val
#print axioms install_rules_ok
#print axioms EnvOK.replace

end Layered.Check
