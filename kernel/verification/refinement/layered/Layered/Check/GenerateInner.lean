import Layered.Check.RecursorDeclarations
import Layered.Check.EnvOps
import Layered.Check.PackageVerdicts
import Layered.Check.MapJournal
import Layered.Check.ArcLaw

/-!
# Generating a Block (`inductive.rs`: `generate_inner`)

The phases of `generate_inner` on a block without nested occurrences: the type formers and the
constructors' parameter domains are checked, the formers and the constructors are declared, the
recursors are generated and declared, and their computation rules installed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {scope : CheckScope} {rows : U32 → Option env.Decl}

/-! ### `check_ctor_param_domains` -/

/-- The closure of `inductive.rs:check_ctor_param_domains`: below `np` binders it returns the next
parameter after typing the binder's domain and converting it with the parameter's type; at `np` it
stops the walk. -/
theorem param_domains_closure_ok {G : Ghost} {Δ : Ctx} {np : Usize} {params : Slice U32} {c0 : inductive.Ctor}
    {ck ck' : check.Checker} {count : Usize} {a b : U32} {o : Option U32} {s' : inductive.check_ctor_param_domains.closure}
    (h : inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      (np, params, c0) (ck, count, a, b) = Result.ok (.Ok o, ck', s'))
    (hinv : Inv (scopedEngineWorld scope ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) :
    s' = (np, params, c0) ∧ ck'.gadgets = ck.gadgets ∧ ∃ G', QuotePost scope rows G Δ ck.en ck'.en G' ∧
      (count = np → o = none) ∧ (count ≠ np → ∃ p, params.val[count.val]? = some p ∧ o = some p) := by
  erw [inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_def] at h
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
      have hq0 : ∃ G0, QuotePost scope rows G Δ ck.en ckB.en G0 ∧ ckB.gadgets = ck.gadgets := by
        split at hs1
        · obtain ⟨⟨r0, ckI⟩, hinf, hs1'⟩ := bind_eq_ok hs1
          cases r0 with
          | Err _ => cases Result.ok_injective hs1'
          | Ok _ =>
            cases Result.ok_injective hs1'
            obtain ⟨G0, hq0, hckI, -⟩ := infer_sort_post hinv ho hinf
            exact ⟨G0, hq0, (congrArg check.Checker.gadgets hckI).trans rfl⟩
        · cases Result.ok_injective hs1
          exact ⟨G, QuotePost.refl hinv ho, rfl⟩
      obtain ⟨G0, hq0, hgB⟩ := hq0
      simp only at h
      obtain ⟨⟨rd, ckD⟩, hdq, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases rd with
      | Err _ => cases Result.ok_injective h
      | Ok bv =>
        cases bv with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          unwind h
          cases Result.ok_injective h
        | true =>
          simp only [↓reduceIte] at h
          have h' := Result.ok_injective h
          simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
          obtain ⟨rfl, rfl, rfl⟩ := h'
          obtain ⟨G3, -, -, hp3, hckD, -, -, -⟩ := checker_defeq_true (scopedEngineWorld scope ckB.en) hq0.inv hdq
          exact ⟨rfl, ((congrArg check.Checker.gadgets hckD).trans rfl).trans hgB, G3, hq0.trans (QuotePost.of_engine hq0.outer hp3), fun heq => absurd heq hne,
            fun _ => ⟨p, Layered.Nbe.slice_index_usize_eq hp, rfl⟩⟩


/-- `Checker::telescope` with the closure of `check_ctor_param_domains`: an accepted walk over a
constructor type keeps the checker invariant. -/
theorem param_domains_tele_loop_ok (np : Usize) (params : Slice U32) (c0 : inductive.Ctor) :
    ∀ (self : check.Checker) (next : inductive.check_ctor_param_domains.closure) (values : alloc.vec.Vec U32)
      (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = Result.ok out → next = (np, params, c0) →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (scopedEngineWorld scope self.en) G Δ self.en → OuterOK rows self.en →
        ∀ rb, RawTermDenotes (termCell self.en.t.scope) body rb →
      ∀ pqs, List.Forall₂ (VarOK self.en.t.scope self.en.locals) params.val pqs →
      ∀ m, m ≤ params.val.length → values.val = params.val.take m →
      ck'.gadgets = self.gadgets ∧ ∃ G', QuotePost scope rows G Δ self.en ck'.en G' := by
  partial_induct check.Checker.telescope_loop
  intro loop ih self next values body out h hnext vs rest ck' hout G Δ hinv ho rb hrb pqs hps m hm hvals
  subst next hout
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨nv, hview, h⟩ := bind_eq_ok h
  obtain ⟨n, hcell⟩ := rawTermDenotes_cell hrb
  have node := view_node_cell ho.store.terms.store.packed ho.store.terms.store.extra hview hcell
  have hdv : (alloc.vec.Vec.deref values).val = params.val.take m := by
    rw [← hvals]; simp [alloc.vec.Vec.deref]
  have hlen : values.val.length = m := by rw [hvals]; simp; omega
  have hargs : List.Forall₂ (RawTermDenotes (termCell self.en.t.scope)) (alloc.vec.Vec.deref values).val
      ((pqs.take m).map fun q => RawTerm.free q.1) := by
    rw [hdv]; exact varOK_args (forall₂_take' m hps)
  have hloc : (alloc.vec.Vec.deref values).val ≠ [] → self.en.locals.val ≠ [] := by
    intro hne hnil
    rw [hdv] at hne
    obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨q, _, hq⟩ := List.Forall₂.mem_left hps (List.mem_of_mem_take (by rw [hp]; exact List.mem_cons_self))
    have := hq.lt_len
    rw [hnil] at this
    simp at this
  cases nv with
  | Pi a b =>
    change n = .Pi a b at node
    subst n
    obtain ⟨ra, rb1, rfl, hra, hrb1⟩ := raw_inv hcell hrb
    obtain ⟨⟨d, t⟩, hsm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hqS, -⟩ := subst_many_post hinv ho hloc hra hargs hsm
    obtain ⟨⟨⟨r, self1⟩, next1⟩, hcm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r3, ck3, s3⟩, ho3c, hcm⟩ := bind_eq_ok hcm
    have hcm' := Result.ok_injective hcm
    simp only [Prod.mk.injEq] at hcm'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcm'
    cases r3 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok o =>
      obtain ⟨rfl, hg3, G1, hq1, hnone, hsome⟩ := param_domains_closure_ok ho3c hqS.inv hqS.outer
      cases o with
      | none =>
        simp only at h
        obtain ⟨⟨rest0, t1⟩, hsm2, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have h' := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
        have hq01 := hqS.trans hq1
        obtain ⟨hqS2, -⟩ := subst_many_post hq1.inv hq1.outer
          (fun hne => by obtain ⟨ad, had⟩ := hq01.locals; rw [had]; simp [hloc hne])
          (hrb.mono hq01.xN.cells) (hargs.imp fun _ _ h => h.mono hq01.xN.cells) hsm2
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
        obtain ⟨hg', G', hq'⟩ := ih _ _ _ _ _ h rfl vs rest ck' rfl G1 Δ hq1.inv hq1.outer rb1
          (hrb1.mono hq01.xN.cells) pqs (hps.imp fun _ _ hv => hv.grow hq01.xN hq01.locals) (m + 1) (by omega)
          (by rw [hv1v, hvals, List.take_add_one, List.getElem?_eq_getElem hlt, hpe]; rfl)
        exact ⟨hg'.trans hg3, G', hq01.trans hq'⟩
  | _ =>
    obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    obtain ⟨hqS, -⟩ := subst_many_post hinv ho hloc hrb hargs hsm
    exact ⟨rfl, G, hqS⟩

/-- `inductive::check_ctor_param_domains` loop (`inductive.rs:1131-1150`): every constructor's walk
keeps the checker invariant. -/
theorem check_ctor_param_domains_loop_ok (params : Slice U32) (np : Usize) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (ck : check.Checker)
      (out : (core.result.Result Unit (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.check_ctor_param_domains_loop params iter ck np = Result.ok out →
      ∀ ck', out = (.Ok (), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (scopedEngineWorld scope ck.en) G Δ ck.en → OuterOK rows ck.en → (∀ c ∈ sliceRest iter, c.d.ty.val < termLen ck.en.t.scope) →
      ∀ pqs, List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs →
      ck'.gadgets = ck.gadgets ∧ ∃ G', QuotePost scope rows G Δ ck.en ck'.en G' := by

  partial_induct inductive.check_ctor_param_domains_loop
  intro loop ih iter ck out h ck' hout G Δ hinv ho htys pqs hps
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨rfl, G, QuotePost.refl hinv ho⟩
  | some c =>
    simp only at h
    obtain ⟨⟨r, ck1⟩, htel, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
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
      erw [check.Checker.telescope.eq_def] at htel
      obtain ⟨hg1, G1, hq1⟩ := param_domains_tele_loop_ok np params c ck _ _ _ _ htel rfl vs rest ck1 rfl G Δ hinv ho
        rc hrc pqs hps 0 (Nat.zero_le _) (by simp [alloc.vec.Vec.new])
      obtain ⟨hg', G', hq'⟩ := ih iter1 ck1 _ h ck' rfl G1 Δ hq1.inv hq1.outer
        (fun c' hc' => lt_of_lt_of_le (htys c' (by rw [hrest] at hc'; exact List.mem_of_mem_tail hc'))
          (arenaLen_le_of_extends ho.store.terms.store.packed hq1.outer.store.terms.store.packed hq1.xN.packed))
        pqs (hps.imp fun _ _ hv => hv.grow hq1.xN hq1.locals)
      exact ⟨hg'.trans hg1, G', hq1.trans hq'⟩

/-- `inductive::check_ctor_param_domains` (`inductive.rs:1131-1150`) keeps the checker invariant. -/
theorem check_ctor_param_domains_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ctors : Slice inductive.Ctor}
    {params : Slice U32} {np : Usize}
    (h : inductive.check_ctor_param_domains ck ctors params np = Result.ok (.Ok (), ck'))
    (hinv : Inv (scopedEngineWorld scope ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (htys : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck.en.t.scope)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs) :
    ck'.gadgets = ck.gadgets ∧ ∃ G', QuotePost scope rows G Δ ck.en ck'.en G' := by
  unfold inductive.check_ctor_param_domains at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact check_ctor_param_domains_loop_ok params np _ ck _ h ck' rfl G Δ hinv ho
    (by simpa [sliceRest] using htys) pqs hps


/-- `inductive::check_formers_and_domains` (`inductive.rs:979-989`): the type formers are certified
as `check_type_formers_ok` states, read after the constructors' parameter domains are checked. -/
theorem check_formers_and_domains_ok {G : Ghost} {Δ : Ctx} {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    {out : (core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) ×
      check.Checker × alloc.vec.Vec U32}
    (hinv : Inv (scopedEngineWorld scope ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (htys : ∀ ind ∈ inds.val, ind.d.ty.val < termLen ck.en.t.scope)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck.en.t.scope)
    (hcls : ∀ ind ∈ inds.val, RawScoped ck.en.t.scope ind.d.ty (fun _ => False))
    (hparams : params.val = []) (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (h : inductive.check_formers_and_domains ck inds ctors np params = Result.ok out) :
    ∀ res ils, out.1 = .Ok (res, ils) →
      ∃ G' ul, QuotePost scope rows G Δ ck.en out.2.1.en G' ∧ LvlEval (arenaCell out.2.1.en.t.u.levels) res ul ∧
        (∀ ind ∈ inds.val,
          FormerCert (scopedEngineWorld scope out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2 np.val
            ind.d.ty (np.val + ind.indices.val) ul) ∧
        (∃ pqs, OpenedRun out.2.1.en.t.scope out.2.1.en.locals out.2.2.val pqs ∧
          TeleScoped (fun _ => False) pqs ∧
          (∀ bytes, (∀ ind ∈ inds.val, RawLit bytes ck.en.t.scope ind.d.ty) →
            (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit bytes ck.en.t.scope root) →
            ∀ q ∈ pqs, ¬ RawHasLit (strGate bytes) q.2) ∧
          (inds.val ≠ [] → ValueFree out.2.1.en.locals pqs)) ∧
        GadgetsInv out.2.1.en.t rows out.2.1.gadgets ∧ (∀ g, ck.gadgets = some g → out.2.1.gadgets = some g) ∧
        (inds.val ≠ [] → out.2.2.val.length = np.val) ∧ ils.val.length = inds.val.length ∧
        (∀ s (hs : s < inds.val.length), ∃ xs, xs.length = np.val + (inds.val[s]'hs).indices.val ∧
            ∃ l, (s = 0 → l = res) ∧ FormerCertCleanAt (scopedEngineWorld scope out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2 (inds.val[s]'hs).d.ty np.val xs ul l ∧
            (∀ k (hk : k < xs.length) xi, termCell out.2.1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
              ∀ ty val, out.2.1.en.locals.val[xi.val]? = some (ty, val) → val = none) ∧
            ∀ k (hk : k < xs.length), BinderPolarity (scopedEngineWorld scope out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets
              (decide (s = 0)) np.val k (xs[k]'hk)) ∧
        (∀ i0, inds.val[0]? = some i0 → (i0.is_impredicative = true → ul = Lvl.zero) ∧
          ∀ ind ∈ inds.val, ind.is_impredicative = i0.is_impredicative ∧ ind.has_large_elim = i0.has_large_elim) := by

  intro res ils hout
  unfold inductive.check_formers_and_domains at h
  obtain ⟨⟨r, ck1, params1⟩, htf, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r with
  | Err _ => cases Result.ok_injective h; cases hout
  | Ok v =>
    simp only at h
    obtain ⟨⟨r1, ck2⟩, hpd, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r1 with
    | Err _ => cases Result.ok_injective h; cases hout
    | Ok _ =>
      cases Result.ok_injective h
      obtain ⟨G1, ul, hq1, hres, hall, ⟨pqs, hrun, hTP, hlitP, hvfP⟩, hgI1, hmono1, hlen, hils, hallC, hflags⟩ :=
        check_type_formers_ok hinv ho htys hcls hparams hgI htf res ils hout
      have hq01 := hq1
      obtain ⟨hg2, G2, hq2⟩ := check_ctor_param_domains_ok hpd hq1.inv hq1.outer
        (fun c hc => lt_of_lt_of_le (hctys c hc)
          (arenaLen_le_of_extends ho.store.terms.store.packed hq1.outer.store.terms.store.packed hq1.xN.packed))
        (by simpa [alloc.vec.Vec.deref] using hrun.1)
      refine ⟨G2, ul, hq1.trans hq2, LvlEval.mono hq2.xL hres, fun ind hind => (hall ind hind).mono hq2.wx
        hq2.ghost.locals hq2.xN hq2.xL hq2.locals (List.prefix_refl _) (fun g0 h0 => hg2.trans h0),
        ⟨pqs, hrun.grow hq2.xN hq2.locals, hTP, hlitP, fun hne => (hvfP hne).grow hq2.locals fun q hq => by
          obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hrun.1 _ hq
          exact hv.lt_len⟩, by rw [hg2]; exact hgI1.mono hq2.xN hq2.xL,
        fun g0 h0 => hg2.trans (hmono1 g0 h0), hlen, hils, fun s hs => ?_, hflags⟩
      obtain ⟨xs, hl, l, hlvl, hc, hvf, hpol⟩ := hallC s hs
      exact ⟨xs, hl, l, hlvl, hc.mono hq2.wx hq2.ghost.locals hq2.xN hq2.xL hq2.locals (List.prefix_refl _)
        (fun g0 h0 => hg2.trans h0), binders_valueFree_grow hvf hc.binder_cells hq2.xN hq2.locals,
        fun k hk => (hpol k hk).mono hq2.wx hq2.ghost.locals hq2.xN hq2.locals (fun g0 h0 => hg2.trans h0)⟩



/-! ### `has_recursive_ctor` -/

/-- The domains of the Π binders a term starts with. -/
def piDoms : RawTerm → List RawTerm
  | .pi a b => a :: piDoms b
  | _ => []

private theorem has_recursive_ctor_binders_decoded (t : term.Terms) :
    ∀ (todo : alloc.vec.Vec U32) (ty : U32) (out : alloc.vec.Vec U32),
      inductive.has_recursive_ctor_loop0_loop0 t todo ty = Result.ok out → TermStoreWF t.scope →
      (∀ h ∈ todo.val, h ∈ out.val) ∧
      (∀ raw, RawTermDenotes (termCell t.scope) ty raw → ∀ a ∈ piDoms raw,
        ∃ h ∈ out.val, RawTermDenotes (termCell t.scope) h a) ∧
      ((∀ x ∈ todo.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw) →
        (∃ raw, RawTermDenotes (termCell t.scope) ty raw) →
        ∀ x ∈ out.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw) := by
  partial_induct inductive.has_recursive_ctor_loop0_loop0
  intro loop ih todo ty out h hw
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨nv, hview, h⟩ := bind_eq_ok h
  cases nv with
  | Pi a b =>
    obtain ⟨todo1, hpush, h⟩ := bind_eq_ok h
    have vals := Layered.Nbe.vec_push hpush
    obtain ⟨hkeep, hdoms, hdecoded⟩ := ih todo1 b out h hw
    have readPi {raw} (hr : RawTermDenotes (termCell t.scope) ty raw) :
        ∃ ra rb, raw = .pi ra rb ∧ RawTermDenotes (termCell t.scope) a ra ∧
          RawTermDenotes (termCell t.scope) b rb := by
      obtain ⟨n, hn⟩ := rawTermDenotes_cell hr
      have hn' := view_node_cell hw.packed hw.extra hview hn
      subst n
      exact raw_inv hn hr
    refine ⟨fun x hx => hkeep x (vals ▸ List.mem_append_left _ hx), ?_, ?_⟩
    · intro raw hr dom hdom
      obtain ⟨ra, rb, rfl, ha, hb⟩ := readPi hr
      simp only [piDoms, List.mem_cons] at hdom
      rcases hdom with rfl | hd
      · exact ⟨a, hkeep a (by rw [vals]; simp), ha⟩
      · exact hdoms rb hb dom hd
    · intro hin hty
      obtain ⟨raw, hr⟩ := hty
      obtain ⟨ra, rb, _, ha, hb⟩ := readPi hr
      refine hdecoded (fun x hx => ?_) ⟨rb, hb⟩
      rw [vals, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hin x hx
      · exact ⟨ra, ha⟩
  | _ =>
    cases Result.ok_injective h
    refine ⟨fun _ h => h, ?_, fun h _ => h⟩
    intro raw hr dom hdom
    cases raw <;> simp only [piDoms, List.not_mem_nil] at hdom
    cases hr
    have hn := view_node_cell hw.packed hw.extra hview ‹_›
    simp only [reduceCtorEq, and_false, false_and, exists_false] at hn

private theorem has_recursive_ctor_domains_decoded (t : term.Terms) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (todo out : alloc.vec.Vec U32),
      inductive.has_recursive_ctor_loop0 iter t todo = Result.ok out → TermStoreWF t.scope →
      (∀ h ∈ todo.val, h ∈ out.val) ∧
      (∀ c ∈ sliceRest iter, ∀ raw, RawTermDenotes (termCell t.scope) c.d.ty raw → ∀ a ∈ piDoms raw,
        ∃ h ∈ out.val, RawTermDenotes (termCell t.scope) h a) ∧
      ((∀ x ∈ todo.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw) →
        (∀ c ∈ sliceRest iter, ∃ raw, RawTermDenotes (termCell t.scope) c.d.ty raw) →
        ∀ x ∈ out.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw) := by
  partial_induct inductive.has_recursive_ctor_loop0
  intro loop ih iter todo out h hw
  obtain ⟨⟨item, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hhead, htail⟩ := slice_next_rest hnext
  cases hr : sliceRest iter with
  | nil =>
    simp only [hr, List.head?_nil] at hhead
    subst item
    cases Result.ok_injective h
    exact ⟨fun _ h => h, by simp, fun h _ => h⟩
  | cons c cs =>
    simp only [hr, List.head?_cons, List.tail_cons] at hhead htail
    subst item
    obtain ⟨todo1, hbind, h⟩ := bind_eq_ok h
    obtain ⟨hkeep, hdoms, hdecoded⟩ := has_recursive_ctor_binders_decoded t _ _ _ hbind hw
    obtain ⟨hkeep', hdoms', hdecoded'⟩ := ih iter1 todo1 out h hw
    refine ⟨fun x hx => hkeep' x (hkeep x hx), ?_, ?_⟩
    · intro c' hc raw hraw a ha
      rcases List.mem_cons.mp hc with rfl | hc
      · obtain ⟨x, hx, hrx⟩ := hdoms raw hraw a ha
        exact ⟨x, hkeep' x hx, hrx⟩
      · exact hdoms' c' (by rwa [htail]) raw hraw a ha
    · intro htodo hctors
      exact hdecoded' (hdecoded htodo (hctors _ List.mem_cons_self)) (fun c' hc' =>
        hctors c' (List.mem_cons_of_mem _ (by rwa [htail] at hc')))

/-- `inductive::has_recursive_ctor` (`inductive.rs:1179-1186`): when it reports no recursive
constructor, no leading Π domain of any constructor type has an occurrence of `names`. Every constructor type denotes
a term: the walk starts from all of them, and `view_node` reads a literal or constant tag without decoding it. -/
theorem has_recursive_ctor_false {t : term.Terms} {ev : env.Environment}
    {ctors : Slice inductive.Ctor} {names : Slice U32} (hw : TermStoreWF t.scope)
    (hden : ∀ c ∈ ctors.val, ∃ raw, RawTermDenotes (termCell t.scope) c.d.ty raw)
    (h : inductive.has_recursive_ctor t ev ctors names = Result.ok false) :
    ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (termCell t.scope) c.d.ty raw → ∀ a ∈ piDoms raw,
      ¬ Occ names.val (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok true)
          (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok true)
          (inductive.literal_has_occ ev (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES) names = Result.ok true) a := by
  unfold inductive.has_recursive_ctor at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨todo, hcollect, h⟩ := bind_eq_ok h
  obtain ⟨-, hdoms, hdecoded⟩ := has_recursive_ctor_domains_decoded t _ _ _ hcollect hw
  obtain ⟨empty, hempty, h⟩ := bind_eq_ok h
  intro c hc raw hr a ha
  obtain ⟨e, he, hre⟩ := hdoms c (by simpa [sliceRest] using hc) raw hr a ha
  cases empty
  · have den : ∀ x ∈ todo.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw :=
      hdecoded (by simp [alloc.vec.Vec.new]) (by simpa [sliceRest] using hden)
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨seen, hs, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, todo', seen'⟩, hwalk, h⟩ := bind_eq_ok h
    have hb : b = false := Result.ok_injective h
    exact has_occ_walk_false hw hs hwalk hb den he hre
  · have hn : todo.val = [] := by
      unfold alloc.vec.Vec.is_empty at hempty
      simpa using Result.ok_injective hempty
    simp [hn] at he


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
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk; exact hf
  · intro _ hk; cases hk

/-- `inductive::declare_constructors` loop (`inductive.rs:3002-3013`): the constructor rows are
installed in order and keep the environment invariant. -/
theorem declare_constructors_loop_ok (np : Usize) {t : term.Terms} {ctx : synthetic.Context} :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_constructors_loop iter inp np = Result.ok res → res.1 = .Ok () →
      ∀ rows, EnvOK t inp.env ctx rows →
      (∀ c ∈ sliceRest iter, DeclFacts t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32) →
      res.2 = { inp with env := res.2.env, context := res.2.context, generations := res.2.generations } ∧
      (ContextProgress res.2 inp ∧ res.2.context.«opaque» = inp.context.«opaque») ∧
      res.2.env.names = inp.env.names ∧
        res.2.env.name_map = inp.env.name_map ∧ res.2.env.name_keys = inp.env.name_keys ∧
        res.2.env.name_intern = inp.env.name_intern ∧
        (∀ (n : U32) (d : env.Decl), rows n = some d → ((sliceRest iter).foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name
          (some (ctorRow np c))) rows) n = some d) ∧
        EnvOK t res.2.env ctx ((sliceRest iter).foldl (fun r c => Function.update r c.d.name
          (some (ctorRow np c))) rows) ∧
        (EnvOK t inp.env inp.context rows → EnvOK t inp.env synthetic.Context.LIVE rows →
          EnvOK t res.2.env res.2.context ((sliceRest iter).foldl
          (fun r c => Function.update r c.d.name (some (ctorRow np c))) rows)) := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter inp res h hok rows hE hcs
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨rfl, ⟨ContextProgress.refl _, rfl⟩, rfl, rfl, rfl, rfl, fun _ _ h => h, hE, fun h _ => h⟩
  | some c =>
    simp only at h
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd
    subst this
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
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
      obtain ⟨hrec, hprog⟩ := insert_decl_frame hins
      have hins' := insert_decl_env hins
      have hE' := hE.insert hins' hrow
      obtain ⟨hnone, -, hnames, hmap, hkeys, hint⟩ := env_insert_rows hE.table hins'
      obtain ⟨ihrec, ihprog, hn2, hm2, hk2, hi2, hsub2, ihplain, ihcond⟩ := ih iter1 input1 res h hok _ hE' (fun c' hc' => by
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hcs c' (by rw [hcons]; exact List.mem_cons_of_mem _ hc')
        exact ⟨⟨h1, fun text hc ht => h2 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3⟩, h4⟩)
      rw [hcons, List.foldl_cons]
      exact ⟨by rw [ihrec, hrec], ⟨ihprog.1.trans hprog, ihprog.2.trans (insert_decl_visibility hins)⟩, by rw [hn2]; exact hnames,
        by rw [hm2]; exact hmap, by rw [hk2]; exact hkeys, by rw [hi2]; exact hint,
        fun n d hn => by
          have hnone' : rows c.d.name = none := hnone
          have hne : n ≠ c.d.name := fun he => by rw [he, hnone'] at hn; cases hn
          apply hsub2 n d
          rw [Function.update_of_ne hne]
          exact hn,
        ihplain, fun hEc hLc => ihcond (insert_decl_envOK_context hins hrow hEc hLc) (hLc.insert hins' hrow)⟩

/-- `inductive::declare_constructors` (`inductive.rs:3002-3013`). -/
theorem declare_constructors_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {ctors : Slice inductive.Ctor} {np : Usize} {rows : U32 → Option env.Decl}
    (h : inductive.declare_constructors inp ctors np = Result.ok (.Ok (), inp')) (hE : EnvOK t inp.env ctx rows)
    (hcs : ∀ c ∈ ctors.val, DeclFacts t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32) :
    inp' = { inp with env := inp'.env, context := inp'.context, generations := inp'.generations } ∧
      (ContextProgress inp' inp ∧ inp'.context.«opaque» = inp.context.«opaque») ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      (∀ (n : U32) (d : env.Decl), rows n = some d → (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c))) rows) n
        = some d) ∧
      EnvOK t inp'.env ctx (ctors.val.foldl (fun r c => Function.update r c.d.name (some (ctorRow np c))) rows) ∧
        (EnvOK t inp.env inp.context rows → EnvOK t inp.env synthetic.Context.LIVE rows →
          EnvOK t inp'.env inp'.context
          (ctors.val.foldl (fun r c => Function.update r c.d.name (some (ctorRow np c))) rows)) := by
  unfold inductive.declare_constructors at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  simpa [sliceRest] using declare_constructors_loop_ok np _ inp _ h rfl rows hE (by simpa [sliceRest] using hcs)


theorem try_get_cell {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α} {i : Usize} {x : α}
    (h : verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (some x)) : arenaCell a i.val = some x := by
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
    have h' : verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a (Usize.ofNatCore i.val (by
        have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
          simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
          have : 0 < 2 ^ System.Platform.numBits := by positivity
          omega
        omega)) = Result.ok (some x) := by rw [hEq]; exact h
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
      inductive.ctors_of_loop iter induct names = Result.ok out →
      out.val = names.val ++ ((sliceRest iter).filter fun c => decide (c.induct = induct)).map (·.d.name) := by
  partial_induct inductive.ctors_of_loop
  intro loop ih iter names out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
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
    (h : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 v1 v2 = Result.ok false) : v1.val = v2.val := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne at h
  split at h
  · rename_i hlen
    have hu : ∀ x y : U32, core.cmp.PartialEqU32.ne x y = Result.ok (!decide (x = y)) := fun _ _ => rfl
    have key : ∀ (xs ys : List U32), xs.length = ys.length →
        List.anyM (fun x => match x with | (x0, x1) => core.cmp.PartialEqU32.ne x0 x1) (xs.zip ys) = Result.ok false →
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
              (xs.zip ys)) = Result.ok false at hany
          rw [hu x y, bind_tc_ok] at hany
          by_cases hxy : x = y
          · subst hxy
            simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hany
            rw [ih ys (by simpa using hl) hany]
          · simp only [hxy, decide_false, Bool.not_false, ↓reduceIte] at hany
            have hp : (pure true : Result Bool) = Result.ok true := rfl
            rw [hp] at hany
            exact absurd (Result.ok_injective hany) (by decide)
    exact key _ _ (by simpa [alloc.vec.Vec.length] using hlen) h
  · cases Result.ok_injective h

/-- The row `declare_checked_inductives` installs for the family `ik.1` with index level `ik.2`. -/
def IndRow (np : Usize) (recursive : Bool) (names : Slice U32) (result : U32) (ik : inductive.Ind × U32)
    (d : env.Decl) : Prop :=
  ∃ (nv : alloc.vec.Vec U32) (ident : alloc.sync.Arc env.Identity), nv.val = names.val ∧
    d = { ik.1.d with
      kind := (env.Kind.Inductive np ik.1.indices ik.1.ctors recursive ik.1.nested nv result ik.2
        ik.1.is_impredicative ik.1.is_k ik.1.has_projections ik.1.has_eta ik.1.has_large_elim),
      identity := some ident }

theorem RowOK.indRow {t : term.Terms} {ev : env.Environment} {np : Usize} {recursive : Bool} {names : Slice U32}
    {result : U32} {ik : inductive.Ind × U32} {d : env.Decl} (hd : IndRow np recursive names result ik d)
    (hf : DeclFacts t ev ik.1.d) (hres : result.val < arenaLen t.u.levels) : RowOK t ev d := by
  obtain ⟨nv, ident, -, rfl⟩ := hd
  obtain ⟨hty, hsafe, hname⟩ := hf
  refine ⟨hty, ?_, ?_, ?_, ?_, hsafe, hname, ?_⟩
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hk; cases hk; exact hres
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
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = Result.ok out →
      ∀ inp', out = .inl inp' →
      ∀ rows, EnvOK t inp.env ctx rows → result.val < arenaLen t.u.levels →
      (∀ i ∈ sliceRest iter.fst, DeclFacts t inp.env i.d) →
      inp' = { inp with env := inp'.env, context := inp'.context, generations := inp'.generations } ∧
      (ContextProgress inp' inp ∧ inp'.context.«opaque» = inp.context.«opaque») ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      (∀ i ∈ (sliceRest iter.fst).take (sliceRest iter.snd).length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      ∃ ds, List.Forall₂ (IndRow i0.params recursive names result) ((sliceRest iter.fst).zip (sliceRest iter.snd)) ds ∧
        (∀ (n : U32) (d0 : env.Decl), rows n = some d0 →
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) n = some d0) ∧
        EnvOK t inp'.env ctx (ds.foldl (fun r d => Function.update r d.name (some d)) rows) ∧
        (EnvOK t inp.env inp.context rows → EnvOK t inp.env synthetic.Context.LIVE rows →
          EnvOK t inp'.env inp'.context
          (ds.foldl (fun r d => Function.update r d.name (some d)) rows)) := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp out h inp' hout rows hE hres hfs
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨i1, index, rfl, hfst, hsnd⟩
  · simp only at h
    cases Result.ok_injective h
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    have ht : (sliceRest iter.fst).take (sliceRest iter.snd).length = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz, ht]
    exact ⟨rfl, ⟨ContextProgress.refl _, rfl⟩, rfl, rfl, rfl, rfl, (fun _ h => by cases h), [], .nil,
      (fun _ _ h => h), hE, fun h _ => h⟩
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
      obtain ⟨kindCtors, kindClone, hs⟩ := bind_eq_ok hs
      rw [vec_clone_ok (fun _ => rfl)] at kindClone
      cases Result.ok_injective kindClone
      obtain ⟨v3, hv3, hs⟩ := bind_eq_ok hs
      have hv3v : v3.val = names.val := by
        have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 names (fun _ _ => rfl)
        rw [hv3, WP.spec_ok] at hsp
        exact (congrArg Slice.val hsp).symm
      obtain ⟨⟨r, input1⟩, hins, hs⟩ := bind_eq_ok hs
      simp only [Aeneas.Std.uncurry_apply_pair] at hs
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
              kind := (env.Kind.Inductive i0.params i1.indices i1.ctors recursive i1.nested v3 result index
                i1.is_impredicative i1.is_k i1.has_projections i1.has_eta i1.has_large_elim),
              identity := some a } := ⟨v3, a, hv3v, rfl⟩
        have hrow := RowOK.indRow hrowd (hfs i1 List.mem_cons_self) hres
        obtain ⟨stepRecord, stepProgress⟩ := insert_decl_frame hins
        have henv := insert_decl_env hins
        have hE' := hE.insert henv hrow
        obtain ⟨hnone, -, hnames, hmap, hkeys, hint⟩ := env_insert_rows hE.table henv
        obtain ⟨hinp, hprogress, hn2, hm2, hk2, hi2, hcs, ds, hds, hsub2, hE2, hcontinue⟩ :=
          ih iter1 input1 _ h inp' rfl _ hE' hres (fun i hi => by
          obtain ⟨h1, h2, h3⟩ := hfs i (List.mem_cons_of_mem _ hi)
          exact ⟨h1, fun text hc ht => h2 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3⟩)
        refine ⟨by rw [hinp, stepRecord], ⟨hprogress.1.trans stepProgress, hprogress.2.trans (insert_decl_visibility hins)⟩, by rw [hn2]; exact hnames, by rw [hm2]; exact hmap, by rw [hk2]; exact hkeys,
          by rw [hi2]; exact hint, fun i hi => ?_, _ :: ds, by rw [hfst, hsnd, List.zip_cons_cons]; exact .cons hrowd hds,
          fun n d hn => ?_, hE2,
          fun hEc hLc => hcontinue (insert_decl_envOK_context hins hrow hEc hLc) (hLc.insert henv hrow)⟩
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


/-- `declare_checked_inductives`' loop stops early only with an error. -/
theorem declare_checked_inductives_loop_err (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (names : Slice U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp : parse.Input) (recursive : Bool) (result : U32)
      (out : _root_.Sum parse.Input ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input)),
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = Result.ok out →
      ∀ r inp', out = .inr (r, inp') → ∃ e, r = .Err e := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp recursive result out h0 r inp' hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  simp only [Aeneas.Std.uncurry_apply_pair] at hA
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
      all_goals cases Result.ok_injective hs
      all_goals exact ⟨_, rfl⟩
    | inr t =>
      obtain ⟨i2, b1, i3, z⟩ := t
      simp only at hA
      exact ih _ _ _ _ _ hA r inp' hout

/-- `inductive::declare_checked_inductives` (`inductive.rs:1198-1233`): the result universe exists,
each family's constructor list is the block's constructors of that family, and the families' rows
are installed, keeping the environment invariant. Reopened: the statement gained the context fields, `ContextProgress` and the `EnvOK` at the continuing context, so the old destructuring no longer applies; old proof: c5154368e0:kernel/verification/refinement/layered/Layered/Check/GenerateInner.lean. Route: the old body, with the two new conjuncts of `declare_checked_inductives_loop_ok` passed through. -/
theorem declare_checked_inductives_ok {ctx : synthetic.Context} {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice U32} {recursive : Bool}
    {result : U32} {index_levels : Slice U32} {rows : U32 → Option env.Decl} {i0 : inductive.Ind}
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result index_levels = Result.ok (.Ok (), inp'))
    (hE : EnvOK inp.t inp.env ctx rows) (hlw : ArenaWF inp.t.u.levels) (hi0 : inds.val[0]? = some i0)
    (hfs : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d) :
    inp' = { inp with env := inp'.env, context := inp'.context, generations := inp'.generations } ∧
      (ContextProgress inp' inp ∧ inp'.context.«opaque» = inp.context.«opaque») ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      result.val < arenaLen inp.t.u.levels ∧
      (∀ i ∈ inds.val.take index_levels.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      ∃ ds, List.Forall₂ (IndRow i0.params recursive names result) (inds.val.zip index_levels.val) ds ∧
        (∀ (n : U32) (d0 : env.Decl), rows n = some d0 →
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) n = some d0) ∧
        EnvOK inp.t inp'.env ctx (ds.foldl (fun r d => Function.update r d.name (some d)) rows) ∧
        (EnvOK inp.t inp.env inp.context rows → EnvOK inp.t inp.env synthetic.Context.LIVE rows →
          EnvOK inp.t inp'.env inp'.context
          (ds.foldl (fun r d => Function.update r d.name (some d)) rows)) := by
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
    have := hlw.some_lt (try_get_cell ho)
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
    obtain ⟨hinp, hprog, hn, hm, hk, hi, hcs, ds, hds, hsub, hE2, hcontinue⟩ := declare_checked_inductives_loop_ok inds ctors names recursive result hi0 _ inp _
      hs inp2 rfl rows hE hres (by simpa [sliceRest] using hfs)
    exact ⟨hinp, hprog, hn, hm, hk, hi, hres, by simpa [sliceRest] using hcs, ds,
      by simpa [sliceRest] using hds, hsub, hE2, hcontinue⟩


/-! ### Explicit flag checks, temporary axiom formers, and `truncate_writes` -/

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
  | byteArray h1 _ => rw [hs] at h1; cases h1
  | unused h1 => rw [hs] at h1; cases h1

theorem intoIter_next_cases {α : Type} {it it' : alloc.vec.into_iter.IntoIter α} {o : Option α}
    (h : alloc.vec.into_iter.IteratorIntoIter.next it = Result.ok (o, it')) :
    (o = none ∧ it.val = []) ∨ ∃ q, o = some q ∧ it.val = q :: it'.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · rename_i heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨rfl, heq⟩
  · rename_i hd tl heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr ⟨hd, rfl, by rw [alloc.vec.Vec.from_val]; exact heq⟩

private theorem init_projs_eta_loop_ok (recursive : Bool) :
    ∀ (iter : core.slice.iter.Iter inductive.Ind)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      inductive.init_projs_eta_loop iter recursive = Result.ok out → out = .Ok () →
      ∀ ind ∈ sliceRest iter,
        (ind.has_projections = true →
          ind.ctors.val.length = 1 ∧ ind.indices.val = 0 ∧ ind.is_impredicative = false) ∧
        (ind.has_eta = true → ind.has_projections = true ∧ recursive = false) := by
  partial_induct inductive.init_projs_eta_loop
  intro loop ih iter out h hok
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    cases hr : sliceRest iter with
    | nil => intro _ hm; cases hm
    | cons _ _ => rw [hr] at ho1; simp at ho1
  | some ind =>
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hcons : sliceRest iter = ind :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    rw [hcons]
    cases hp : ind.has_projections with
    | true =>
      simp only [hp, ↓reduceIte] at h
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h; cases hok
      rename_i hct
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h; cases hok
      rename_i hidx
      cases himp : ind.is_impredicative with
      | true =>
        simp only [himp, ↓reduceIte] at h
        obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h; cases hok
      | false =>
        simp only [himp, Bool.false_eq_true, ↓reduceIte] at h
        cases heta : ind.has_eta with
        | true =>
          simp only [heta, ↓reduceIte] at h
          cases hrec : recursive with
          | true =>
            simp only [hrec, ↓reduceIte] at h
            obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h; cases hok
          | false =>
            simp only [hrec, Bool.false_eq_true, ↓reduceIte] at h
            have htail := ih iter1 out h hok
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · refine ⟨fun _ => ⟨?_, ?_, himp⟩, fun _ => ⟨hp, rfl⟩⟩
              · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hct
                exact congrArg UScalar.val hct
              · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hidx
                exact congrArg UScalar.val hidx
            · simpa [hrec] using htail x hx
        | false =>
          simp only [heta, Bool.false_eq_true, ↓reduceIte] at h
          have htail := ih iter1 out h hok
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨fun _ => ⟨?_, ?_, himp⟩, fun h => by rw [heta] at h; cases h⟩
            · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hct
              exact congrArg UScalar.val hct
            · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hidx
              exact congrArg UScalar.val hidx
          · exact htail x hx
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      cases heta : ind.has_eta with
      | true =>
        simp only [heta, ↓reduceIte] at h
        obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h; cases hok
      | false =>
        simp only [heta, Bool.false_eq_true, ↓reduceIte] at h
        have htail := ih iter1 out h hok
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨(fun h => by rw [hp] at h; cases h), (fun h => by rw [heta] at h; cases h)⟩
        · exact htail x hx

/-- `inductive::init_projs_eta` (`inductive.rs:1248-1270`): validates `has_projections` and `has_eta`
for every member of the block. -/
theorem init_projs_eta_ok {inds : Slice inductive.Ind} {recursive : Bool}
    (h : inductive.init_projs_eta inds recursive = Result.ok (.Ok ())) :
    ∀ ind ∈ inds.val,
      (ind.has_projections = true →
        ind.ctors.val.length = 1 ∧ ind.indices.val = 0 ∧ ind.is_impredicative = false) ∧
      (ind.has_eta = true → ind.has_projections = true ∧ recursive = false) := by
  unfold inductive.init_projs_eta at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  simpa [sliceRest] using init_projs_eta_loop_ok recursive _ _ h rfl

private theorem init_k_target_loop_ok :
    ∀ (iter : core.slice.iter.Iter inductive.Ind)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      inductive.init_k_target_loop iter = Result.ok out → out = .Ok () →
      ∀ ind ∈ sliceRest iter, ind.is_k = false := by
  partial_induct inductive.init_k_target_loop
  intro loop ih iter out h hok
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    cases hr : sliceRest iter with
    | nil => intro _ hm; cases hm
    | cons _ _ => rw [hr] at ho1; simp at ho1
  | some ind =>
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hcons : sliceRest iter = ind :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    rw [hcons]
    cases hk : ind.is_k with
    | true =>
      simp only [hk, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h; cases hok
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      have htail := ih iter1 out h hok
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hk
      · exact htail x hx

/-- `inductive::init_k_target` (`inductive.rs:1273-1296`): validates uniform `is_k` across the block,
and when `i0.is_k = true`, guarantees single family, result level `0`, single zero-field constructor. -/
theorem init_k_target_ok {t : term.Terms} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {result : U32} {i0 : inductive.Ind} (hi0 : inds.val[0]? = some i0)
    (h : inductive.init_k_target t inds ctors result = Result.ok (.Ok ())) :
    (i0.is_k = true →
      inds.val.length = 1 ∧ universe.Terms.level_eq t result 0#u32 = Result.ok true ∧
      i0.ctors.val.length = 1 ∧ ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
    (∀ ind ∈ inds.val, ind.is_k = i0.is_k) := by
  unfold inductive.init_k_target at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hii0 : i = i0 := by
    have := Layered.Nbe.slice_index_usize_eq hi
    rw [show (0#usize : Usize).val = 0 from rfl, hi0] at this
    exact (Option.some.inj this).symm
  subst i
  cases hk : i0.is_k with
  | true =>
    simp only [hk, ↓reduceIte] at h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h
    rename_i hlen
    have hlen1 : inds.val.length = 1 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen
      exact congrArg UScalar.val hlen
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      have hi20 : i2 = i0 := by
        have := Layered.Nbe.slice_index_usize_eq hi2
        rw [show (0#usize : Usize).val = 0 from rfl, hi0] at this
        exact (Option.some.inj this).symm
      subst i2
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h
      rename_i hict
      have hict1 : i0.ctors.val.length = 1 := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hict
        exact congrArg UScalar.val hict
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h
      rename_i hclen
      have hclen1 : ctors.val.length = 1 := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hclen
        exact congrArg UScalar.val hclen
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h
      rename_i hcf
      have hcf0 : c.fields = 0#usize := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hcf
        exact hcf
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hclen1
      have hcEq : ctors.val = [c] := by
        have hg := Layered.Nbe.slice_index_usize_eq hc
        rw [ha] at hg ⊢
        simp only [show (0#usize : Usize).val = 0 from rfl, List.getElem?_cons_zero, Option.some.injEq] at hg
        rw [hg]
      obtain ⟨a0, ha0⟩ := List.length_eq_one_iff.mp hlen1
      have hi0List : inds.val = [i0] := by
        rw [ha0] at hi0 ⊢
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi0
        rw [hi0]
      refine ⟨fun _ => ⟨hlen1, hb, hict1, c, hcEq, hcf0⟩, fun ind hind => ?_⟩
      rw [hi0List, List.mem_singleton] at hind
      rw [hind, hk]
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
    cases Result.ok_injective hiter
    have hrest := init_k_target_loop_ok _ _ h rfl
    have hsval : s.val = inds.val.drop 1 := (slice_range_from_val hs).1
    refine ⟨(fun h => by cases h), fun ind hind => ?_⟩
    cases hinds : inds.val with
    | nil => rw [hinds] at hind; cases hind
    | cons x xs =>
      rw [hinds] at hi0 hind
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi0
      subst hi0
      rcases List.mem_cons.mp hind with rfl | hx
      · exact hk
      · have : ind ∈ sliceRest { slice := s, i := 0 } := by
          simpa only [sliceRest, hsval, hinds, List.drop_succ_cons, List.drop_zero] using hx
        exact hrest ind this

/-- `inductive::check_large_elim` (`inductive.rs:1299-1323`): validates `has_large_elim` on the
block's first type. -/
theorem check_large_elim_ok {t : term.Terms} {inds : Slice inductive.Ind} {result : U32}
    {i0 : inductive.Ind} (hi0 : inds.val[0]? = some i0)
    (h : inductive.check_large_elim t inds result = Result.ok (.Ok ())) :
    i0.has_large_elim = true →
      i0.is_impredicative = false ∧
      (term.Terms.positive t result = Result.ok true ∨
        (inds.val.length = 1 ∧
          (i0.ctors.val.length = 0 ∨
            (i0.ctors.val.length = 1 ∧ (i0.has_eta = true ∨ i0.is_k = true))))) := by
  intro hle
  unfold inductive.check_large_elim at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hii0 : i = i0 := by
    have := Layered.Nbe.slice_index_usize_eq hi
    rw [show (0#usize : Usize).val = 0 from rfl, hi0] at this
    exact (Option.some.inj this).symm
  subst i
  simp only [hle, ↓reduceIte] at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  have hi10 : i1 = i0 := by
    have := Layered.Nbe.slice_index_usize_eq hi1
    rw [show (0#usize : Usize).val = 0 from rfl, hi0] at this
    exact (Option.some.inj this).symm
  subst i1
  cases himp : i0.is_impredicative with
  | true =>
    simp only [himp, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h
  | false =>
    simp only [himp, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true => exact .inl hb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h
      rename_i hgt
      have hlen1 : inds.val.length = 1 := by
        have hpos : 0 < inds.val.length := (List.getElem?_eq_some_iff.mp hi0).1
        have hle1 : inds.val.length ≤ 1 := Nat.le_of_not_gt hgt
        omega
      refine .inr ⟨hlen1, ?_⟩
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      have hi30 : i3 = i0 := by
        have := Layered.Nbe.slice_index_usize_eq hi3
        rw [show (0#usize : Usize).val = 0 from rfl, hi0] at this
        exact (Option.some.inj this).symm
      subst i3
      split at h
      · rename_i h0
        exact .inl (congrArg UScalar.val h0)
      · split at h
        · rename_i h1
          refine .inr ⟨congrArg UScalar.val h1, ?_⟩
          obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
          have hi40 : i4 = i0 := by
            have := Layered.Nbe.slice_index_usize_eq hi4
            rw [show (0#usize : Usize).val = 0 from rfl, hi0] at this
            exact (Option.some.inj this).symm
          subst i4
          cases heta : i0.has_eta with
          | true => exact .inl rfl
          | false =>
            simp only [heta, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
            have hi50 : i5 = i0 := by
              have := Layered.Nbe.slice_index_usize_eq hi5
              rw [show (0#usize : Usize).val = 0 from rfl, hi0] at this
              exact (Option.some.inj this).symm
            subst i5
            cases hk : i0.is_k with
            | true => exact .inr rfl
            | false =>
              simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h
        · obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h

private theorem slice_iter_any_false {α : Type} {f : core.ops.function.FnMut Unit α Bool}
    {p : α → Prop} (hf : ∀ x u, f.call_mut () x = Result.ok (false, u) → p x)
    {s : Slice α} :
    ∀ k (idx : Nat) (it' : core.slice.iter.Iter α), s.val.length - idx ≤ k →
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any f ⟨s, idx⟩ () =
        Result.ok (false, it') →
      ∀ x ∈ s.val.drop idx, p x := by
  intro k idx it' _ h
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any at h
  exact any_false (Q := p) (p0 := ()) slice_pops
    (fun x b u hc => ⟨rfl, fun hb => by subst hb; exact hf x u hc⟩) ⟨s, idx⟩ () it' h rfl

/-- `inductive::check_eta_certified_shape` (`inductive.rs:1329-1340`): whenever any member of the
block has `has_eta = true`, every member has `nested = 0` and every constructor shape entry is `none`. -/
theorem check_eta_certified_shape_ok {inds : Slice inductive.Ind}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    (h : inductive.check_eta_certified_shape inds shapes = Result.ok (.Ok ())) :
    (∃ ind ∈ inds.val, ind.has_eta = true) →
      (∀ ind ∈ inds.val, ind.nested.val = 0) ∧
      (∀ sh ∈ shapes.val, ∀ o ∈ sh.val, o = none) := by
  rintro ⟨indEta, hEtaMem, hEta⟩
  unfold inductive.check_eta_certified_shape at h
  obtain ⟨i0, hi0, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi0
  cases Result.ok_injective hi0
  obtain ⟨⟨b, _⟩, hb, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    have hnone := slice_iter_any_false
      (f := inductive.check_eta_certified_shape.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool)
      (p := fun ind => ind.has_eta = false)
      (fun x _ hc => (Prod.mk.inj (Result.ok_injective hc)).1)
      inds.val.length 0 _ (by omega) hb indEta (by simpa using hEtaMem)
    rw [hnone] at hEta
    cases hEta
  | true =>
    simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    unfold core.slice.Slice.iter at hi1
    cases Result.ok_injective hi1
    obtain ⟨⟨b1, _⟩, hb1, h⟩ := bind_eq_ok h
    cases b1 with
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h
    | false =>
      simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      unfold core.slice.Slice.iter at hi2
      cases Result.ok_injective hi2
      obtain ⟨⟨b2, _⟩, hb2, h⟩ := bind_eq_ok h
      cases b2 with
      | true =>
        simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
        obtain ⟨_, -, h⟩ := bind_eq_ok h; cases Result.ok_injective h
      | false =>
        refine ⟨?_, ?_⟩
        · intro ind hind
          exact slice_iter_any_false
            (f := inductive.check_eta_certified_shape.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0IndBool)
            (p := fun ind => ind.nested.val = 0)
            (fun x _ hc => by
              have hne := (Prod.mk.inj (Result.ok_injective hc)).1
              simp only [bne_eq_false_iff_eq] at hne
              exact congrArg UScalar.val hne)
            inds.val.length 0 _ (by omega) hb1 ind (by simpa using hind)
        · intro sh hsh o ho
          exact slice_iter_any_false
            (f := inductive.check_eta_certified_shape.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0VecOptionPairU32UsizeBool)
            (p := fun sh => ∀ o ∈ sh.val, o = none)
            (fun v _ hc => by
              dsimp only [inductive.check_eta_certified_shape.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0VecOptionPairU32UsizeBool] at hc
              unfold inductive.check_eta_certified_shape.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0VecOptionPairU32UsizeBool.call_mut at hc
              obtain ⟨iv, hiv, hc⟩ := bind_eq_ok hc
              unfold core.slice.Slice.iter at hiv
              cases Result.ok_injective hiv
              obtain ⟨⟨bv, _⟩, hbv, hc⟩ := bind_eq_ok hc
              have hbvF : bv = false := (Prod.mk.inj (Result.ok_injective hc)).1
              subst hbvF
              intro o ho
              exact slice_iter_any_false
                (f := inductive.check_eta_certified_shape.closure_2.closure.Insts.CoreOpsFunctionFnMutTupleShared0OptionPairU32UsizeBool)
                (p := fun o => o = none)
                (fun x _ hcx => by
                  have := (Prod.mk.inj (Result.ok_injective hcx)).1
                  cases x with
                  | none => rfl
                  | some _ => cases this)
                (alloc.vec.Vec.deref v).val.length 0 _ (by omega) hbv o (by simpa [alloc.vec.Vec.deref] using ho))
            shapes.val.length 0 _ (by omega) hb2 sh (by simpa using hsh) o ho

/-- The temporary axiom row `declare_inductive_formers_as_axioms` installs for a family. -/
def axiomRow (i : inductive.Ind) : env.Decl :=
  { i.d with kind := .Axiom, identity := none }

theorem RowOK.axiomRow {t : term.Terms} {ev : env.Environment} {i : inductive.Ind}
    (hf : DeclFacts t ev i.d) : RowOK t ev (axiomRow i) := by
  obtain ⟨hty, hsafe, hname⟩ := hf
  refine ⟨hty, ?_, ?_, ?_, ?_, hsafe, hname, ?_⟩
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk
  · intro _ hk; cases hk

/-- `inductive::declare_inductive_formers_as_axioms` loop (`inductive.rs:1344-1351`): installs each
family as a temporary `.Axiom`, keeping the environment invariant. -/
theorem declare_inductive_formers_as_axioms_loop_ok {t : term.Terms} {ctx : synthetic.Context} :
    ∀ (iter : core.slice.iter.Iter inductive.Ind) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_inductive_formers_as_axioms_loop iter inp = Result.ok res → res.1 = .Ok () →
      ∀ rows, EnvOK t inp.env ctx rows →
      (∀ i ∈ sliceRest iter, DeclFacts t inp.env i.d) →
      res.2 = { inp with env := res.2.env, context := res.2.context, generations := res.2.generations } ∧
      (ContextProgress res.2 inp ∧ res.2.context.«opaque» = inp.context.«opaque») ∧
      res.2.env.names = inp.env.names ∧
        res.2.env.name_map = inp.env.name_map ∧ res.2.env.name_keys = inp.env.name_keys ∧
        res.2.env.name_intern = inp.env.name_intern ∧
        (∀ (n : U32) (d : env.Decl), rows n = some d → ((sliceRest iter).foldl
          (fun (r : U32 → Option env.Decl) (i : inductive.Ind) => Function.update r i.d.name
          (some (axiomRow i))) rows) n = some d) ∧
        EnvOK t res.2.env ctx ((sliceRest iter).foldl (fun r i => Function.update r i.d.name
          (some (axiomRow i))) rows) ∧
        (EnvOK t inp.env inp.context rows → EnvOK t inp.env synthetic.Context.LIVE rows →
          EnvOK t res.2.env res.2.context ((sliceRest iter).foldl
          (fun r i => Function.update r i.d.name (some (axiomRow i))) rows)) := by
  partial_induct inductive.declare_inductive_formers_as_axioms_loop
  intro loop ih iter inp res h hok rows hE hfs
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨rfl, ⟨ContextProgress.refl _, rfl⟩, rfl, rfl, rfl, rfl, fun _ _ h => h, hE, fun h _ => h⟩
  | some i =>
    simp only at h
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd
    subst this
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases Result.ok_injective h; cases hok
    | Ok _ =>
      simp only at h
      have hcons : sliceRest iter = i :: sliceRest iter1 := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at ho1; simp at ho1
        | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
      have hrow : RowOK t inp.env (axiomRow i) := RowOK.axiomRow (hfs i (by rw [hcons]; exact List.mem_cons_self))
      obtain ⟨hrec, hprog⟩ := insert_decl_frame hins
      have hins' := insert_decl_env hins
      have hE' := hE.insert hins' hrow
      obtain ⟨hnone, -, hnames, hmap, hkeys, hint⟩ := env_insert_rows hE.table hins'
      obtain ⟨ihrec, ihprog, hn2, hm2, hk2, hi2, hsub2, ihplain, ihcond⟩ := ih iter1 input1 res h hok _ hE' (fun i' hi' => by
        obtain ⟨h1, h2, h3⟩ := hfs i' (by rw [hcons]; exact List.mem_cons_of_mem _ hi')
        exact ⟨h1, fun text hc ht => h2 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3⟩)
      rw [hcons, List.foldl_cons]
      exact ⟨by rw [ihrec, hrec], ⟨ihprog.1.trans hprog, ihprog.2.trans (insert_decl_visibility hins)⟩, by rw [hn2]; exact hnames,
        by rw [hm2]; exact hmap, by rw [hk2]; exact hkeys, by rw [hi2]; exact hint,
        fun n d hn => by
          have hnone' : rows i.d.name = none := hnone
          have hne : n ≠ i.d.name := fun he => by rw [he, hnone'] at hn; cases hn
          apply hsub2 n d
          rw [Function.update_of_ne hne]
          exact hn,
        ihplain, fun hEc hLc => ihcond (insert_decl_envOK_context hins hrow hEc hLc) (hLc.insert hins' hrow)⟩

/-- `inductive::declare_inductive_formers_as_axioms` (`inductive.rs:1343-1351`). -/
theorem declare_inductive_formers_as_axioms_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {rows : U32 → Option env.Decl}
    (h : inductive.declare_inductive_formers_as_axioms inp inds = Result.ok (.Ok (), inp'))
    (hE : EnvOK t inp.env ctx rows) (hfs : ∀ i ∈ inds.val, DeclFacts t inp.env i.d) :
    inp' = { inp with env := inp'.env, context := inp'.context, generations := inp'.generations } ∧
      (ContextProgress inp' inp ∧ inp'.context.«opaque» = inp.context.«opaque») ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      (∀ (n : U32) (d : env.Decl), rows n = some d → (inds.val.foldl
        (fun (r : U32 → Option env.Decl) (i : inductive.Ind) => Function.update r i.d.name (some (axiomRow i))) rows) n
        = some d) ∧
      EnvOK t inp'.env ctx (inds.val.foldl (fun r i => Function.update r i.d.name (some (axiomRow i))) rows) ∧
        (EnvOK t inp.env inp.context rows → EnvOK t inp.env synthetic.Context.LIVE rows →
          EnvOK t inp'.env inp'.context
          (inds.val.foldl (fun r i => Function.update r i.d.name (some (axiomRow i))) rows)) := by
  unfold inductive.declare_inductive_formers_as_axioms at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  simpa [sliceRest] using declare_inductive_formers_as_axioms_loop_ok _ inp _ h rfl rows hE (by simpa [sliceRest] using hfs)

/-- `env::Environment::truncate_writes` changes only the `written` log field, and leaves the
environment completely unchanged when `written = none`. -/
theorem truncate_writes_eq {ev ev' : env.Environment} {len : Option Usize}
    (h : env.Environment.truncate_writes ev len = Result.ok ev') :
    ev' = { ev with written := ev'.written } ∧ (ev.written = none → ev' = ev) := by
  unfold env.Environment.truncate_writes at h
  cases hw : ev.written with
  | none =>
    simp only [hw] at h
    cases Result.ok_injective h
    exact ⟨rfl, fun _ => rfl⟩
  | some w =>
    simp only [hw] at h
    cases len with
    | none =>
      cases Result.ok_injective h
      exact ⟨rfl, fun hn => by cases hn⟩
    | some n =>
      obtain ⟨w1, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨rfl, fun hn => by cases hn⟩



/-! ### Declaring the recursors and installing their rules -/

/-- A declaration with the rules of a recursor dropped. -/
def clearRules (d : env.Decl) : env.Decl :=
  match d.kind with
  | .Recursor i i1 i2 i3 _ b i4 => { d with kind := .Recursor i i1 i2 i3 (alloc.vec.Vec.new env.Rule) b i4 }
  | _ => d

theorem clone_decls_val : ∀ (l : List env.Decl) out,
    List.clone env.Decl.Insts.CoreCloneClone.clone l = Result.ok out → out.val = l := by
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
      inductive.without_rules_loop iter back = Result.ok out → iter.slice.val = orig → ∀ expected,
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
    simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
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
      simp only [alloc.vec.Vec.clear, bind_ok] at h
      refine ih _ _ out h hsl expected fun final hlen hfin => hstep final hlen hfin _ ?_
      rw [← hx]
      simp [clearRules, hk']
    | _ =>
      intro h

      refine ih _ _ out h hsl expected fun final hlen hfin => hstep final hlen hfin _ ?_
      rw [← hx]
      simp [clearRules, hk']
  · rename_i hge
    simp only [bind_ok] at h
    cases Result.ok_injective h
    apply hk iter (by rw [hsl])
    intro j hj hij
    have : iter.i < iter.slice.len := by simp [Slice.len, hsl]; omega
    exact absurd this hge

/-- `inductive::without_rules` (`inductive.rs:1723-1731`) drops every recursor's rules. -/
theorem without_rules_val {recs : Slice env.Decl} {out : alloc.vec.Vec env.Decl}
    (h : inductive.without_rules recs = Result.ok out) : out.val = recs.val.map clearRules := by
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
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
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
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hk'; cases hk'
    · intro _ _ _ hk'; cases hk'
    · intro _ hk'; cases hk'
  · exact h

/-- `inductive::replace` keeps the environment invariant when the new row is admissible. -/
theorem EnvOK.replace {t : term.Terms} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {d : env.Decl}
    (hE : EnvOK t inp.env ctx rows) (h : inductive.replace inp d = Result.ok inp') (hrow : RowOK t inp.env d) :
    EnvOK t inp'.env ctx (Function.update rows d.name (some d)) ∧ inp' = { inp with env := inp'.env } := by
  obtain ⟨hty, hval, hrhs, hres, hfields, hsafe, hnamed, hquot⟩ := hrow
  obtain ⟨htab, hnames, hmap, -, -, -⟩ := replace_rows hE.table h
  have hflatD : inp'.env.decls.flat = inp.env.decls.flat := by
    unfold inductive.replace at h
    simp only [lift, alloc.sync.Arc.new, bind_ok] at h
    obtain ⟨e1, hpu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact env_put_decls_flat_ok hpu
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
    fun n d' np ni ctors rec nst all res idx isImp isK hasProjs hasEta hasLE hn hk' => ?_, fun n d' parent cparams fields hn hk' => ?_,
    fun n d' text hn hc ht => ?_, fun text n ht hr => ?_, fun n d' hn => ?_, hnames ▸ hE.namesWF,
    fun fm hfm => hE.declsFlat fm (hflatD ▸ hfm), hmap ▸ hE.nameMapFlat,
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
    · exact hres np ni ctors rec nst all res idx isImp isK hasProjs hasEta hasLE hk'
    · exact hE.resLevel n d' np ni ctors rec nst all res idx isImp isK hasProjs hasEta hasLE e hk'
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
      inductive.install_rules_loop iter inp = Result.ok res →
      ∀ rows, EnvOK t inp.env ctx rows → (∀ d ∈ sliceRest iter, RowOK t inp.env d) →
      res = { inp with env := res.env } ∧ res.env.names = inp.env.names ∧ res.env.name_map = inp.env.name_map ∧
        res.env.name_keys = inp.env.name_keys ∧ res.env.name_intern = inp.env.name_intern ∧ EnvOK t res.env ctx ((sliceRest iter).foldl (fun r d => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp res h rows hE hrows
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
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
ones and the checking store is reset, keeping its verdicts. -/
theorem install_rules_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {checks checks' : nbe.Store} {recs : Slice env.Decl} {rows : U32 → Option env.Decl}
    (h : inductive.install_rules inp checks recs = Result.ok (inp', checks')) (hE : EnvOK t inp.env ctx rows)
    (hrows : ∀ d ∈ recs.val, RowOK t inp.env d) :
    inp'.t = inp.t ∧ inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      (∃ fresh, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok fresh ∧
        checks' = { fresh with native := checks.native, verdict_known := checks.verdict_known }) ∧
      (∀ W ev, NativeOK W ⟨checks', ev⟩ → StoreInv W Ghost.init checks' ev) ∧
      EnvOK t inp'.env ctx (recs.val.foldl (fun r d => Function.update r d.name (some d)) rows) ∧
      inp' = { inp with env := inp'.env } := by

  unfold inductive.install_rules at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨inp1, hloop, h⟩ := bind_eq_ok h
  obtain ⟨hres, hn, hm, hk, hi, hE2⟩ := install_rules_loop_ok _ inp inp1 hloop rows hE (by simpa [sliceRest] using hrows)
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨fields, guarded⟩ := reset_keeping_verdicts_spec hst
  exact ⟨by rw [hres], hn, hm, hk, hi, fields, guarded, by simpa [sliceRest] using hE2, by rw [hres]⟩

theorem declare_loop_frame :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter inp = Result.ok res → res.1 = .Ok () → ∀ rows, EnvRows inp.env rows →
        res.2 = { inp with env := res.2.env, context := res.2.context, generations := res.2.generations } ∧
          ContextProgress res.2 inp ∧ res.2.env.names = inp.env.names ∧
          res.2.env.name_map = inp.env.name_map ∧ res.2.env.name_keys = inp.env.name_keys ∧
          res.2.env.name_intern = inp.env.name_intern ∧
          ∀ (n : U32) (d0 : env.Decl), rows n = some d0 → n ∉ (sliceRest iter).map (·.name) := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h hok rows hrows
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hnx, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at hnx; simp at hnx
    rw [hnil]
    exact ⟨rfl, ContextProgress.refl _, rfl, rfl, rfl, rfl, fun _ _ _ h => by cases h⟩
  | some d =>
    simp only at h
    obtain ⟨d1, hd1, hA⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hins, hB⟩ := bind_eq_ok hA
    simp only [Aeneas.Std.uncurry_apply_pair] at hB
    have := decl_clone_eq hd1
    subst d1
    cases r with
    | Err _ => cases Result.ok_injective hB; cases hok
    | Ok u =>
      cases u
      obtain ⟨hrec, hprog⟩ := insert_decl_frame hins
      have hins' := insert_decl_env hins
      obtain ⟨hnone, htab, hn, hm, hk, hint⟩ := env_insert_rows hrows hins'
      obtain ⟨ihrec, ihprog, h3, h4, h5, h6, h7⟩ := ih iter1 input1 res hB hok _ htab
      have hcons : sliceRest iter = d :: sliceRest iter1 := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at hnx; simp at hnx
        | cons x xs => rw [hr] at hnx hrest; simp at hnx; rw [hnx, hrest]; rfl
      refine ⟨?_, ?_, by rw [h3]; exact hn, by rw [h4]; exact hm, by rw [h5]; exact hk, by rw [h6]; exact hint,
        fun n d0 hn0 => ?_⟩
      · rw [ihrec, hrec]
      · exact ihprog.trans hprog
      have hne : n ≠ d.name := fun he => by rw [he, hnone] at hn0; cases hn0
      rw [hcons, List.map_cons, List.mem_cons, not_or]
      exact ⟨hne, h7 n d0 ((Function.update_of_ne hne _ rows).trans hn0)⟩

/-- `inductive::declare` (`inductive.rs:3014-3019`) at the input's own context: when an inserted name is a
spelling, `insert_decl_arc` refreshes the context, and the invariant holds at the refreshed one, given that
the name map's reserved lookups are sound (`EnvOK` at `LIVE`). Only `reservedNamed` reads the context.
Route: induction as `declare_loop_envOK`, carrying both premises (each step keeps `EnvOK` at the fixed
contexts `inp.context` and `LIVE` by `declare_loop_envOK`'s step); at a refresh, `refresh_context_envOK`. -/
theorem declare_loop_envOK_context {t : term.Terms} :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input) (res : core.result.Result Unit
      (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter inp = Result.ok res → res.1 = .Ok () →
      ∀ rows, EnvOK t inp.env inp.context rows → EnvOK t inp.env synthetic.Context.LIVE rows →
        (∀ d ∈ iter.slice.val.drop iter.i, RowOK t inp.env d) →
        EnvOK t res.2.env res.2.context ((iter.slice.val.drop iter.i).foldl
          (fun r d => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h hok rows hc hl hrows
  change (∀ d ∈ sliceRest iter, RowOK t inp.env d) at hrows
  change EnvOK t res.2.env res.2.context ((sliceRest iter).foldl
    (fun r d => Function.update r d.name (some d)) rows)
  obtain ⟨⟨item, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨head, tail⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases item with
  | none =>
    cases Result.ok_injective h
    have hempty : sliceRest iter = [] := by
      cases hrest : sliceRest iter with
      | nil => rfl
      | cons _ _ => simp [hrest] at head
    rw [hempty]
    exact hc
  | some d =>
    have hcons : sliceRest iter = d :: sliceRest iter1 := by
      cases hrest : sliceRest iter with
      | nil => simp [hrest] at head
      | cons x xs =>
        simp only [hrest, List.head?_cons, Option.some.injEq, List.tail_cons] at head tail
        rw [head, tail]
    dsimp only at h
    obtain ⟨d1, hclone, h⟩ := bind_eq_ok h
    have hd := decl_clone_eq hclone
    subst d1
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      cases hok
    | Ok u =>
      have row := hrows d (hcons ▸ List.mem_cons_self)
      have henv := insert_decl_env hins
      obtain ⟨_, _, hn, _, _, _⟩ := env_insert_rows hc.table henv
      rw [hcons, List.foldl_cons]
      apply ih iter1 input1 res h hok _ (insert_decl_envOK_context hins row hc hl) (hl.insert henv row)
      intro d' hd'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrows d' (hcons ▸ List.mem_cons_of_mem _ hd')
      exact ⟨h1, h2, h3, h4, h5, fun text ht hmem => h6 text (by rw [← hn]; exact ht) hmem,
        by rw [hn]; exact h7, h8⟩

/-- `inductive::declare` (`inductive.rs:3014-3019`): admissible rows are installed in order, keeping
the environment invariant, and only the environment and the context fields change. Reopened for the same statement change; old proof: c5154368e0:kernel/verification/refinement/layered/Layered/Check/GenerateInner.lean. Route: the old body; `ContextProgress` from `declare_loop_frame`, and the new last conjunct from `declare_loop_envOK_context`. -/
theorem declare_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input} {decls : Slice env.Decl}
    {rows : U32 → Option env.Decl}
    (h : inductive.declare inp decls = Result.ok (.Ok (), inp')) (hE : EnvOK t inp.env ctx rows)
    (hrows : ∀ d ∈ decls.val, RowOK t inp.env d) :
    inp' = { inp with env := inp'.env, context := inp'.context, generations := inp'.generations } ∧
      ContextProgress inp' inp ∧ inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → n ∉ decls.val.map (·.name)) ∧
      EnvOK t inp'.env ctx (decls.val.foldl (fun r d => Function.update r d.name (some d)) rows) ∧
        (EnvOK t inp.env inp.context rows → EnvOK t inp.env synthetic.Context.LIVE rows →
          EnvOK t inp'.env inp'.context
          (decls.val.foldl (fun r d => Function.update r d.name (some d)) rows)) := by
  unfold inductive.declare at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨h1, hprog, h2, h3, h4, h4', h5⟩ := declare_loop_frame _ inp _ h rfl rows hE.table
  exact ⟨h1, hprog, h2, h3, h4, h4', by simpa [sliceRest] using h5,
    declare_loop_envOK _ inp _ h rfl rows hE (by simpa using hrows),
    fun hc hl => declare_loop_envOK_context _ inp _ h rfl rows hc hl (by simpa using hrows)⟩

/-! ### Saved declarations (`save_decls` / `restore_decls`) across temporary axiom formers -/

section SavedDeclarationsCore

open KernelModel

abbrev DeclMap := storage.Map U32 (alloc.sync.Arc env.Decl)

/-- The top checkpoint restores the declaration overlay and tombstones over the same flat map. -/
def DeclCheckpoint (before active : DeclMap) : Prop :=
  active.flat = before.flat ∧
  ∃ undo, active.undo = some undo ∧
    let lv := undo.checkpoints.val.getLast?.getD (undo.len, 0#usize)
    lv.1 = before.len ∧ lv.2.val ≤ undo.entries.val.length ∧
      replay (undo.entries.val.drop lv.2.val) (overlay active) = overlay before

/-- `DeclCheckpoint` together with preservation of any outer undo stack beneath the checkpoint
pushed by `Map.begin`, so nested `save_decls`/`restore_decls` (inside `generate_nested`) keeps
the outer `DeclCheckpoint` intact. -/
def DeclCheckpointWith (before active : DeclMap) : Prop :=
  DeclCheckpoint before active ∧
  ∀ u0, before.undo = some u0 →
    ∃ u1, active.undo = some u1 ∧
      u1.len = u0.len ∧
      u1.checkpoints.val = u0.checkpoints.val ++ [(before.len, alloc.vec.Vec.len u0.entries)] ∧
      u0.entries.val.length ≤ u1.entries.val.length ∧
      u1.entries.val.take u0.entries.val.length = u0.entries.val

theorem decl_checkpoint_begin {before active : DeclMap}
    (h : storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash before = Result.ok active) :
    DeclCheckpoint before active := by
  obtain ⟨hoverlay, hflat, _, hempty, happend⟩ := map_begin_spec _ _ _ h
  refine ⟨hflat, ?_⟩
  cases hundo : before.undo with
  | none =>
    exact ⟨_, hempty hundo, rfl, Nat.zero_le _, by simpa [replay] using hoverlay⟩
  | some undo =>
    obtain ⟨newPoints, hnew, hlast⟩ := happend undo hundo
    refine ⟨_, hnew, ?_⟩
    simp only [hlast, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.getD_some, alloc.vec.Vec.len]
    change True ∧ undo.entries.val.length ≤ undo.entries.val.length ∧
      replay (undo.entries.val.drop undo.entries.val.length) (overlay active) = overlay before
    exact ⟨trivial, Nat.le_refl _, by simpa [replay] using hoverlay⟩

theorem decl_checkpoint_with_begin {before active : DeclMap}
    (h : storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash before = Result.ok active) :
    DeclCheckpointWith before active := by
  refine ⟨decl_checkpoint_begin h, fun u0 hu0 => ?_⟩
  obtain ⟨_, _, _, _, happend⟩ := map_begin_spec _ _ _ h
  obtain ⟨newPoints, hnew, hlast⟩ := happend u0 hu0
  exact ⟨_, hnew, rfl, hlast, Nat.le_refl _, List.take_length⟩

theorem decl_checkpoint_insert {before active out : DeclMap} {n : U32}
    {d : alloc.sync.Arc env.Decl} (tracked : DeclCheckpoint before active)
    (h : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord active n d = Result.ok out) :
    DeclCheckpoint before out := by
  obtain ⟨hflat, undo, hundo, hlen, hpos, hreplay⟩ := tracked
  obtain ⟨hoverlay, hflat', entries, outUndo, hentries⟩ :=
    map_insert_spec _ _ _ _ lawfulKey_u32 hundo h
  refine ⟨hflat'.trans hflat, _, outUndo, hlen, ?_, ?_⟩
  · rw [hentries, List.length_append]
    exact Nat.le_add_right_of_le hpos
  · rw [hentries, List.drop_append_of_le_length hpos, replay_append, hoverlay, replay_undo_update]
    exact hreplay

theorem decl_checkpoint_with_insert {before active out : DeclMap} {n : U32}
    {d : alloc.sync.Arc env.Decl} (tracked : DeclCheckpointWith before active)
    (h : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord active n d = Result.ok out) :
    DeclCheckpointWith before out := by
  refine ⟨decl_checkpoint_insert tracked.1 h, fun u0 hu0 => ?_⟩
  obtain ⟨u1, hu1, hlen, hcp, hle, htake⟩ := tracked.2 u0 hu0
  obtain ⟨_, _, entries, outUndo, hentries⟩ := map_insert_spec _ _ _ _ lawfulKey_u32 hu1 h
  refine ⟨_, outUndo, hlen, hcp, ?_, ?_⟩
  · rw [hentries, List.length_append]
    exact Nat.le_add_right_of_le hle
  · rw [hentries, List.take_append_of_le_length hle, htake]

theorem decl_lookup_of_overlay {before out : DeclMap}
    (hoverlay : overlay out = overlay before) (hflat : out.flat = before.flat) (n : U32) :
    lookupDeclInMap out n = lookupDeclInMap before n := by
  unfold lookupDeclInMap
  rw [map_get_overlay _ _ _ lawfulEq_u32, map_get_overlay _ _ _ lawfulEq_u32]
  have hlookup := congrFun (congrArg Prod.fst hoverlay) n
  have htomb := congrFun (congrArg Prod.snd hoverlay) n
  change fmLook out.local.contents n = fmLook before.local.contents n at hlookup
  change setMem out.removed n = setMem before.removed n at htomb
  rw [hlookup, hflat, htomb, get_base_flat _ _ _ _ _ _ _ _ hflat]

theorem decl_checkpoint_rollback {before active out : DeclMap} (tracked : DeclCheckpoint before active)
    (h : storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 active = Result.ok out) :
    (∀ n, lookupDeclInMap out n = lookupDeclInMap before n) ∧ out.flat = before.flat ∧ out.len = before.len ∧
      out.local.contents.entries.length = before.local.contents.entries.length := by
  obtain ⟨hflat, undo, hundo, hlen, hpos, hreplay⟩ := tracked
  obtain ⟨hoverlay, hflat', hlen', _, _⟩ :=
    map_rollback_spec _ _ _ _ lawfulKey_u32 hundo h
      (fun p hp => by simpa only [hp, Option.getD_some] using hpos)
  have hov := hoverlay.trans hreplay
  exact ⟨decl_lookup_of_overlay hov (hflat'.trans hflat), hflat'.trans hflat, hlen'.trans hlen,
    fmLook_keys_length (congrArg Prod.fst hov)⟩

theorem decl_checkpoint_with_rollback_outer {base before active out : DeclMap}
    (outer : DeclCheckpoint base before) (inner : DeclCheckpointWith before active)
    (h : storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 active = Result.ok out) :
    DeclCheckpoint base out := by
  obtain ⟨hflat0, u0, hu0, hlen0, hpos0, hrep0⟩ := outer
  obtain ⟨⟨hflat1, undo1, hundo1, _, hpos1, hrep1⟩, hstack⟩ := inner
  obtain ⟨u1, hu1, huLen, huCp, huLe, huTake⟩ := hstack u0 hu0
  have huEq : undo1 = u1 := Option.some.inj (hundo1.symm.trans hu1)
  subst undo1
  obtain ⟨hoverlay, hflat', _, _, hne⟩ :=
    map_rollback_spec _ _ _ _ lawfulKey_u32 hu1 h
      (fun p hp => by simpa only [hp, Option.getD_some] using hpos1)
  have hcpNe : u1.checkpoints.val ≠ [] := by rw [huCp]; simp
  obtain ⟨es, cps, houtUndo, hes, hcps⟩ := hne hcpNe
  have hlast : u1.checkpoints.val.getLast? = some (before.len, alloc.vec.Vec.len u0.entries) := by
    rw [huCp]; simp
  have hdropLast : cps.val = u0.checkpoints.val := by
    rw [hcps, huCp, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
  have hesVal : es.val = u0.entries.val := by
    rw [hes, hlast, Option.getD_some]
    exact huTake
  have hovEq : overlay out = overlay before := by
    simpa only [hlast, Option.getD_some] using hoverlay.trans hrep1
  refine ⟨(hflat'.trans hflat1).trans hflat0, _, houtUndo, ?_, ?_, ?_⟩
  · simp only [hdropLast, huLen]; exact hlen0
  · simp only [hdropLast, huLen, hesVal]; exact hpos0
  · simp only [hdropLast, huLen, hesVal, hovEq]; exact hrep0

def SavedDeclState (before active : DeclMap) (saved : env.SavedDecls) : Prop :=
  match saved.map with
  | none => DeclCheckpoint before active
  | some map => map = before

def SavedDeclStateWith (before active : DeclMap) (saved : env.SavedDecls) : Prop :=
  match saved.map with
  | none => DeclCheckpointWith before active
  | some map => map = before

/-- A legal `env.Environment.save_decls` step at any `Arc::get_mut` reply satisfying the
borrow law (`none` with identity writeback, or `some ev.decls` with replacement writeback). -/
def SaveDeclsStep (ev : env.Environment) (saved : env.SavedDecls) (out : env.Environment) : Prop :=
  ∃ (o : Option DeclMap) (back : Option DeclMap → DeclMap),
    ((o = none ∧ back none = ev.decls) ∨ (o = some ev.decls ∧ ∀ y, back (some y) = y)) ∧
    (match o with
      | none => do
          let (label, ml) ← env.MapLedger.hold ev.decls_ledger
          let a := back none
          let a1 ← lift (alloc.sync.Arc.clone a)
          Result.ok ({ map := some a1, label }, { ev with decls := a, decls_ledger := ml })
      | some decls => do
          let decls1 ←
            storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash decls
          let i ← lift (Std.Usize.wrapping_add ev.saved_decls_undo 1#usize)
          let a := back (some decls1)
          Result.ok ({ map := none, label := ev.decls_ledger.label },
            { ev with decls := a, saved_decls_undo := i })) = Result.ok (saved, out)

theorem save_decls_step_of_eq {ev out : env.Environment} {saved : env.SavedDecls}
    (h : env.Environment.save_decls ev = Result.ok (saved, out)) :
    SaveDeclsStep ev saved out := by
  unfold env.Environment.save_decls at h
  obtain ⟨⟨o, back⟩, hgm, h⟩ := bind_eq_ok h
  exact ⟨o, back, arcGetMutLaw ev.decls o back hgm, h⟩

theorem save_decls_step_state {ev out : env.Environment} {saved : env.SavedDecls}
    (h : SaveDeclsStep ev saved out) :
    SavedDeclStateWith ev.decls out.decls saved ∧
      out.names = ev.names ∧ out.name_map = ev.name_map ∧
      out.name_keys = ev.name_keys ∧ out.name_intern = ev.name_intern ∧
      out.checking_cache = ev.checking_cache ∧ out.compact_name_intern = ev.compact_name_intern ∧
      out.written = ev.written ∧
      (∀ n, lookupDeclInMap out.decls n = lookupDeclInMap ev.decls n) ∧
      out.decls.flat = ev.decls.flat ∧ out.decls.len = ev.decls.len := by
  obtain ⟨o, back, hlaw, h⟩ := h
  rcases hlaw with ⟨rfl, hnone⟩ | ⟨rfl, hsome⟩
  · obtain ⟨⟨label, ml⟩, -, h⟩ := bind_eq_ok h
    simp only [hnone, lift, alloc.sync.Arc.clone, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  · obtain ⟨decls1, hbeg, h⟩ := bind_eq_ok h
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    simp only [hsome] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hov, hfl, hln, _, _⟩ := map_begin_spec _ _ _ hbeg
    exact ⟨decl_checkpoint_with_begin hbeg, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      decl_lookup_of_overlay hov hfl, hfl, hln⟩

theorem save_decls_state {ev out : env.Environment} {saved : env.SavedDecls}
    (h : env.Environment.save_decls ev = Result.ok (saved, out)) :
    SavedDeclStateWith ev.decls out.decls saved ∧
      out.names = ev.names ∧ out.name_map = ev.name_map ∧
      out.name_keys = ev.name_keys ∧ out.name_intern = ev.name_intern ∧
      out.checking_cache = ev.checking_cache ∧ out.compact_name_intern = ev.compact_name_intern ∧
      out.written = ev.written ∧
      (∀ n, lookupDeclInMap out.decls n = lookupDeclInMap ev.decls n) ∧
      out.decls.flat = ev.decls.flat ∧ out.decls.len = ev.decls.len :=
  save_decls_step_state (save_decls_step_of_eq h)

theorem restore_decls_state {before active out : env.Environment} {saved : env.SavedDecls}
    (tracked : SavedDeclState before.decls active.decls saved)
    (h : env.Environment.restore_decls active saved = Result.ok out) :
    (∀ n, lookupDeclInMap out.decls n = lookupDeclInMap before.decls n) ∧ out.checking_cache = none ∧
      out.names = active.names ∧ out.name_map = active.name_map ∧
        out.name_keys = active.name_keys ∧ out.name_intern = active.name_intern ∧
        out.compact_name_intern = active.compact_name_intern ∧ out.decls.flat = before.decls.flat ∧
        out.decls.len = before.decls.len ∧ out.written = active.written ∧
        out.decls.local.contents.entries.length = before.decls.local.contents.entries.length := by
  unfold env.Environment.restore_decls at h
  cases hsave : saved.map with
  | some map =>
    simp only [SavedDeclState, hsave] at tracked
    rw [hsave] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨fun _ => by rw [tracked], rfl, rfl, rfl, rfl, rfl, rfl, by rw [tracked], by rw [tracked], rfl, by rw [tracked]⟩
  | none =>
    simp only [SavedDeclState, hsave] at tracked
    rw [hsave] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.make_mut, bind_ok] at h
    obtain ⟨decls, hrollback, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hlook, hfl, hln, hloc⟩ := decl_checkpoint_rollback tracked hrollback
    exact ⟨hlook, rfl, rfl, rfl, rfl, rfl, rfl, hfl, hln, rfl, hloc⟩

theorem restore_decls_outer_checkpoint {base : DeclMap} {before active out : env.Environment}
    {saved : env.SavedDecls} (outer : DeclCheckpoint base before.decls)
    (tracked : SavedDeclStateWith before.decls active.decls saved)
    (h : env.Environment.restore_decls active saved = Result.ok out) :
    DeclCheckpoint base out.decls := by
  unfold env.Environment.restore_decls at h
  cases hsave : saved.map with
  | some map =>
    simp only [SavedDeclStateWith, hsave] at tracked
    rw [hsave] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simpa only [tracked] using outer
  | none =>
    simp only [SavedDeclStateWith, hsave] at tracked
    rw [hsave] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.make_mut, bind_ok] at h
    obtain ⟨decls, hrollback, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact decl_checkpoint_with_rollback_outer outer tracked hrollback

structure DeclCheckpointKeeps (input output : DeclMap) : Prop where
  run : ∀ {base}, DeclCheckpoint base input → DeclCheckpoint base output
  runWith : ∀ {base}, DeclCheckpointWith base input → DeclCheckpointWith base output

theorem DeclCheckpointKeeps.refl (m : DeclMap) : DeclCheckpointKeeps m m :=
  ⟨fun h => h, fun h => h⟩

theorem DeclCheckpointKeeps.trans {a b c : DeclMap} (hab : DeclCheckpointKeeps a b)
    (hbc : DeclCheckpointKeeps b c) : DeclCheckpointKeeps a c :=
  ⟨fun h => hbc.run (hab.run h), fun h => hbc.runWith (hab.runWith h)⟩

theorem env_put_checkpoint {ev out : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev d = Result.ok out) :
    DeclCheckpointKeeps ev.decls out.decls := by
  have step : ∃ (m : DeclMap) (n : U32) (v : alloc.sync.Arc env.Decl),
      storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
        PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord ev.decls n v = Result.ok m ∧
      out.decls = m := by
    unfold env.Environment.put at h
    split at h
    · obtain ⟨⟨_, _⟩, hdm, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨m, write, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨rfl, updated, _⟩ := decls_mut_back hdm m
      exact ⟨m, _, _, write, updated⟩
    · simp only [lift, bind_ok] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, hdm, h⟩ := bind_eq_ok h
      obtain ⟨m, write, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨rfl, updated, _⟩ := decls_mut_back hdm m
      exact ⟨m, _, _, write, updated⟩
  obtain ⟨m, n, v, write, heq⟩ := step
  exact ⟨fun tracked => by rw [heq]; exact decl_checkpoint_insert tracked write,
    fun tracked => by rw [heq]; exact decl_checkpoint_with_insert tracked write⟩

theorem decl_checkpoint_insert_if_absent {active out : DeclMap} {n : U32}
    {d : alloc.sync.Arc env.Decl} {inserted : Bool}
    (h : storage.Map.insert_if_absent U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord active n d = Result.ok (inserted, out)) :
    DeclCheckpointKeeps active out := by
  have core : ∀ (u : storage.MapUndo U32 (alloc.sync.Arc env.Decl)), active.undo = some u →
      out = active ∨
      storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
        PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord active n d = Result.ok out := by
    intro u hu
    unfold storage.Map.insert_if_absent at h
    simp only [hu, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    unwind h
    all_goals
      cases Result.ok_injective h
      first | exact .inl rfl | exact .inr (by assumption)
  refine ⟨fun tracked => ?_, fun tracked => ?_⟩
  · obtain ⟨u, hu, _⟩ := tracked.2
    rcases core u hu with rfl | hwrite
    · exact tracked
    · exact decl_checkpoint_insert tracked hwrite
  · obtain ⟨u, hu, _⟩ := tracked.1.2
    rcases core u hu with rfl | hwrite
    · exact tracked
    · exact decl_checkpoint_with_insert tracked hwrite

private structure BorrowedDecls (active : DeclMap) (lent : Option DeclMap) (back : Option DeclMap → DeclMap) : Prop where
  noneMap : lent = none → back none = active
  someMap : ∀ map, lent = some map → map = active ∧ ∀ other, back (some other) = other

private theorem borrowed_decls {active : DeclMap} {lent : Option DeclMap} {back : Option DeclMap → DeclMap}
    (h : alloc.sync.Arc.get_mut alloc.alloc.Global active = Result.ok (lent, back)) :
    BorrowedDecls active lent back := by
  rcases arcGetMutLaw active lent back h with ⟨rfl, hnone⟩ | ⟨rfl, hsome⟩
  · exact ⟨fun _ => hnone, fun _ contradiction => by cases contradiction⟩
  · constructor
    · intro he; cases he
    · intro map he; cases he; exact ⟨rfl, hsome⟩

private theorem borrowed_none {active : DeclMap} {back : Option DeclMap → DeclMap}
    (h : BorrowedDecls active none back) : DeclCheckpointKeeps active (back none) := by
  rw [h.noneMap rfl]
  exact DeclCheckpointKeeps.refl _

private theorem borrowed_write {active lent out : DeclMap} {back : Option DeclMap → DeclMap}
    (h : BorrowedDecls active (some lent) back) (step : DeclCheckpointKeeps lent out) :
    DeclCheckpointKeeps active (back (some out)) := by
  obtain ⟨rfl, hback⟩ := h.someMap lent rfl
  rw [hback]
  exact step

theorem env_insert_arc_checkpoint {ev : env.Environment} {d : alloc.sync.Arc env.Decl} {p}
    (h : env.Environment.insert_arc ev d = Result.ok p) :
    DeclCheckpointKeeps ev.decls p.2.decls := by
  unfold env.Environment.insert_arc at h
  unwind h using [borrowed_decls, decl_checkpoint_insert_if_absent, env_put_checkpoint]
  all_goals
    cases Result.ok_injective h
    clear_steps
    first
    | exact DeclCheckpointKeeps.refl _
    | assumption
    | exact borrowed_none (by assumption)
    | exact borrowed_write (by assumption) (by assumption)
    | exact DeclCheckpointKeeps.trans (borrowed_none (by assumption)) (by assumption)

theorem insert_decl_checkpoint {inp out : parse.Input} {d : env.Decl} {r}
    (h : parse.Input.insert_decl inp d = Result.ok (r, out)) :
    DeclCheckpointKeeps inp.env.decls out.env.decls := by
  unfold parse.Input.insert_decl parse.Input.insert_decl_arc at h
  have refresh {inside after : parse.Input} {force : Bool}
      (run : parse.views.Input.refresh_context inside force = Result.ok after) :
      DeclCheckpointKeeps inside.env.decls after.env.decls := by
    obtain ⟨he, _⟩ := refresh_context_progress run
    rw [he]
    exact DeclCheckpointKeeps.refl _
  unwind h using [env_insert_arc_checkpoint, refresh]
  all_goals
    cases Result.ok_injective h
    first | assumption | solve_by_elim [DeclCheckpointKeeps.trans]

theorem declare_inductive_formers_as_axioms_checkpoint {inp out : parse.Input}
    {inds : Slice inductive.Ind} {r}
    (h : inductive.declare_inductive_formers_as_axioms inp inds = Result.ok (r, out)) :
    DeclCheckpointKeeps inp.env.decls out.env.decls := by
  have loopKeeps : ∀ (iter : core.slice.iter.Iter inductive.Ind) (s : parse.Input) res,
      inductive.declare_inductive_formers_as_axioms_loop iter s = Result.ok res →
      DeclCheckpointKeeps s.env.decls res.2.env.decls := by
    partial_induct inductive.declare_inductive_formers_as_axioms_loop
    intro loop ih iter s res run
    unwind run using [insert_decl_checkpoint]
    all_goals first
      | (cases Result.ok_injective run; first | exact DeclCheckpointKeeps.refl _ | assumption)
      | exact DeclCheckpointKeeps.trans (by assumption) (ih _ _ _ run)
  unfold inductive.declare_inductive_formers_as_axioms at h
  unwind h
  exact loopKeeps _ _ _ h

/-- Restoring declarations after `declare_inductive_formers_as_axioms` under any legal
`SaveDeclsStep` recovers the exact saved declaration map lookups, flat base, length, and name
tables, and preserves any enclosing `DeclCheckpoint`. -/
theorem restore_axiom_formers_step_state {inp0 tempInp : parse.Input} {saved : env.SavedDecls}
    {evSaved restored : env.Environment} {inds : Slice inductive.Ind} {r}
    (hsave : SaveDeclsStep inp0.env saved evSaved)
    (haxioms : inductive.declare_inductive_formers_as_axioms
      { inp0 with env := evSaved, transaction_failed := true } inds = Result.ok (r, tempInp))
    (hrestore : env.Environment.restore_decls tempInp.env saved = Result.ok restored) :
    (∀ n, lookupDeclInMap restored.decls n = lookupDeclInMap inp0.env.decls n) ∧
      restored.checking_cache = none ∧
      restored.names = tempInp.env.names ∧ restored.name_map = tempInp.env.name_map ∧
      restored.name_keys = tempInp.env.name_keys ∧ restored.name_intern = tempInp.env.name_intern ∧
      restored.compact_name_intern = tempInp.env.compact_name_intern ∧
      restored.decls.flat = inp0.env.decls.flat ∧
      restored.decls.len = inp0.env.decls.len ∧
      restored.written = tempInp.env.written ∧
      restored.decls.local.contents.entries.length = inp0.env.decls.local.contents.entries.length ∧
      (∀ base, DeclCheckpoint base inp0.env.decls → DeclCheckpoint base restored.decls) := by
  obtain ⟨hst, _⟩ := save_decls_step_state hsave
  have hkeep := declare_inductive_formers_as_axioms_checkpoint haxioms
  have hst' : SavedDeclStateWith inp0.env.decls tempInp.env.decls saved := by
    unfold SavedDeclStateWith at hst ⊢
    cases hm : saved.map with
    | none => rw [hm] at hst; exact hkeep.runWith hst
    | some map => rw [hm] at hst; exact hst
  have hst1 : SavedDeclState inp0.env.decls tempInp.env.decls saved := by
    unfold SavedDeclStateWith at hst'
    unfold SavedDeclState
    cases hm : saved.map with
    | none => rw [hm] at hst'; exact hst'.1
    | some map => rw [hm] at hst'; exact hst'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := restore_decls_state hst1 hrestore
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun base outer => restore_decls_outer_checkpoint outer hst' hrestore⟩

/-- Restoring declarations after `declare_inductive_formers_as_axioms` recovers the exact saved
declaration map lookups, flat base, length, and name tables, and preserves any enclosing
`DeclCheckpoint`. -/
theorem restore_axiom_formers_state {inp0 tempInp : parse.Input} {saved : env.SavedDecls}
    {evSaved restored : env.Environment} {inds : Slice inductive.Ind} {r}
    (hsave : env.Environment.save_decls inp0.env = Result.ok (saved, evSaved))
    (haxioms : inductive.declare_inductive_formers_as_axioms
      { inp0 with env := evSaved, transaction_failed := true } inds = Result.ok (r, tempInp))
    (hrestore : env.Environment.restore_decls tempInp.env saved = Result.ok restored) :
    (∀ n, lookupDeclInMap restored.decls n = lookupDeclInMap inp0.env.decls n) ∧
      restored.checking_cache = none ∧
      restored.names = tempInp.env.names ∧ restored.name_map = tempInp.env.name_map ∧
      restored.name_keys = tempInp.env.name_keys ∧ restored.name_intern = tempInp.env.name_intern ∧
      restored.compact_name_intern = tempInp.env.compact_name_intern ∧
      restored.decls.flat = inp0.env.decls.flat ∧
      restored.decls.len = inp0.env.decls.len ∧
      restored.written = tempInp.env.written ∧
      restored.decls.local.contents.entries.length = inp0.env.decls.local.contents.entries.length ∧
      (∀ base, DeclCheckpoint base inp0.env.decls → DeclCheckpoint base restored.decls) :=
  restore_axiom_formers_step_state (save_decls_step_of_eq hsave) haxioms hrestore

end SavedDeclarationsCore

end Layered.Check
