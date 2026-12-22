import Layered.Check.GenerateStages
import Layered.Check.StageObligations
import Layered.Check.StageKnown
import Layered.Check.RecursorCounts
import Model.ProofParts
import SessionTheory.ListLemmas

/-!
# `generate_inner` End to End

`inductive.rs:generate_inner` on a block without nested occurrences, from the input's invariants.
The constructor and elimination checkers run over the same former rows. Constructor insertion
precedes universe allocation and the recursor checker. Each checker selects a store at its captured
context, so a change of generation at insertion resets the store.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {scope : CheckScope} {rows : U32 → Option env.Decl}


/-- A continuing checker caches no gadgets. -/
theorem checker_continuing_gadgets {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {locals : alloc.vec.Vec (U32 × Option U32)}
    {lb : alloc.vec.Vec (U32 × U32)} {ck : check.Checker}
    (h : check.Checker.continuing cfg t ev ctx s params unsafe_ locals lb = Result.ok ck) : ck.gadgets = none := by
  unfold check.Checker.continuing at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- The second phase of `generate_inner`: a checker continuing from the first
phase's locals over the environment with temporary axiom formers, at the captured context `ctx` and
the selected store `s`, checks the constructors. -/
theorem generate_phase2 {cfg : limits.Config} {ctxW : synthetic.Context} {rows1 : U32 → Option env.Decl}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {inp : parse.Input} {rest : nbe.Store} {ctx : synthetic.Context}
    {s : nbe.Store} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {params levels : Slice U32} {v : alloc.vec.Vec U32}
    {unsafe_ isImp : Bool}
    (hinv1 : Inv (scopedEngineWorld scope ck1.en) G1 Δ1 ck1.en) (ho1 : OuterOK rows ck1.en)
    (hEL : EnvOK ck1.en.t inp.env ctxW rows1) (hE1 : EnvOK ck1.en.t inp.env ctx rows1)
    (hsub1 : ∀ n d, rows n = some d → rows1 n = some d)
    (hnames : ArenaExtends ck1.en.env.names inp.env.names)
    {kn2 : nbe.Known} (hkn : nbe.Known.new inp.env ctx = Result.ok kn2) (hKO : KnownOK inp.env ctx kn2)
    (hreuse : (ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation) → kn2 = ck1.en.known ∧
      ∀ n, NativeMatch ck1.en.t ck1.en.env ck1.en.context n → NativeMatch ck1.en.t inp.env ctx n)
    (hsel : parse.Input.stage_store inp ck1.en.s ctx = Result.ok (s, rest))
    {ck2 : check.Checker}
    (hc2 : check.Checker.continuing cfg ck1.en.t inp.env ctx s v unsafe_ ck1.en.locals
      ck1.en.local_binders = Result.ok ck2)
    (native : NativeOK (scopedEngineWorld scope ck2.en) ⟨s, inp.env⟩)
    (nativeOld : synthetic.Context.impl.known ctx = Result.ok ck1.en.s.verdict_known →
      NativeOK (scopedEngineWorld scope ck2.en) ⟨ck1.en.s, inp.env⟩)
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (hsafe : ∀ c ∈ ctors.val, c.d.unsafe_ = unsafe_)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck1.en.t.scope)
    (himp0 : ∀ i0, inds.val[0]? = some i0 → i0.is_impredicative = isImp)
    {res : U32} {ul : Lvl} (hrl : LvlEval (arenaCell ck1.en.t.u.levels) res ul)
    {pqs : List (U32 × RawTerm)} (hps : OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs)
    (hvfp : ValueFree ck1.en.locals pqs) {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {ck3 : check.Checker}
    (hcc : inductive.check_ctors ck2 ctors inds params levels res isImp .Positive = Result.ok (.Ok shapes, ck3)) :
    ∃ (G3 : Ghost) (Δ2 : Ctx), Inv (scopedEngineWorld scope ck3.en) G3 Δ2 ck3.en ∧ OuterOK rows1 ck3.en ∧
      ((ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation) →
        WorldExtends (scopedEngineWorld scope ck1.en) (scopedEngineWorld scope ck3.en)) ∧
      ck3.en.env = inp.env ∧ ck3.en.context = ctx ∧ ck3.en.known = kn2 ∧ Δ2.params = v.val ∧ Δ2.unsafe_ = unsafe_ ∧ Δ2.partial_ = false ∧
      TermArenasExtend ck1.en.t.scope ck3.en.t.scope ∧ ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added) ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = inp.env ∧ ck0.en.context = ctx ∧
        CtorCert rows1 (scopedEngineWorld scope ck3.en) G3.locals Δ2 ck0 ck3 x inds params levels ul .Positive sh)
        ctors.val shapes.val ∧
      EnvOK ck3.en.t inp.env ctxW rows1 ∧
      ck3.en.s.generation = s.generation ∧ ck3.en.s.native = ck2.en.s.native ∧
      ck3.en.s.verdict_known = ck2.en.s.verdict_known := by
  have hk2 : ck2.en.known = kn2 := Result.ok_injective ((checker_continuing_fields hc2).2.2.2.symm.trans hkn)
  obtain ⟨G2, Δ2', hinv2, hX2, ho2, hloc2, ht2, hev2, hctx2, hpar2, huns2, hpart2⟩ :
      ∃ G2 Δ2', Inv (scopedEngineWorld scope ck2.en) G2 Δ2' ck2.en ∧
        ((ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation) →
          WorldExtends (scopedEngineWorld scope ck1.en) (scopedEngineWorld scope ck2.en)) ∧ OuterOK rows1 ck2.en ∧ ck2.en.locals = ck1.en.locals ∧
        ck2.en.t = ck1.en.t ∧ ck2.en.env = inp.env ∧ ck2.en.context = ctx ∧ Δ2'.params = v.val ∧ Δ2'.unsafe_ = unsafe_ ∧ Δ2'.partial_ = false := by
    by_cases hr : ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation
    · obtain ⟨rfl, hauth⟩ := hreuse hr
      obtain ⟨G2, Δ2', hinv2, ho2, hX, -, hloc2, -, ht2, hev2, hctx2, -, hpar2, huns2, hpart2⟩ :=
        phase_selected hinv1 ho1 hE1 hsub1 hnames hkn hKO hauth hsel native nativeOld hNat hc2
      exact ⟨G2, Δ2', hinv2, fun _ => hX, ho2, hloc2, ht2, hev2, hctx2, hpar2, huns2, hpart2⟩
    · obtain ⟨g, hg, hne⟩ : ∃ g, ck1.en.s.generation = some g ∧ g ≠ ctx.generation := by
        cases hgen : ck1.en.s.generation with
        | none => exact absurd (.inl hgen) hr
        | some g => exact ⟨g, rfl, fun e => hr (.inr (by rw [hgen, e]))⟩
      obtain ⟨G2, Δ2', hinv2, ho2, -, hloc2, -, ht2, hev2, hctx2, -, -, hpar2, huns2, hpart2⟩ :=
        phase_selected_reset ho1 hE1 hkn hKO hg hne hsel native nativeOld hNat hc2
      exact ⟨G2, Δ2', hinv2, fun h => absurd h hr, ho2, hloc2, ht2, hev2, hctx2, hpar2, huns2, hpart2⟩
  obtain ⟨G3, hq3, -, -, hcerts⟩ := check_ctors_ok hcc
    (fun x hx => ⟨(hsafe x hx).trans huns2.symm, ho2.decodes (by rw [ht2]; exact hctys x hx)⟩) hinv2 ho2
    (by rw [ht2]; exact hrl) himp0 (by rw [ht2, hloc2]; exact hps) (by rw [hloc2]; exact hvfp)
    (fun g hg => by rw [checker_continuing_gadgets hc2] at hg; cases hg)
  have hev3 : ck3.en.env = inp.env := by rw [hq3.env, hev2]
  have hctx3 : ck3.en.context = ctx := by rw [hq3.context, hctx2]
  have hxN3 : TermArenasExtend ck1.en.t.scope ck3.en.t.scope := by
    have := hq3.xN; rw [ht2] at this; exact this
  have hxL3 : ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels := by
    have := hq3.xL; rw [ht2] at this; exact this
  have hEL3 : EnvOK ck3.en.t inp.env ctxW rows1 :=
    hEL.grow hxN3 ho1.levels.mem hq3.outer.levels.mem hxL3
  obtain ⟨added, hadd⟩ := hq3.locals
  refine ⟨G3, Δ2', hq3.inv, hq3.outer, fun h => (hX2 h).trans hq3.wx, hev3, hctx3, by rw [hq3.known]; exact hk2,
    hpar2, huns2, hpart2, hxN3, hxL3, ⟨added, by rw [hadd, hloc2]⟩,
    hcerts.imp fun _ _ ⟨ck0, he, hc, hcert⟩ => ⟨ck0, by rw [he, hev2], by rw [hc, hctx2], hcert⟩,
    hEL3,
    hq3.generation.trans (checker_continuing_generation hc2), hq3.native, hq3.verdictKnown⟩


/-- A telescope walk of `check_ctor` appends one bound handle per step. -/
theorem ctorTele_grow {nodes : Nat → Option expr_ast.Node} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {f : inductive.Fields}
    {inds : Slice inductive.Ind} {lvls : Slice U32}
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32} (h : CtorTele nodes (CtorStep rows W T Δ ckF np ps ul f inds lvls) s e xs s'' ef) :
    ∃ rest, s''.1 = s.1 ++ rest := by
  induction h with
  | stop => exact ⟨[], by simp⟩
  | pi _ hp _ ih =>
    obtain ⟨_, q, _, _, hs', -⟩ := hp
    obtain ⟨rest, hr⟩ := ih
    exact ⟨q :: rest, by rw [hr, hs']; simp⟩

/-- A `Positive` telescope walk of `check_ctor` over a closed constructor type, after the block's scoped
parameters, records shapes that each denote a closed raw term: a recursive field's shape binds the
parameters, the earlier fields and its arguments over its family. -/
theorem ctorTele_shapes {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {inds : Slice inductive.Ind}
    {lvls : Slice U32} {pqs : List (U32 × RawTerm)}
    (hps : List.Forall₂ (VarOK ckF.en.t.scope ckF.en.locals) ps.val pqs)
    (hTP : TeleScoped (fun _ => False) pqs)
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32}
    (h : CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δ ckF np ps ul .Positive inds lvls)
      s e xs s'' ef) :
    ∀ re, RawTermDenotes (termCell ckF.en.t.scope) e re → (∀ i, ¬ FreeIn i re) →
      TeleScoped (fun _ => False) s.1 → (s.1.length ≤ np.val → s.1 = pqs.take s.1.length) →
      (∀ rest, s''.1 = s.1 ++ rest → List.Forall₂ (VarOK ckF.en.t.scope ckF.en.locals) xs rest) →
      ∀ rs, List.Forall₂ (ShapeDen ckF.en.t.scope) s.2.2.val rs →
        (∀ rsh n, some (rsh, n) ∈ rs → ∀ i, ¬ FreeIn i rsh) →
        ∃ rs', List.Forall₂ (ShapeDen ckF.en.t.scope) s''.2.2.val rs' ∧
          ∀ rsh n, some (rsh, n) ∈ rs' → ∀ i, ¬ FreeIn i rsh := by
  induction h with
  | stop => exact fun _ _ _ _ _ _ rs h hc => ⟨rs, h, hc⟩
  | @pi s s' s'' e a b x ef xs hc hp ht ih =>
    intro re hre hcl hTs hpre hrest rs hrs hrsc
    obtain ⟨ck0, q, ra, d, hs', -, -, -, -, hra, -, hP, hFd⟩ := hp
    obtain ⟨ra0, rb0, hre0, hra0, hrb0⟩ := raw_inv hc hre
    subst hre0
    obtain rfl := RawTermDenotes.functional hra hra0
    -- the bound handle's local
    obtain ⟨r', hr'⟩ := ctorTele_grow ht
    have hvq : VarOK ckF.en.t.scope ckF.en.locals x q ∧
        ∀ rest, s''.1 = s'.1 ++ rest → List.Forall₂ (VarOK ckF.en.t.scope ckF.en.locals) xs rest := by
      have h1 := hrest (q :: r') (by rw [hr', hs']; simp)
      cases h1 with
      | cons hx hxs =>
        refine ⟨hx, fun rest hrs' => ?_⟩
        have : rest = r' := by
          rw [hr'] at hrs'
          exact (List.append_cancel_left hrs').symm
        rw [this]
        exact hxs
    have hraS : ∀ i, FreeIn i (ra.substBlock (s.1.map fun q => RawTerm.free q.1) 0) →
        addQs (fun _ => False) s.1 i.val := fun i hi => by
      rcases freeIn_substBlock hi with h | ⟨y, hy, h⟩
      · exact (hcl i (.inl h)).elim
      · obtain ⟨p, hp, rfl⟩ := freeIn_frees hy h
        exact .inr ⟨p, hp, rfl⟩
    have hrb0c : ∀ i, ¬ FreeIn i rb0 := fun i hi => hcl i (.inr hi)
    by_cases hlt : s.1.length < np.val
    · -- a parameter: the block's next parameter
      obtain ⟨hpx, -, hsh, -⟩ := hP hlt
      have hpl : s.1.length < pqs.length := by
        rw [← hps.length_eq]; exact (List.getElem?_eq_some_iff.mp hpx).1
      obtain ⟨qp, hqp, hvp⟩ := List.Forall₂.getElem?_left hps hpx
      obtain rfl := VarOK.functional hvq.1 hvp
      have hs1 : s'.1 = pqs.take s'.1.length := by
        rw [hs', hpre (Nat.le_of_lt hlt), List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left (Nat.le_of_lt hpl), List.take_add_one, hqp]
        simp
      exact ih rb0 hrb0 hrb0c (by rw [hs1]; exact hTP.take _) (fun _ => hs1) hvq.2 rs (by rw [hsh]; exact hrs)
        hrsc
    · obtain ⟨-, -, -, ⟨g, -, -, hUn⟩, -, hpos⟩ := hFd (Nat.le_of_not_lt hlt)
      have hqS : ∀ i, FreeIn i q.2 → addQs (fun _ => False) s.1 i.val := fun i hi =>
        hraS i (freeIn_unannotates hUn hi)
      have hTs' : TeleScoped (fun _ => False) s'.1 := by
        rw [hs']; exact hTs.append ⟨hqS, trivial⟩
      have hpre' : s'.1.length ≤ np.val → s'.1 = pqs.take s'.1.length := fun hle => by
        rw [hs', List.length_append, List.length_singleton] at hle
        omega
      obtain ⟨cA, cB, nm, po, -, -, -, -, -, -, -, -, -, hxN, -, hlB, -, ⟨-, hscope⟩, hsh⟩ := hpos rfl
      rcases hsh with ⟨-, hsh, -⟩ | ⟨fam, xs', i3, pps, rfam, hpo, hsh, -, hpps, hfam, hi3⟩
      · exact ih rb0 hrb0 hrb0c hTs' hpre' hvq.2 (rs ++ [none])
          (by rw [hsh]; exact List.rel_append hrs (.cons trivial .nil))
          (fun rsh n hm i => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hrsc rsh n hm i
            · simp at hm)
      · -- a recursive field: its shape is closed
        obtain ⟨ps', raw', hxs', hfam', hT, hR⟩ := hscope hTs hraS fam xs' hpo
        obtain rfl := RawTermDenotes.functional hfam (hfam'.mono hxN.cells)
        have hpq : pps = ps' :=
          forall₂_varOK_functional hpps (by simpa using hxs'.imp fun _ _ hv => hv.grow hxN hlB)
        subst hpq
        have hclosed : ∀ i, ¬ FreeIn i (bindRaw false (s.1 ++ pps) rfam) := by
          intro i hi
          rw [bindRaw_append] at hi
          exact bindRaw_scoped hTs (fun j hj => bindRaw_scoped hT hR j hj) i hi
        exact ih rb0 hrb0 hrb0c hTs' hpre' hvq.2 (rs ++ [some (bindRaw false (s.1 ++ pps) rfam, xs'.len.val)])
          (by rw [hsh]; exact List.rel_append hrs (.cons ⟨hi3, rfl⟩ .nil))
          (fun rsh n hm i => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hrsc rsh n hm i
            · simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, -⟩ := hm
              exact hclosed i)

/-- The constructors' certificates of `check_ctors` over closed constructor types, after the block's
scoped parameters, give the raw constructors `recursor_declarations` reads, with closed types and
shapes. -/
theorem ctorRaw_of_certs {W : World} {T : LocalTable} {Δ : Ctx} {ck' : check.Checker}
    {inds : Slice inductive.Ind} {params levels : Slice U32} {ul : Lvl} {Q : check.Checker → Prop}
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) params.val pqs)
    (hTP : TeleScoped (fun _ => False) pqs) :
    ∀ {cs : List inductive.Ctor} {shs : List (alloc.vec.Vec (Option (U32 × Usize)))},
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, Q ck0 ∧
        CtorCert rows W T Δ ck0 ck' x inds params levels ul .Positive sh) cs shs →
      (∀ c ∈ cs, ∃ raw, RawTermDenotes (termCell ck'.en.t.scope) c.d.ty raw ∧ ∀ i, ¬ FreeIn i raw) →
      ∃ crs, List.Forall₂ (CtorRaw ck'.en.t.scope) (cs.zip shs) crs ∧
        ∀ cr ∈ crs, (∀ i, ¬ FreeIn i cr.2.1) ∧ ∀ rsh n, some (rsh, n) ∈ cr.2.2 → ∀ i, ¬ FreeIn i rsh
  | _, _, .nil, _ => ⟨[], .nil, fun _ h => by cases h⟩
  | c :: cs, sh :: shs, .cons ⟨_, _, i0, xs, qsF, _, _, _, hi0, _, hrun, _, hT, _⟩ t, hty => by
    obtain ⟨raw, hr, hcl⟩ := hty c List.mem_cons_self
    obtain ⟨rs, hrs, hrsc⟩ := ctorTele_shapes hps hTP hT raw hr hcl trivial
      (fun _ => by simp) (fun rest he => by simp only [List.nil_append] at he; rw [← he]; exact hrun.1) ([] : List _) .nil
      (fun _ _ h => by cases h)
    obtain ⟨crs, hcrs, hcrsc⟩ := ctorRaw_of_certs hps hTP t fun c' hc' => hty c' (List.mem_cons_of_mem _ hc')
    refine ⟨(c, raw, rs) :: crs, .cons ⟨rfl, hr, hrs⟩ hcrs, fun cr hcr => ?_⟩
    rcases List.mem_cons.mp hcr with rfl | hcr
    · exact ⟨hcl, hrsc⟩
    · exact hcrsc cr hcr

/-- The eliminator universe of a family that may eliminate into any sort:
a fresh universe name, interned into the environment, and its level, interned into the term store. -/
theorem elim_universe_ok {ctx : synthetic.Context} {rows' : U32 → Option env.Decl} {t t' : term.Terms} {ev ev' : env.Environment}
    {ps : Slice U32} {n elim : U32}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev ctx rows') (hfu : inductive.fresh_universe ev ps = Result.ok (n, ev'))
    (hl : term.Terms.level t (level_ast.Univ.Param n) = Result.ok (elim, t')) :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧ t'.scope = t.scope ∧
      ArenaExtends t.u.levels t'.u.levels ∧ arenaCell t'.u.levels elim.val = some (level_ast.Univ.Param n) ∧
      EnvOK t' ev' ctx rows' ∧ ArenaExtends ev.names ev'.names := by
  obtain ⟨hk, hg, hkeep, hc⟩ := fresh_universe_interns hfu
  obtain ⟨ht', hok', hlw', hinst', hxL, hcell⟩ := terms_level_ok hok hlw hinst hl
  have hsc : t'.scope = t.scope := by rw [ht']
  refine ⟨hok', hlw', hinst', hsc, hxL, hcell, ?_, (hkeep hE.namesWF).2⟩
  exact (hE.intern hk hg hkeep hc (fresh_universe_map_flat hfu)).grow (by rw [hsc]; exact TermArenasExtend.refl _) hlw.mem hlw'.mem hxL

/-- The third checking phase of `generate_inner`: a fresh checker over the term store
and the environment with checked inductives, constructors, and (when large elimination is enabled)
the eliminator universe, starting from the reset store `checks3` at the captured context `ctx` and
the selected store `s`. -/
theorem generate_phase4 {cfg : limits.Config} {rows2 : U32 → Option env.Decl}
    {inp : parse.Input} {rest : nbe.Store} {ctx : synthetic.Context} {s0 checks3 s : nbe.Store}
    {v1 : alloc.vec.Vec U32} {unsafe_ : Bool} {ck7 : check.Checker}
    (hreset : nbe.Store.reset_keeping_verdicts s0 = Result.ok checks3)
    (hok7 : StoreOK inp.t.u.levels inp.t.scope) (hlw7 : LevelArenaWF inp.t.u.levels) (hinst7 : InstOK inp.t)
    (hE7 : EnvOK inp.t inp.env ctx rows2)
    {kn7 : nbe.Known} (hkn7 : nbe.Known.new inp.env ctx = Result.ok kn7) (hKO7 : KnownOK inp.env ctx kn7)
    (hsel : parse.Input.stage_store inp checks3 ctx = Result.ok (s, rest))
    (hws : check.Checker.with_safety cfg inp.t inp.env ctx s v1 unsafe_ = Result.ok ck7)
    (native : NativeOK (scopedEngineWorld scope ck7.en) ⟨s, inp.env⟩)
    (nativeOld : synthetic.Context.impl.known ctx = Result.ok checks3.verdict_known →
      NativeOK (scopedEngineWorld scope ck7.en) ⟨checks3, inp.env⟩)
    (hNat : ∀ n, (engineWorld ck7.en).authorized n → NatReservedOK (engineWorld ck7.en)) :
    ∃ (G7 : Ghost) (Δ7 : Ctx), Inv (scopedEngineWorld scope ck7.en) G7 Δ7 ck7.en ∧ OuterOK rows2 ck7.en ∧
      StoreInv (scopedEngineWorld scope ck7.en) G7 ck7.en.s inp.env ∧
      ck7.en.t = inp.t ∧ ck7.en.env = inp.env ∧ ck7.en.context = ctx ∧ ck7.en.known = kn7 ∧
      ck7.en.locals.val = [] ∧ Δ7.params = v1.val ∧ Δ7.unsafe_ = unsafe_ ∧
      Δ7.partial_ = false := by
  obtain ⟨ht, hev, hctx, hknew, -, -, -, -⟩ := checker_with_safety_fields hws
  have hkn' : ck7.en.known = kn7 := Result.ok_injective (hknew.symm.trans hkn7)
  have hW : WorldOf inp.t inp.env ctx kn7 (engineWorld ck7.en) := fun en ht' hev' hc' hk' =>
    engineWorld_congr (ht'.trans ht.symm) (hev'.trans hev.symm) (hc'.trans hctx.symm) (hk'.trans hkn'.symm)
  obtain ⟨⟨fresh, hdef, hchecks3⟩, _⟩ := reset_keeping_verdicts_spec hreset
  obtain ⟨selected, _, hc, hfields⟩ := stage_store_fields hsel
  have hs0 := (store_default_inv (W := scopedEngineWorld scope ck7.en) (env := inp.env) hdef).1
  have oldInv : StoreInv (scopedEngineWorld scope ck7.en) Ghost.init { checks3 with native := s.native } inp.env := by
    rw [hchecks3]
    exact hs0.transport (hnat := native) (by cases hs0.clearable; constructor <;> assumption)
      (fun _ _ h => h) rfl rfl (fun _ _ h => h) hs0.cache.scopes hs0.scopesValid hs0.scopesBound hs0.lastScopeValid
  obtain ⟨G', hinv, _, _, _⟩ := store_for_context_inv (fun _ => ⟨_, oldInv⟩) nativeOld hc
  have finalInv : StoreInv (scopedEngineWorld scope ck7.en) G' s inp.env := by
    rw [hfields]
    exact hinv.mono_world_with_native (.refl _) native
  obtain ⟨G7, Δ7, hinv7, ho7, -, hst7, ht7, hev7, hctx7, hkn7', hloc7, hp7, hu7, hpa7, -⟩ :=
    checker_with_safety_ok (scope := scope) (rows := rows2) hws hok7 hlw7 hinst7 hE7 hkn7 hKO7 hW hNat finalInv
  exact ⟨G7, Δ7, hinv7, ho7, hst7, ht7, hev7, hctx7, hkn7', hloc7, hp7, hu7, hpa7⟩

/-- The last phase of `generate_inner`: the generated recursors are declared
without their rules, the computation rules are checked, and the rules are installed, resetting the
checking store but its verdict map and key, whose positive entries come from the store handed to the phase or
the input's base verdicts. -/
theorem generate_phase5 {cfg : limits.Config} {ctx : synthetic.Context} {rows2 : U32 → Option env.Decl} {inpD : parse.Input}
    {t9 : term.Terms} {e : env.Environment} {decls : Slice env.Decl}
    {v2 : alloc.vec.Vec env.Decl} {inp3 inp4 inp5 : parse.Input}
    (hE9 : EnvOK t9 e ctx rows2) (hrows : ∀ d ∈ decls.val, RowOK t9 e d)
    (hwr : inductive.without_rules decls = Result.ok v2)
    (htD : inpD.t = t9) (heD : inpD.env = e)
    (hdc : inductive.declare inpD (alloc.vec.Vec.deref v2) = Result.ok (.Ok (), inp3))
    {checks checks4 checks5 : nbe.Store}
    (hEntry : GenerationCheckInput scope inp3 checks
      ((decls.val.map clearRules).foldl (fun r d => Function.update r d.name (some d)) rows2))
    (hcr : inductive.check_computation_rules inp3 cfg checks decls = Result.ok (.Ok (), inp4, checks4))
    (hir : inductive.install_rules inp4 checks4 decls = Result.ok (inp5, checks5)) :
    StoreOK inp5.t.u.levels inp5.t.scope ∧ LevelArenaWF inp5.t.u.levels ∧ InstOK inp5.t ∧
      TermArenasExtend t9.scope inp5.t.scope ∧ ArenaExtends t9.u.levels inp5.t.u.levels ∧
      inp5.env.names = e.names ∧ inp5.env.name_map = e.name_map ∧ inp5.env.name_keys = e.name_keys ∧
      inp5.env.name_intern = e.name_intern ∧
      (∀ W, NativeOK W ⟨checks5, inp5.env⟩ → StoreInv W Ghost.init checks5 inp5.env) ∧
      (∀ (n : U32) (d0 : env.Decl), rows2 n = some d0 →
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) n
          = some d0) ∧
      EnvOK inp5.t inp5.env ctx
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) ∧
      VerdictsFrom checks5 checks inpD.base_verdicts ∧
      inp5 = { inpD with t := inp5.t, env := inp5.env, context := inp5.context, generations := inp5.generations } ∧ ContextProgress inp5 inpD ∧
      (∀ d ∈ decls.val, d.unsafe_ = false →
        SafeHeads (termCell t9.scope) ((decls.val.map clearRules).foldl (fun r d => Function.update r d.name (some d)) rows2) d.ty ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, SafeHeads (termCell t9.scope)
            ((decls.val.map clearRules).foldl (fun r d => Function.update r d.name (some d)) rows2) rule.rhs) := by
  have hv := without_rules_val hwr
  have hslice : (alloc.vec.Vec.deref v2).val = decls.val.map clearRules :=
    (vec_deref_val v2).trans hv
  have hRowsWithout : ∀ d ∈ (alloc.vec.Vec.deref v2).val, RowOK t9 inpD.env d := by
    rw [hslice]
    intro d hd
    obtain ⟨orig, hmem, rfl⟩ := List.mem_map.mp hd
    rw [heD]
    exact (hrows orig hmem).clear_rules
  obtain ⟨h3, hp3, hn3, hm3, hk3, hi3, hFresh, hE3, _⟩ :=
    declare_ok hdc (heD.symm ▸ hE9) hRowsWithout
  rw [hslice] at hE3 hFresh
  have ht3 : inp3.t = t9 := (congrArg parse.Input.t h3).trans htD
  have hRows3 : ∀ d ∈ decls.val, RowOK inp3.t inp3.env d := by
    simpa only [RowOK, ht3, hn3, heD] using hrows
  obtain ⟨h4, hs4, hl4, hi4, hN, hL, hprov, _, hSafeHeads⟩ :=
    computationRulesFrame _ _ _ _ _ _ hcr hEntry (fun d hd => (hRows3 d hd).computationHandles hEntry.storeOK.terms.store)
  have he4 : inp4.env = inp3.env := by simpa only using congrArg parse.Input.env h4
  have hE4 : EnvOK inp4.t inp4.env ctx
      ((decls.val.map clearRules).foldl (fun r d => Function.update r d.name (some d)) rows2) := by
    rw [he4]
    exact (ht3.symm ▸ hE3).grow hN hEntry.levelWF.mem hl4.mem hL
  have hRows4 : ∀ d ∈ decls.val, RowOK inp4.t inp4.env d :=
    fun d hd => (hRows3 d hd).mono hN hEntry.levelWF.mem hl4.mem hL (congrArg env.Environment.names he4)
  obtain ⟨ht5, hn5, hm5, hk5, hi5, ⟨fresh, _, h5store⟩, hReset, hE5, h5⟩ :=
    install_rules_ok hir hE4 hRows4
  have hp4 : ContextProgress inp4 inp3 := ContextProgress.of_eq
    (by simpa only using congrArg parse.Input.context h4)
    (by simpa only using congrArg parse.Input.generations h4)
  have hp5 : ContextProgress inp5 inp4 := ContextProgress.of_eq
    (by simpa only using congrArg parse.Input.context h5)
    (by simpa only using congrArg parse.Input.generations h5)
  have hbase : inp3.base_verdicts = inpD.base_verdicts := by
    simpa only using congrArg parse.Input.base_verdicts h3
  rw [hbase] at hprov
  refine ⟨ht5.symm ▸ hs4, ht5.symm ▸ hl4, ht5.symm ▸ hi4, by rw [ht5, ← ht3]; exact hN,
    by rw [ht5, ← ht3]; exact hL, by rw [hn5, he4, hn3, heD], by rw [hm5, he4, hm3, heD],
    by rw [hk5, he4, hk3, heD], by rw [hi5, he4, hi3, heD], fun W => hReset W inp5.env,
    ?_, ?_, (VerdictsFrom.of_eq _ (congrArg nbe.Store.native h5store)
      (congrArg nbe.Store.verdict_known h5store)).trans hprov, ?_, hp5.trans (hp4.trans hp3),
    by simpa only [ht3] using hSafeHeads⟩
  · intro n d hd
    have hf : n ∉ decls.val.map (·.name) := by
      simpa only [List.map_map, Function.comp_def, clearRules_name] using hFresh n d hd
    exact (foldl_update_eq_of_forall_ne (·.name) id decls.val _ n (by
      intro x hx hxn
      exact hf (List.mem_map.mpr ⟨x, hx, hxn⟩))).trans hd
  · rw [foldl_update_clearRules] at hE5
    rw [ht5]
    exact hE5
  · rw [h5, h4, h3]



/-- A recursor row whose type and rule right-hand sides are closed is admissible when its name is an
interned name, reserved names are safe, and it is not partial. -/
theorem RowOK.recursor {t : term.Terms} {ev : env.Environment} {d : env.Decl} {np ni nm nmin : Usize}
    {rules : alloc.vec.Vec env.Rule} {k : Bool} {ind : U32}
    (hk : d.kind = .Recursor np ni nm nmin rules k ind) (hty : TermClosed t d.ty)
    (hrhs : ∀ r ∈ rules.val, TermClosed t r.rhs)
    (hres : ∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts → d.unsafe_ = false)
    (hpart : d.«partial» = false) (hname : d.name.val < arenaLen ev.names) : RowOK t ev d := by
  refine ⟨hty, ?_, ?_, ?_, ?_, fun text hc ht => ⟨hres text hc ht, hpart⟩, hname, ?_⟩
  · intro _ _ h; rw [hk] at h; cases h
  · intro _ _ _ _ _ _ _ r h hm
    rw [hk] at h
    cases h
    exact hrhs r hm
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; rw [hk] at h; cases h
  · intro _ _ _ h; rw [hk] at h; cases h
  · intro _ h; rw [hk] at h; cases h

theorem mem_zipIdx_get {α : Type} : ∀ {l : List α} {k : Nat} {x : α × Nat}, x ∈ l.zipIdx k →
    k ≤ x.2 ∧ l[x.2 - k]? = some x.1
  | [], _, _, h => by cases h
  | a :: l, k, x, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := mem_zipIdx_get h
      refine ⟨by omega, ?_⟩
      rw [show x.2 - k = (x.2 - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact h2

/-- The generated recursor rows are admissible when their types and rule right-hand sides are closed,
their names are interned, and a recursor with a reserved name belongs to a safe family. -/
theorem declOut_rowOK {self : inductive.Recursors} {inds : List inductive.Ind}
    {N : scope_backend.Storage} {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {np nInds : Usize}
    {k has_large_elim : Bool}
    {t : term.Terms} {ev : env.Environment} {decls : List env.Decl}
    (hd : List.Forall₂ (DeclOut self inds N Pv Mv Miv P M Mi Rs Is np nInds k has_large_elim) decls (inds.zipIdx 0))
    (hcl : ∀ d ∈ decls, TermClosed t d.ty ∧ ∀ np ni nm nmin (rules : alloc.vec.Vec env.Rule) k ind,
      d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, TermClosed t r.rhs)
    (hnm : ∀ n ∈ self.names.val, n.val < arenaLen ev.names)
    (hrsv : ∀ (i : Nat) (n : U32) (ind : inductive.Ind), self.names.val[i]? = some n → inds[i]? = some ind →
      ∀ text, arenaCell ev.names n.val = some text → text ∈ reservedTexts → ind.d.unsafe_ = false) :
    ∀ d ∈ decls, RowOK t ev d := by
  intro d hdm
  obtain ⟨ik, hik, hD⟩ := List.Forall₂.mem_left hd hdm
  obtain ⟨iq, -, hname, -, hunsafe, hpart, -, rules, hk, -⟩ := hD
  obtain ⟨-, hget⟩ := mem_zipIdx_get hik
  rw [Nat.sub_zero] at hget
  obtain ⟨hty, hrhs⟩ := hcl d hdm
  exact RowOK.recursor hk hty (hrhs _ _ _ _ _ _ _ hk)
    (fun text hc ht => by rw [hunsafe]; exact hrsv ik.2 d.name ik.1 hname hget text hc ht) hpart
    (hnm _ (List.mem_of_getElem? hname))


private theorem captured_nat_reserved {entry : parse.Input} {checks : nbe.Store}
    (p : PackageCapture entry checks) (track : CacheTracked entry)
    {en : nbe.Engine} (he : en.env = entry.env) (hc : en.context = p.ctx)
    (hk : en.known = p.ctx.known) (hE : EnvOK en.t entry.env p.ctx rows) :
    NatReservedOK (engineWorld en) := by
  apply natReservedOK_engine (rows := rows)
  · simpa only [he, hc] using hE
  · simpa only [he, hc, hk] using p.knownOK track.cached.1
  · intro text fixed n resolves
    rw [he, hc] at resolves
    exact p.resolve_present track.cached track.total track.route hE.table text fixed n resolves

private theorem generation_context_eq {before after : parse.Input}
    (progress : ContextProgress after before)
    (issued : before.context.generation.val ≤ before.generations.val)
    (same : before.context.generation = after.context.generation) :
    after.context = before.context := by
  rcases progress.2 with equal | fresh
  · exact equal
  · rw [← same] at fresh
    exact (Nat.not_lt_of_ge issued fresh).elim

private theorem envOK_of_same_lookup {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows)
    (hlook : ∀ n, lookupDeclInMap ev'.decls n = lookupDeclInMap ev.decls n)
    (hcc : ev'.checking_cache = ev.checking_cache ∨ ev'.checking_cache = none)
    (hnames : ev'.names = ev.names) (hmap : ev'.name_map = ev.name_map)
    (hflat : ev'.decls.flat = ev.decls.flat) :
    EnvOK t ev' ctx rows where
  table := {
    map := fun n => (hlook n).trans (hE.table.map n)
    names := hE.table.names
    dense := fun c ds hc hds => by
      rcases hcc with h | h
      · rw [h] at hc; exact hE.table.dense c ds hc hds
      · rw [h] at hc; cases hc
    metaAbsent := fun c ms hc hms => by
      rcases hcc with h | h
      · rw [h] at hc; exact hE.table.metaAbsent c ms hc hms
      · rw [h] at hc; cases hc
    metaClass := fun c ms hc hms => by
      rcases hcc with h | h
      · rw [h] at hc; exact hE.table.metaClass c ms hc hms
      · rw [h] at hc; cases hc
    metaNonrec := fun c ms hc hms => by
      rcases hcc with h | h
      · rw [h] at hc; exact hE.table.metaNonrec c ms hc hms
      · rw [h] at hc; cases hc
    metaPresent := fun c ms hc hms => by
      rcases hcc with h | h
      · rw [h] at hc; exact hE.table.metaPresent c ms hc hms
      · rw [h] at hc; cases hc
  }
  tyClosed := hE.tyClosed
  valueClosed := hE.valueClosed
  rhsClosed := hE.rhsClosed
  resLevel := hE.resLevel
  ctorFields := hE.ctorFields
  reservedSafe := fun n d text hn hc ht => hE.reservedSafe n d text hn (hnames ▸ hc) ht
  reservedNamed := fun text n ht hr => by
    rw [hnames]
    apply hE.reservedNamed text n ht
    unfold synthetic.resolve at hr ⊢
    simpa only [env.Environment.impl.name_map, hmap] using hr
  rowsNamed := fun n d hn => hnames ▸ hE.rowsNamed n d hn
  namesWF := hnames ▸ hE.namesWF
  declsFlat := fun fm hfm => hE.declsFlat fm (hflat ▸ hfm)
  nameMapFlat := hmap ▸ hE.nameMapFlat
  quotKind := hE.quotKind

open scoped Model.ProofParts

start_proof generate_inner_ok_parts {scope : CheckScope} {cfg : limits.Config} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    {inp : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {G : Ghost}
    (hokI : StoreOK inp.t.u.levels inp.t.scope) (hlwI : LevelArenaWF inp.t.u.levels) (hinstI : InstOK inp.t)
    (hEI : EnvOK inp.t inp.env ctx rows)
    (hntI : NameTablesOK inp.env) (hcI : inp.env.compact_name_intern = none)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < termLen inp.t.scope)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < termLen inp.t.scope)
    (hfs : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d)
    (hcfs : ∀ c ∈ ctors.val, DeclFacts inp.t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32)
    (hflags : ∀ c ∈ ctors.val, ∀ i ∈ inds.val, c.d.unsafe_ = i.d.unsafe_)
    (hrlen : inds.val.length ≤ recnames.val.length) (hrn : ∀ n ∈ recnames.val, n.val < arenaLen inp.env.names)
    (hrsv : ∀ (i : Nat) (n : U32) (ind : inductive.Ind), recnames.val[i]? = some n → inds.val[i]? = some ind →
      ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts → ind.d.unsafe_ = false)
    -- the calls of the run
    {t : term.Terms} {i0 : inductive.Ind} {levels params names recps : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {res elim : U32} {ils : alloc.vec.Vec U32}
    {recursive : Bool} {decls : alloc.vec.Vec env.Decl}
    {ck0 ck1 ck2 ck3 ck7 ck8 : check.Checker}
    {saved : env.SavedDecls} {evSaved restored truncated : env.Environment} {savedWritten : Option Usize}
    {tempInp inp1 before2 before3 : parse.Input} {t7 : term.Terms}
    {e7 : env.Environment} {checksIn checks3 : nbe.Store}
    (p1 : PackageCapture { inp with t } checksIn)
    (p2 : PackageCapture tempInp ck1.en.s)
    (p3 : PackageCapture { before3 with t := t7, env := e7 } checks3)
    {depCtx : synthetic.Context} {declared checked out : parse.Input} {rulesChecks checksOut : nbe.Store}
    {without : alloc.vec.Vec env.Decl}
    (hi0 : inds.val[0]? = some i0)
    (hpl : term.Terms.param_levels inp.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t))
    (hws : check.Checker.with_safety cfg t inp.env p1.ctx p1.selected i0.d.params i0.d.unsafe_ = Result.ok ck0)
    (hfd : inductive.check_formers_and_domains ck0 inds ctors i0.params (alloc.vec.Vec.new U32) =
      Result.ok (.Ok (res, ils), ck1, params))
    (hrec : inductive.has_recursive_ctor ck1.en.t inp.env ctors (alloc.vec.Vec.deref names) = Result.ok recursive)
    (hprojs : inductive.init_projs_eta inds recursive = Result.ok (.Ok ()))
    (hk : inductive.init_k_target ck1.en.t inds ctors res = Result.ok (.Ok ()))
    (hle : inductive.check_large_elim ck1.en.t inds res = Result.ok (.Ok ()))
    (hsave : SaveDeclsStep inp.env saved evSaved)
    (hwritten : env.Environment.written_len evSaved = Result.ok savedWritten)
    (haxioms : inductive.declare_inductive_formers_as_axioms
      { inp with t := ck1.en.t, env := evSaved, transaction_failed := true } inds = Result.ok (.Ok (), tempInp))
    (hc2 : check.Checker.continuing cfg tempInp.t tempInp.env p2.ctx p2.selected i0.d.params i0.d.unsafe_
      ck1.en.locals ck1.en.local_binders = Result.ok ck2)
    (hcc : inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) res
      i0.is_impredicative .Positive = Result.ok (.Ok shapes, ck3))
    (heta : inductive.check_eta_certified_shape inds (alloc.vec.Vec.deref shapes) = Result.ok (.Ok ()))
    (hrestore : env.Environment.restore_decls tempInp.env saved = Result.ok restored)
    (htrunc : env.Environment.truncate_writes restored savedWritten = Result.ok truncated)
    (hrefresh : parse.views.Input.refresh_context
      { tempInp with t := ck3.en.t, transaction_failed := inp.transaction_failed, env := truncated } false =
      Result.ok inp1)
    (hreset : nbe.Store.reset_keeping_verdicts ck3.en.s = Result.ok checks3)
    (hdci : inductive.declare_checked_inductives inp1 inds ctors
      (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = Result.ok (.Ok (), before2))
    (hdc : inductive.declare_constructors before2 ctors i0.params = Result.ok (.Ok (), before3))
    (hbr : (if i0.has_large_elim then do
          let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref i0.d.params)
          let recParams ← alloc.vec.Vec.insert i0.d.params 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level before3.t (.Param freshName)
          Result.ok (nextTerms, nextEnv, recParams, elimLevel)
        else Result.ok (before3.t, before3.env, i0.d.params, 0#u32)) = Result.ok (t7, e7, recps, elim))
    (hws7 : check.Checker.with_safety cfg t7 e7 p3.ctx p3.selected recps i0.d.unsafe_ = Result.ok ck7)
    (hrd : inductive.recursor_declarations ck7 inds ctors (alloc.vec.Vec.deref shapes) recnames
      (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) i0.is_k i0.has_large_elim elim =
      Result.ok (.Ok decls, ck8))
    (hdep : parse.views.Input.context { before3 with t := ck8.en.t, env := e7 } = Result.ok depCtx)
    (hwr : inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without)
    (hdcl : inductive.declare { before3 with t := ck8.en.t, env := e7 } (alloc.vec.Vec.deref without) =
      Result.ok (.Ok (), declared))
    (hcr : inductive.check_computation_rules declared cfg ck8.en.s (alloc.vec.Vec.deref decls) =
      Result.ok (.Ok (), checked, rulesChecks))
    (hir : inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out, checksOut))
    -- the entry: a fresh capture, its verdict holders and its store at the captured context
    (T : CacheTrack inp inp)
    (holder : HolderOK inp.t inp.env checksIn.verdict_known checksIn.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (hScopeIn : ScopeHolder scope checksIn.verdict_known checksIn.native)
    (hScopeBase : ScopeHolder scope inp.base_verdicts.1 inp.base_verdicts.2)
    {W0 : World} (hW0 : WorldExtends W0 (scope.world (staticWorld inp.t inp.env inp.context inp.context.known)))
    (hst : StoreInv W0 G checksIn inp.env) :
    ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (pqs : List (U32 × RawTerm)) (ds : List env.Decl)
      (G3 : Ghost) (Δ3 : Ctx) (G7 : Ghost) (Δ7 : Ctx),
      Inv (scopedEngineWorld scope ck1.en) G1 Δ1 ck1.en ∧ WorldExtends (scope.world (staticWorld inp.t inp.env inp.context inp.context.known)) (scopedEngineWorld scope ck1.en) ∧
      EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
      (ck1.en.env = inp.env ∧ ck3.en.env.name_map = inp.env.name_map) ∧
      Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
      LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
      List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
      List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val i0.d.params.val ∧
      (∀ ind ∈ inds.val, FormerCert (scopedEngineWorld scope ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val
        ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
      (∀ s (hs : s < inds.val.length), ∃ xs, xs.length = i0.params.val + (inds.val[s]'hs).indices.val ∧
          FormerCertClean (scopedEngineWorld scope ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
            (inds.val[s]'hs).d.ty i0.params.val xs ul ∧
          (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
            ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
          ∀ k (hk : k < xs.length), BinderPolarity (scopedEngineWorld scope ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
            (decide (s = 0)) i0.params.val k (xs[k]'hk)) ∧ GadgetsInv ck1.en.t rows ck1.gadgets ∧
      OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs ∧
      (∀ bytes, (∀ ind ∈ inds.val, RawLit bytes inp.t.scope ind.d.ty) →
        (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit bytes inp.t.scope root) →
        ∀ q ∈ pqs, ¬ RawHasLit (strGate bytes) q.2) ∧ TeleScoped (fun _ => False) pqs ∧ ValueFree ck1.en.locals pqs ∧
      params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (termCell ck1.en.t.scope) c.d.ty raw →
        ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true)
          (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true)
          (inductive.literal_has_occ inp.env (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true) a) ∧
      (i0.is_impredicative = true → ul = Lvl.zero) ∧
      (∀ ind ∈ inds.val, ind.is_impredicative = i0.is_impredicative ∧ ind.has_large_elim = i0.has_large_elim) ∧
      (∀ ind ∈ inds.val,
        (ind.has_projections = true →
          ind.ctors.val.length = 1 ∧ ind.indices.val = 0 ∧ ind.is_impredicative = false) ∧
        (ind.has_eta = true → ind.has_projections = true ∧ recursive = false)) ∧
      ((i0.is_k = true →
          inds.val.length = 1 ∧ universe.Terms.level_eq ck1.en.t res 0#u32 = Result.ok true ∧
          i0.ctors.val.length = 1 ∧ ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
        (∀ ind ∈ inds.val, ind.is_k = i0.is_k)) ∧
      (i0.has_large_elim = true →
        i0.is_impredicative = false ∧
        (term.Terms.positive ck1.en.t res = Result.ok true ∨
          (inds.val.length = 1 ∧
            (i0.ctors.val.length = 0 ∨
              (i0.ctors.val.length = 1 ∧ (i0.has_eta = true ∨ i0.is_k = true)))))) ∧
      ((∃ ind ∈ inds.val, ind.has_eta = true) →
        (∀ ind ∈ inds.val, ind.nested.val = 0) ∧
        (∀ sh ∈ shapes.val, ∀ o ∈ sh.val, o = none)) ∧
      (∀ i ∈ inds.val.take ils.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
      ils.val.length = inds.val.length ∧
      (Inv (scopedEngineWorld scope ck3.en) G3 Δ3 ck3.en ∧
        OuterOK (inds.val.foldl (fun (r : U32 → Option env.Decl) (i : inductive.Ind) =>
          Function.update r i.d.name (some (axiomRow i))) rows) ck3.en ∧
        ck3.en.context = p2.ctx ∧ ck3.en.known = p2.ctx.known ∧ ck3.en.env.names = ck1.en.env.names ∧
        (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧
      ((∀ (i : Nat) (text : Str) (o : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o → parse.views.Input.spelling inp text = Result.ok o) ∧
        (∀ (i : Nat) (text : Str) (o1 o3 : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o1 → (knownOptions ck3.en.known)[i]? = some o3 →
          o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ inds.val.map (·.d.name), o3 = some n ∧ arenaCell inp.env.names n.val = some text)) ∧
        ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck3.en.known)[i]? = some (some m) →
          nameGet ck3.en.env text = Result.ok (some m) ∧
            ((inds.val.foldl (fun (r : U32 → Option env.Decl) (i : inductive.Ind) =>
              Function.update r i.d.name (some (axiomRow i))) rows) m).isSome) ∧
      NameTablesOK ck3.en.env ∧
      LevelArenaWF ck3.en.t.u.levels ∧
      (p2.ctx = p1.ctx → WorldExtends (scopedEngineWorld scope ck1.en) (scopedEngineWorld scope ck3.en)) ∧
      WorldExtends (scopedEngineWorld scope ck1.en) (scopedEngineWorld scope { ck3.en with known := ck1.en.known }) ∧
      TermArenasExtend inp.t.scope ck1.en.t.scope ∧
      TermArenasExtend ck1.en.t.scope ck3.en.t.scope ∧
      ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
        ck0.en.context = p2.ctx ∧
        CtorCert (inds.val.foldl (fun (r : U32 → Option env.Decl) (i : inductive.Ind) =>
            Function.update r i.d.name (some (axiomRow i))) rows)
          (scopedEngineWorld scope ck3.en) G3.locals Δ3 ck0 ck3 x inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
          ul .Positive sh) ctors.val shapes.val ∧
      t7.scope = ck3.en.t.scope ∧ t7.instance_params = ck3.en.t.instance_params ∧
      ArenaExtends ck3.en.t.u.levels t7.u.levels ∧
      Inv (scopedEngineWorld scope ck7.en) G7 Δ7 ck7.en ∧
      OuterOK (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
        ck7.en ∧
      ck7.en.t = t7 ∧
      ck7.en.env = e7 ∧ ck7.en.context = p3.ctx ∧
      (i0.has_large_elim = false → e7 = before3.env ∧ t7 = ck3.en.t) ∧
      (i0.has_large_elim = true → ∃ n, inductive.fresh_universe before3.env (alloc.vec.Vec.deref i0.d.params) = Result.ok (n, e7) ∧
        term.Terms.level ck3.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7)) ∧
      Δ7.params = recps.val ∧ (∀ i ∈ inds.val, i.d.ty.val < termLen ck7.en.t.scope) ∧
      (∀ i ∈ inds.val, RawScoped ck7.en.t.scope i.d.ty (fun _ => False)) ∧
      (∃ crs, List.Forall₂ (CtorRaw ck7.en.t.scope) (ctors.val.zip shapes.val) crs) ∧
      ctors.val.length = shapes.val.length ∧
      (i0.has_large_elim = false → elim = 0#u32 ∧ recps = i0.d.params) ∧
      (i0.has_large_elim = true → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
        recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
      res.val < arenaLen out.t.u.levels ∧
      TermArenasExtend inp.t.scope out.t.scope ∧ ArenaExtends inp.t.u.levels out.t.u.levels ∧
      TermArenasExtend ck3.en.t.scope out.t.scope ∧ ArenaExtends ck3.en.t.u.levels out.t.u.levels ∧
      TermArenasExtend ck8.en.t.scope out.t.scope ∧ ArenaExtends ck8.en.t.u.levels out.t.u.levels ∧
      ArenaExtends ck7.en.t.u.levels ck8.en.t.u.levels ∧
      ArenaExtends inp.env.names out.env.names ∧ NameTablesOK out.env ∧
      nbe.Known.new out.env ctx = nbe.Known.new inp.env ctx ∧
      (∀ W', NativeOK W' ⟨checksOut, out.env⟩ → StoreInv W' Ghost.init checksOut out.env) ∧
      (∀ d ∈ decls.val, RowOK out.t out.env d) ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) n = some d0) ∧
      EnvOK out.t out.env ctx (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) ∧
      (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) ∧
      (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) ∧
      VerdictsFrom checksOut checksIn inp.base_verdicts ∧
      IndexExtends inp.env.name_keys out.env.name_keys ∧
      out = { before3 with t := out.t, env := out.env, context := out.context, generations := out.generations } ∧
      ContextProgress out before3 ∧
      (∀ d ∈ decls.val, CountsBelow d) ∧
      SpellingAgrees { inp with t } p1.ctx ∧ SpellingAgrees tempInp p2.ctx ∧
      SpellingAgrees { before3 with t := t7, env := e7 } p3.ctx ∧
      (∀ d ∈ decls.val, d.unsafe_ = false →
        SafeHeads (termCell ck8.en.t.scope)
          ((decls.val.map clearRules).foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
              (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) d.ty ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, SafeHeads (termCell ck8.en.t.scope)
            ((decls.val.map clearRules).foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
                (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) rule.rhs) := by
  clear hdep hwritten
  let start : parse.Input := { inp with t }
  have initial : CacheTracked inp := ⟨inp, T⟩
  have entry1 : CacheTracked start := initial.congr rfl rfl rfl rfl
  have cache := T.cached
  have hEL := hEI.live_of_nameTables hntI
  have envCtx1 := PackageCapture.envCtx p1 entry1.cached entry1.total entry1.route
  have hK1 := p1.knownNew entry1.cached
  have hKO1 := p1.knownOK entry1.cached.1
  have hW1 : WorldOf inp.t inp.env p1.ctx p1.ctx.known (staticWorld inp.t inp.env p1.ctx p1.ctx.known) :=
    worldOf_static _ _ _ _
  obtain ⟨hsc0, _, _, _, hxLt0⟩ := (terms_param_levels_steps hpl).ok hokI hlwI hinstI
  have hxNt0 : TermArenasExtend inp.t.scope t.scope := by rw [hsc0]; exact .refl _
  have holderT := HolderOK.grow holder hxNt0 hxLt0 (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _)
  have baseT := HolderOK.grow base hxNt0 hxLt0 (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _)
  obtain ⟨_, _, _, _, key1, valid1, selected1⟩ :=
    stage_store_frame (p1.resolutions entry1.cached.1) holderT baseT p1.selectStore
  have hEI1 := envCtx1 _ _ hEL
  have validAtStart : VerdictsOK inp.t inp.env p1.ctx p1.selected.native := fun m hm =>
    NativeMatch.shrink hokI hlwI hEI1 hxNt0 hxLt0 (valid1 m hm)
  have hScope1 := ScopeHolder.of_provenance hScopeIn hScopeBase (stage_store_from p1.selectStore).2
  have nativeStart := hScope1.nativeOK_static (reader := inp.env) key1 (p1.live entry1.cached) (p1.resolutions entry1.cached.1) validAtStart
  have oldStart : synthetic.Context.impl.known p1.ctx = Result.ok checksIn.verdict_known →
      NativeOK (scope.world (staticWorld inp.t inp.env p1.ctx p1.ctx.known)) ⟨checksIn, inp.env⟩ := by
    intro hk0
    have same : p1.ctx.known = checksIn.verdict_known := by
      simpa [synthetic.Context.impl.known, p1.live entry1.cached] using hk0
    exact hScopeIn.nativeOK_static same.symm (p1.live entry1.cached) (p1.resolutions entry1.cached.1)
      (holder p1.ctx (same ▸ (p1.resolutions entry1.cached.1).headsAt))
  have hW0' : WorldExtends W0 (scope.world (staticWorld inp.t inp.env p1.ctx p1.ctx.known)) := by
    rw [p1.ctx_eq]
    exact hW0
  obtain ⟨G1', hst1, _⟩ := stage_store_inv hW0' hst p1.selectStore nativeStart oldStart
  obtain ⟨htc0, hevc0, hctxc0, hknc0, _⟩ := checker_with_safety_fields hws
  have hknown0 := Result.ok_injective (hknc0.symm.trans hK1)
  have nat1 : ∀ n, (staticWorld inp.t inp.env p1.ctx p1.ctx.known).authorized n →
      NatReservedOK (staticWorld inp.t inp.env p1.ctx p1.ctx.known) := by
    intro _ _
    rw [← engineWorld_eq_staticWorld (en := { ck0.en with t := inp.t }) rfl hevc0 hctxc0 hknown0]
    exact captured_nat_reserved p1 entry1 hevc0 hctxc0 hknown0 hEI1
  have native1 := (p1.checker_native entry1.cached.1 entry1.cached.2.1 holderT baseT hScopeIn hScopeBase htc0 hevc0 hctxc0 hknown0).2
  have store1 := checker_with_safety_store hws (by rw [key1]; exact hK1)
  obtain ⟨G1, Δ1, ul, hinv1, ho1, hX1, hev1, hctx1, hkn1, hpar1, huns1, hpart1, hxN1, hxL1, hrl,
    hlv, hlvC, hall, hallC, hgI1, ⟨pqs, hrun, hTP, hlitP, hvfP⟩, hplen, hrecF, hils, hE1Live, hgen1,
    hnat1, hvk1, hxLt1, himpZero, hunif⟩ :=
    generate_phase1 (scope := scope) hokI hlwI hinstI hEL envCtx1 hK1 hKO1 hW1 hst1 nat1 htys hctys hfs hi0 hpl hws native1
      hfd hrec
  have hScopeCk1 : ScopeHolder scope ck1.en.s.verdict_known ck1.en.s.native :=
    hScope1.of_eq (hnat1.trans store1.1) (hvk1.trans store1.2)
  have hProjsOk := init_projs_eta_ok hprojs
  have hKOk := init_k_target_ok hi0 hk
  have hLEOk := check_large_elim_ok hi0 hle
  have hEtaOk := check_eta_certified_shape_ok heta
  clear * - rows ctx inp inds ctors recnames hokI hlwI hEI hntI hcI htys hctys hfs hcfs
    hflags hrlen hrn hrsv t i0 levels params names recps shapes res elim ils recursive decls
    ck1 ck2 ck3 ck7 ck8 saved evSaved restored truncated savedWritten tempInp inp1 before2 before3
    t7 e7 checksIn checks3 p1 p2 p3 declared checked out rulesChecks checksOut without hi0
    hsave haxioms hc2 hcc hrestore htrunc hrefresh hreset hdci hdc hbr hws7 hrd hwr hdcl hcr hir
    scope T holder base hScopeIn hScopeBase hScopeCk1 start initial entry1 cache hEL hsc0 selected1 store1 G1 Δ1 ul hinv1 ho1 hX1
    hev1 hctx1 hkn1 hpar1 huns1 hpart1 hxN1 hxL1 hrl hlv hlvC hall hallC hgI1 pqs hrun hTP hlitP
    hvfP hplen hrecF hils hE1Live hgen1 hnat1 hvk1 hxLt1 himpZero hunif hProjsOk hKOk hLEOk hEtaOk

resume_proof generate_inner_ok_parts := by
  -- Stage 2: save_decls, temporary axiom formers, check_ctors, restore_decls, refresh_context, reset_keeping_verdicts.
  obtain ⟨_, hsNames, hsMap, hsKeys, hsIntern, hsCC, hsComp, _, hsLook, hsFlat, _⟩ := save_decls_step_state hsave
  have hESaved : EnvOK ck1.en.t evSaved synthetic.Context.LIVE rows :=
    envOK_of_same_lookup hE1Live hsLook (.inl hsCC) hsNames hsMap hsFlat
  have hfs1 : ∀ i ∈ inds.val, DeclFacts ck1.en.t evSaved i.d := fun i hi => by
    obtain ⟨⟨raw, read, closed⟩, safe, bound⟩ := hfs i hi
    exact ⟨⟨raw, read.mono hxN1.cells, closed⟩, by rw [hsNames]; exact safe, by rw [hsNames]; exact bound⟩
  let enteredAx : parse.Input := { inp with t := ck1.en.t, env := evSaved, transaction_failed := true }
  obtain ⟨hrecordAx, ⟨progressAx, _⟩, hnAx, hmapAx, hkeysAx, hintAx, hsubAx, hEAxLive, -⟩ :=
    declare_inductive_formers_as_axioms_ok haxioms hESaved hfs1
  let rowsAx := inds.val.foldl (fun (r : U32 → Option env.Decl) (i : inductive.Ind) =>
    Function.update r i.d.name (some (axiomRow i))) rows
  change EnvOK ck1.en.t tempInp.env synthetic.Context.LIVE rowsAx at hEAxLive
  have hTempT : tempInp.t = ck1.en.t := congrArg parse.Input.t hrecordAx
  have hTempBase : tempInp.base_verdicts = inp.base_verdicts := by rw [hrecordAx]
  have hTempNames : tempInp.env.names = inp.env.names := hnAx.trans hsNames
  have hTempMap : tempInp.env.name_map = inp.env.name_map := hmapAx.trans hsMap
  have hTempKeys : tempInp.env.name_keys = inp.env.name_keys := hkeysAx.trans hsKeys
  have hTempIntern : tempInp.env.name_intern = inp.env.name_intern := hintAx.trans hsIntern
  have hSavedTrack : CacheTracked enteredAx := by
    obtain ⟨rows0, rows', hr0, hrw, spell⟩ := T.track
    have hRowsSaved : EnvRows evSaved rows' := {
      map := fun n => (hsLook n).trans (hrw.map n)
      names := hrw.names
      dense := fun c ds hc hds => by rw [hsCC] at hc; exact hrw.dense c ds hc hds
      metaAbsent := fun c ms hc hms => by rw [hsCC] at hc; exact hrw.metaAbsent c ms hc hms
      metaClass := fun c ms hc hms => by rw [hsCC] at hc; exact hrw.metaClass c ms hc hms
      metaNonrec := fun c ms hc hms => by rw [hsCC] at hc; exact hrw.metaNonrec c ms hc hms
      metaPresent := fun c ms hc hms => by rw [hsCC] at hc; exact hrw.metaPresent c ms hc hms
    }
    exact ⟨inp, T.cache, T.route, T.capturedTotal,
      ⟨rows0, rows', hr0, hRowsSaved, spell.keep (fun text _ => by unfold nameGet; rw [hsMap])⟩,
      T.tables.congr hsNames hsMap hsKeys hsIntern,
      by unfold NameMapTotal nameGet; rw [hsMap]; exact T.total,
      T.context, T.views, T.generations⟩
  have trackedTemp : CacheTracked tempInp :=
    declare_inductive_formers_as_axioms_trackP cacheTracked_trackPred haxioms hSavedTrack
  have envCtx2 := PackageCapture.envCtx p2 trackedTemp.cached trackedTemp.total trackedTemp.route
  have hK2 := p2.knownNew trackedTemp.cached
  have hKO2 := p2.knownOK trackedTemp.cached.1
  obtain ⟨htc2, hevc2, hctxc2, hknc2⟩ := checker_continuing_fields hc2
  have holder2 : HolderOK tempInp.t tempInp.env ck1.en.s.verdict_known ck1.en.s.native := by
    rw [hTempT, hvk1, hnat1, store1.1, store1.2]
    exact selected1.grow (by rw [hsc0]; exact hxN1) hxLt1 (by rw [hTempKeys]; exact .refl _)
      (by rw [hTempNames]; exact .refl _) (rowsKept_of_rows hEL.table hEAxLive.table hsubAx)
  have base2 : HolderOK tempInp.t tempInp.env tempInp.base_verdicts.1 tempInp.base_verdicts.2 := by
    rw [hTempBase, hTempT]
    exact base.grow hxN1 hxL1 (by rw [hTempKeys]; exact .refl _) (by rw [hTempNames]; exact .refl _)
      (rowsKept_of_rows hEL.table hEAxLive.table hsubAx)
  have hknown2 := Result.ok_injective (hknc2.symm.trans hK2)
  have native2 := (p2.checker_native trackedTemp.cached.1 trackedTemp.cached.2.1 holder2 base2 hScopeCk1 (by rw [hTempBase]; exact hScopeBase) htc2 hevc2 hctxc2 hknown2).2
  have nativeOld2 := p2.nativeOld trackedTemp.cached.1 trackedTemp.cached.2.1 holder2 hScopeCk1 htc2 hevc2 hctxc2 hknown2
  have hE2Ctx := envCtx2 _ _ hEAxLive
  have hNat2 : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en) := by
    intro _ _
    exact captured_nat_reserved p2 trackedTemp hevc2 hctxc2 (Result.ok_injective (hknc2.symm.trans hK2))
      (by rw [htc2, hTempT]; exact hE2Ctx)
  have reuse2 : (ck1.en.s.generation = none ∨ ck1.en.s.generation = some p2.ctx.generation) →
      p2.ctx.known = ck1.en.known ∧
        ∀ n, NativeMatch ck1.en.t ck1.en.env ck1.en.context n → NativeMatch ck1.en.t tempInp.env p2.ctx n := by
    intro retained
    have sameGen := retained_generation (hgen1.trans (stage_store_generation p1.selectStore)) retained
    have sameCtx : p2.ctx = p1.ctx := by
      rw [p2.ctx_eq, p1.ctx_eq] at sameGen ⊢
      exact generation_context_eq progressAx cache.2.2.1 sameGen
    refine ⟨by rw [sameCtx, hkn1], fun n hm => ?_⟩
    rw [hev1, hctx1] at hm
    rw [sameCtx]
    exact NativeMatch.mono (.refl _) (.refl _)
      (by rw [hTempKeys]; exact .refl _) (by rw [hTempNames]; exact .refl _)
      (fun text _ read => (resolve_nonlive_env (ev := inp.env) (p1.live entry1.cached) text).trans read)
      (declsKept_of_rows hEL.table hEAxLive.table hsubAx) hm
  obtain ⟨_, _, _, _, key2, _, selected2⟩ :=
    stage_store_frame (p2.resolutions trackedTemp.cached.1) holder2 base2 p2.selectStore
  have store2 := checker_continuing_store hc2 (by rw [key2]; exact hK2)
  rw [hTempT] at hc2
  obtain ⟨G3, Δ3, hinv3, ho3, hX13, hev3, hctx3, hk3, hpar3, huns3, hpart3,
    hxN3, hxL3, hloc3, hcerts, hE3Live, _, hnat3, hvk3⟩ :=
    generate_phase2 hinv1 ho1 hEAxLive hE2Ctx hsubAx
      (by rw [hTempNames, hev1]; exact .refl _) hK2 hKO2 reuse2 p2.selectStore hc2 native2 nativeOld2 hNat2
      (fun c hc => hflags c hc i0 (List.mem_of_getElem? hi0))
      (fun c hc => (hctys c hc).trans_le
        (arenaLen_le_of_extends hokI.terms.store.packed ho1.store.terms.store.packed hxN1.packed))
      (fun i0' hi0' => by rw [hi0] at hi0'; cases hi0'; rfl)
      hrl (by rw [vec_deref_val]; exact hrun) hvfP hcc
  clear * - scope rows ctx inp inds ctors recnames hokI hlwI hEI hntI hcI htys hfs hcfs hrlen hrn hrsv
    t i0 levels params names recps shapes res elim ils recursive decls ck1 ck3 ck7 ck8
    saved evSaved restored truncated savedWritten tempInp inp1 before2 before3 t7 e7 checksIn checks3
    p1 p2 p3 declared checked out rulesChecks checksOut without hi0 hsave haxioms hrestore htrunc
    hrefresh hreset hdci hdc hbr hws7 hrd hwr hdcl hcr hir T holder base hScopeIn hScopeBase start initial entry1 hEL
    store1 G1 Δ1 ul hinv1 ho1 hX1 hev1 hctx1 hkn1 hpar1 huns1 hpart1 hxN1 hxL1 hrl hlv hlvC hall
    hallC hgI1 pqs hrun hTP hlitP hvfP hplen hrecF hils hE1Live hgen1 hnat1 hvk1 himpZero hunif
    hProjsOk hKOk hLEOk hEtaOk hrecordAx hTempNames hTempMap hTempKeys hTempIntern hsubAx hEAxLive
    trackedTemp store2 G3 Δ3 hinv3 ho3 hX13 hev3 hctx3 hk3 hpar3 huns3 hpart3 hxN3 hxL3 hloc3
    hcerts hE3Live hnat3 hvk3

resume_proof generate_inner_ok_parts := by
  -- Restore declarations, refresh context, declare checked inductives & constructors, branch on has_large_elim.
  have hxN13 := hxN1.trans hxN3
  have hxL13 := hxL1.trans hxL3
  obtain ⟨hLookR, hCCR, hNamesR, hMapR, hKeysR, hInternR, hCompR, hFlatR, _, _, _, _⟩ :=
    restore_axiom_formers_step_state (inp0 := { inp with t := ck1.en.t }) hsave haxioms hrestore
  have hTruncEq := (truncate_writes_eq htrunc).1
  obtain ⟨hRefEq, _, _, _⟩ := refresh_context_progress hrefresh
  have hinp1T : inp1.t = ck3.en.t := by rw [hRefEq]
  have hinp1Env : inp1.env = truncated := by rw [hRefEq]
  have hinp1Base : inp1.base_verdicts = inp.base_verdicts := by rw [hRefEq, hrecordAx]
  have hNames1 : inp1.env.names = inp.env.names := by
    rw [hinp1Env, hTruncEq, hNamesR, hTempNames]
  have hMap1 : inp1.env.name_map = inp.env.name_map := by
    rw [hinp1Env, hTruncEq, hMapR, hTempMap]
  have hKeys1 : inp1.env.name_keys = inp.env.name_keys := by
    rw [hinp1Env, hTruncEq, hKeysR, hTempKeys]
  have hIntern1 : inp1.env.name_intern = inp.env.name_intern := by
    rw [hinp1Env, hTruncEq, hInternR, hTempIntern]
  have hFlat1 : inp1.env.decls.flat = inp.env.decls.flat := by
    rw [hinp1Env, hTruncEq, hFlatR]
  have hLook1 : ∀ n, lookupDeclInMap inp1.env.decls n = lookupDeclInMap inp.env.decls n := fun n => by
    rw [hinp1Env, hTruncEq]; exact hLookR n
  have hCC1 : inp1.env.checking_cache = none := by rw [hinp1Env, hTruncEq]; exact hCCR
  have hE1Rest : EnvOK inp1.t inp1.env synthetic.Context.LIVE rows := by
    rw [hinp1T]
    exact envOK_of_same_lookup (hEL.grow hxN13 hlwI.mem ho3.levels.mem hxL13)
      hLook1 (.inr hCC1) hNames1 hMap1 hFlat1
  have hViews1 : inp1.views = inp.views := by rw [hRefEq, hrecordAx]
  have tracked1 : CacheTracked inp1 := by
    obtain ⟨_, rows', _, hrw, spell⟩ := T.track
    have hRows1 : EnvRows inp1.env rows' := {
      map := fun n => (hLook1 n).trans (hrw.map n)
      names := hrw.names
      dense := fun _ _ hc _ => by rw [hCC1] at hc; cases hc
      metaAbsent := fun _ _ hc _ => by rw [hCC1] at hc; cases hc
      metaClass := fun _ _ hc _ => by rw [hCC1] at hc; cases hc
      metaNonrec := fun _ _ hc _ => by rw [hCC1] at hc; cases hc
      metaPresent := fun _ _ hc _ => by rw [hCC1] at hc; cases hc
    }
    have cacheTemp := trackedTemp.cached
    have allKnown (env' : env.Environment) : KnownResolutions env' tempInp.context tempInp.context.known := by
      intro i text o ht ho
      rw [resolve_nonlive_env cacheTemp.2.1 text (ev := tempInp.env)]
      exact cacheTemp.1 i text o ht ho
    have cached1 : CachedContextOK inp1 :=
      refresh_context_cached_of_wf
        (inp := { tempInp with t := ck3.en.t, transaction_failed := inp.transaction_failed, env := truncated })
        allKnown cacheTemp.2.1 cacheTemp.2.2.1 hrefresh
    exact ⟨inp1, CacheTrack.start cached1
      (SpellingRouteTotal.of_frame T.route (hViews1.trans T.views)
        (fun text hs => (show nameGet inp1.env text = nameGet inp.env text by unfold nameGet; rw [hMap1]).trans (spell.names text hs)))
      (by unfold NameMapTotal nameGet; rw [hMap1]; exact T.total)
      hRows1
      (T.tables.congr hNames1 hMap1 hKeys1 hIntern1)⟩
  have compact1 : inp1.env.compact_name_intern = none := by
    rw [hinp1Env, hTruncEq, hCompR, (declare_inductive_formers_as_axioms_frame haxioms).2.2.2.2.2,
      (save_decls_step_state hsave).2.2.2.2.2.2.1, hcI]
  have hfs13 : ∀ i ∈ inds.val, DeclFacts inp1.t inp1.env i.d := fun i hi => by
    obtain ⟨⟨raw, read, closed⟩, safe, bound⟩ := hfs i hi
    rw [hinp1T]
    exact ⟨⟨raw, read.mono hxN13.cells, closed⟩, by rw [hNames1]; exact safe, by rw [hNames1]; exact bound⟩
  obtain ⟨hrecord2, ⟨progress2, _⟩, hn2, hmap2, hkeys2, hint2, hres3, hCtorsFilt, ds, hds, hsub1, hE2Live, -⟩ :=
    declare_checked_inductives_ok hdci hE1Rest (hinp1T ▸ ho3.levels.mem) hi0 hfs13
  rw [hinp1T] at hE2Live hres3
  have hb2t : before2.t = ck3.en.t := (congrArg parse.Input.t hrecord2).trans hinp1T
  have hb2base : before2.base_verdicts = inp.base_verdicts := by rw [hrecord2, hinp1Base]
  have tracked2 : CacheTracked before2 :=
    declare_checked_inductives_trackP cacheTracked_trackPred hdci tracked1
  have compact2 : before2.env.compact_name_intern = none :=
    (declare_checked_inductives_compact hdci).trans compact1
  let rows2 := ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows
  let rows3 := ctors.val.foldl
    (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c))) rows2
  have hcs3 : ∀ c ∈ ctors.val, DeclFacts before2.t before2.env c.d ∧ c.fields.val ≤ 2 ^ 32 := by
    intro c hc
    obtain ⟨⟨⟨raw, read, closed⟩, safe, bound⟩, fields⟩ := hcfs c hc
    rw [hb2t]
    exact ⟨⟨⟨raw, read.mono hxN13.cells, closed⟩, by rw [hn2, hNames1]; exact safe, by rw [hn2, hNames1]; exact bound⟩, fields⟩
  obtain ⟨hrecord3, ⟨progress3, _⟩, hn3, hmap3, hkeys3, hint3, hsub2, hE5, -⟩ :=
    declare_constructors_ok hdc (hb2t.symm ▸ hE2Live) hcs3
  rw [hb2t] at hE5
  change EnvOK ck3.en.t before3.env synthetic.Context.LIVE rows3 at hE5
  have hb3t : before3.t = ck3.en.t := (congrArg parse.Input.t hrecord3).trans hb2t
  have hb3base : before3.base_verdicts = inp.base_verdicts := by rw [hrecord3, hb2base]
  have trackedCtors : CacheTracked before3 :=
    declare_constructors_trackP cacheTracked_trackPred hdc tracked2
  have compact3 : before3.env.compact_name_intern = none :=
    (declare_constructors_compact hdc).trans compact2
  have hnt3 : NameTablesOK before3.env :=
    ((hntI.congr hNames1 hMap1 hKeys1 hIntern1).congr hn2 hmap2 hkeys2 hint2).congr hn3 hmap3 hkeys3 hint3
  rw [hb3t] at hbr
  have hbranch : StoreOK t7.u.levels t7.scope ∧ LevelArenaWF t7.u.levels ∧ InstOK t7 ∧
      t7.scope = ck3.en.t.scope ∧ t7.instance_params = ck3.en.t.instance_params ∧
      ArenaExtends ck3.en.t.u.levels t7.u.levels ∧ EnvOK t7 e7 synthetic.Context.LIVE rows3 ∧
      ArenaExtends before3.env.names e7.names ∧ NameTablesOK e7 ∧
      nbe.Known.new e7 ctx = nbe.Known.new before3.env ctx ∧
      (i0.has_large_elim = false → elim = 0#u32 ∧ recps = i0.d.params) ∧
      (i0.has_large_elim = true → ∃ n, arenaCell t7.u.levels elim.val = some (level_ast.Univ.Param n) ∧
        recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
      (i0.has_large_elim = false → e7 = before3.env ∧ t7 = ck3.en.t) ∧
      (i0.has_large_elim = true → ∃ n, inductive.fresh_universe before3.env (alloc.vec.Vec.deref i0.d.params) = Result.ok (n, e7) ∧
        term.Terms.level ck3.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7)) := by
    cases hleCase : i0.has_large_elim with
    | false =>
      simp only [hleCase, Bool.false_eq_true, ↓reduceIte] at hbr
      have hb1 := Result.ok_injective hbr
      simp only [Prod.mk.injEq] at hb1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hb1
      exact ⟨ho3.store, ho3.levels, ho3.inst, rfl, rfl, .refl _, hE5, .refl _, hnt3, rfl,
        (fun _ => ⟨rfl, rfl⟩), (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), (fun h => by cases h)⟩
    | true =>
      simp only [hleCase, ↓reduceIte] at hbr
      obtain ⟨⟨n, e1⟩, hfu, run⟩ := bind_eq_ok hbr
      obtain ⟨recps1, hins, run⟩ := bind_eq_ok run
      obtain ⟨⟨elim1, t10⟩, hlev, run⟩ := bind_eq_ok run
      have outEq := Result.ok_injective run
      simp only [Prod.mk.injEq] at outEq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := outEq
      obtain ⟨hok', hlw', hinst', hsc, hxL, hcell, hE', hnm⟩ :=
        elim_universe_ok ho3.store ho3.levels ho3.inst hE5 hfu hlev
      obtain ⟨hknE, hnps, hntE⟩ := fresh_universe_ok (ctx := ctx) hnt3 compact3 hfu
      exact ⟨hok', hlw', hinst', hsc, by rw [(terms_level_ok ho3.store ho3.levels ho3.inst hlev).1],
        hxL, hE', hnm, hntE, hknE, (fun h => by cases h),
        (fun _ => ⟨n, hcell, vec_insert_zero hins, by simpa only [vec_deref_val] using hnps⟩),
        (fun h => by cases h), (fun _ => ⟨n, hfu, hlev⟩)⟩
  obtain ⟨hok7, hlw7, hinst7, hsc7, hip7, hxL7, hE7Live, hnm7, hnt7, hknE7, hbf, hbt, hbfe, hbte⟩ :=
    hbranch
  clear * - rows ctx inp inds ctors recnames hokI hEI hntI htys hfs hcfs hrlen hrn hrsv
    t i0 levels params names recps shapes res elim ils recursive decls ck1 ck3 ck7 ck8
    tempInp before2 before3 t7 e7 checksIn checks3 p1 p2 p3 declared checked out rulesChecks checksOut
    without hreset hws7 hrd hwr hdcl hcr hir scope holder base hScopeIn hScopeBase start entry1 hEL store1 G1 Δ1 ul hinv1 ho1
    hX1 hev1 hctx1 hkn1 hpar1 huns1 hpart1 hxN1 hxL1 hrl hlv hlvC hall hallC hgI1 pqs hrun hTP hlitP
    hvfP hplen hrecF hils hgen1 hnat1 hvk1 himpZero hunif hProjsOk hKOk hLEOk hEtaOk hrecordAx
    hTempNames hTempMap hTempKeys hTempIntern hsubAx hEAxLive trackedTemp store2 G3 Δ3 hinv3 ho3 hX13
    hev3 hctx3 hk3 hpar3 huns3 hpart3 hxN3 hxL3 hloc3 hcerts hnat3 hvk3 hxN13 hxL13 hNames1 hMap1
    hKeys1 hn2 hmap2 hkeys2 hres3 hCtorsFilt ds hds hsub1 hn3 hmap3 hkeys3 hsub2 hE5 hb3base
    trackedCtors compact3 hnt3 hok7 hlw7 hinst7 hsc7 hip7 hxL7 hE7Live hnm7 hnt7 hknE7 hbf hbt hbfe hbte rows3

resume_proof generate_inner_ok_parts := by
  let entry3 : parse.Input := { before3 with t := t7, env := e7 }
  have tracked3 : CacheTracked entry3 := by
    cases hleCase : i0.has_large_elim
    · exact trackedCtors.congr (hbfe hleCase).1 rfl rfl rfl
    · obtain ⟨n, hfu, _⟩ := hbte hleCase
      exact (trackedCtors.fresh_universe compact3 hfu).congr rfl rfl rfl rfl
  have maps3 : DeclsKept before3.env e7 ∧ IndexExtends before3.env.name_keys e7.name_keys := by
    cases hleCase : i0.has_large_elim
    · rw [(hbfe hleCase).1]; exact ⟨DeclsKept.refl _, .refl _⟩
    · obtain ⟨n, hfu, _⟩ := hbte hleCase
      exact ⟨(fresh_universe_interns hfu).1,
        IndexExtends.of_extends (fresh_universe_spell hnt3 compact3 hfu).2.2.2⟩
  have hIE : ArenaExtends inp.env.names e7.names := by rw [← hNames1, ← hn2, ← hn3]; exact hnm7
  have hkeysI : IndexExtends inp.env.name_keys e7.name_keys := by rw [← hKeys1, ← hkeys2, ← hkeys3]; exact maps3.2
  have hrkI : RowsKept inp.env e7 := by
    intro m d hd
    exact ⟨d, by rw [maps3.1.1]; exact declsKept_of_rows hEL.table hE5.table (fun n d' h => hsub2 n d' (hsub1 n d' h)) m d hd, .refl d⟩
  have hN37 : TermArenasExtend ck3.en.t.scope t7.scope := by rw [hsc7]; exact .refl _
  have from1 : VerdictsFrom ck1.en.s checksIn inp.base_verdicts :=
    (VerdictsFrom.of_eq _ (hnat1.trans store1.1) (hvk1.trans store1.2)).trans (stage_store_from p1.selectStore).2
  have from2 : VerdictsFrom ck3.en.s ck1.en.s inp.base_verdicts := by
    rw [show inp.base_verdicts = tempInp.base_verdicts by rw [hrecordAx]]
    exact (VerdictsFrom.of_eq _ (hnat3.trans store2.1) (hvk3.trans store2.2)).trans (stage_store_from p2.selectStore).2
  obtain ⟨⟨fresh3, _, hchecks3⟩, _⟩ := reset_keeping_verdicts_spec hreset
  have from3 : VerdictsFrom checks3 ck3.en.s inp.base_verdicts :=
    VerdictsFrom.of_eq _ (by rw [hchecks3]) (by rw [hchecks3])
  have from123 := from3.trans (from2.trans from1)
  have holder3 : HolderOK t7 e7 checks3.verdict_known checks3.native := by
    intro ctx3 heads3 m hm
    rcases from123 m hm with ⟨hm0, hk⟩ | ⟨hm0, hk⟩
    · exact holder.grow (hxN13.trans hN37) (hxL13.trans hxL7) hkeysI (.of_extends hIE) hrkI
        ctx3 (hk ▸ heads3) m hm0
    · exact base.grow (hxN13.trans hN37) (hxL13.trans hxL7) hkeysI (.of_extends hIE) hrkI
        ctx3 (hk ▸ heads3) m hm0
  have base3 : HolderOK t7 e7 before3.base_verdicts.1 before3.base_verdicts.2 := by
    rw [hb3base]
    exact base.grow (hxN13.trans hN37) (hxL13.trans hxL7) hkeysI (.of_extends hIE) hrkI
  have envCtx3 := PackageCapture.envCtx p3 tracked3.cached tracked3.total tracked3.route
  have hK3 := p3.knownNew tracked3.cached
  have hKO3 := p3.knownOK tracked3.cached.1
  have hE7 := envCtx3 _ _ hE7Live
  obtain ⟨htc7, hevc7, hctxc7, hknc7, _⟩ := checker_with_safety_fields hws7
  have hScope3 : ScopeHolder scope checks3.verdict_known checks3.native :=
    ScopeHolder.of_provenance hScopeIn hScopeBase from123
  have hknown7 := Result.ok_injective (hknc7.symm.trans hK3)
  have native3 := (p3.checker_native tracked3.cached.1 tracked3.cached.2.1 holder3 base3 hScope3 (by rw [hb3base]; exact hScopeBase) htc7 hevc7 hctxc7 hknown7).2
  have nativeOld3 := p3.nativeOld tracked3.cached.1 tracked3.cached.2.1 holder3 hScope3 htc7 hevc7 hctxc7 hknown7
  have hNat3 : ∀ n, (engineWorld ck7.en).authorized n → NatReservedOK (engineWorld ck7.en) := by
    intro _ _
    exact captured_nat_reserved p3 tracked3 hevc7 hctxc7 (Result.ok_injective (hknc7.symm.trans hK3))
      (by rw [htc7]; exact hE7)
  obtain ⟨G7, Δ7, hinv7, ho7, _, ht7, hev7, hctx7, _, _, hp7, _, _⟩ :=
    generate_phase4 hreset hok7 hlw7 hinst7 hE7 hK3 hKO3 p3.selectStore hws7 native3 nativeOld3 hNat3
  change ck7.en.t = t7 at ht7
  have hN37' : TermArenasExtend ck3.en.t.scope ck7.en.t.scope := by rw [ht7]; exact hN37
  have htys7 : ∀ i ∈ inds.val, i.d.ty.val < termLen ck7.en.t.scope := fun i hi =>
    (htys i hi).trans_le
      (arenaLen_le_of_extends hokI.terms.store.packed ho7.store.terms.store.packed (hxN13.trans hN37').packed)
  have hcls7 : ∀ i ∈ inds.val, RawScoped ck7.en.t.scope i.d.ty (fun _ => False) :=
    fun i hi => RawScoped.of_closed (hfs i hi).1 (hxN13.trans hN37')
  clear * - scope rows ctx inp inds ctors recnames hEI hntI hcfs hrlen hrn hrsv t i0 levels params names
    recps shapes res elim ils recursive decls ck1 ck3 ck7 ck8 tempInp before3 t7 e7 checksIn checks3
    p1 p2 p3 declared checked out rulesChecks checksOut without hws7 hrd hwr hdcl hcr hir holder base hScopeIn hScopeBase
    start entry1 hEL G1 Δ1 ul hinv1 ho1 hX1 hev1 hctx1 hkn1 hpar1 huns1 hpart1 hxN1 hxL1 hrl hlv hlvC
    hall hallC hgI1 pqs hrun hTP hlitP hvfP hplen hrecF hils hgen1 himpZero hunif hProjsOk hKOk hLEOk
    hEtaOk hrecordAx hTempNames hTempMap hTempKeys hTempIntern hsubAx hEAxLive trackedTemp G3 Δ3 hinv3
    ho3 hX13 hev3 hctx3 hk3 hpar3 huns3 hpart3 hxN3 hxL3 hloc3 hcerts hxN13 hxL13 hMap1 hmap2 hres3
    hCtorsFilt ds hds hsub1 hmap3 hsub2 hb3base hlw7 hsc7 hip7 hxL7 hE7Live hnt7 hknE7 hbf hbt hbfe
    hbte tracked3 hIE hkeysI hN37 from123 holder3 base3 hK3 hE7 hknc7 G7 Δ7 hinv7 ho7 ht7 hev7 hctx7
    hp7 hN37' htys7 hcls7 rows3

resume_proof generate_inner_ok_parts := by
  obtain ⟨crs, hcrs, hcrsc⟩ := ctorRaw_of_certs (Q := fun ck => ck.en.env = tempInp.env ∧ ck.en.context = p2.ctx)
    (pqs := pqs) (by rw [vec_deref_val]; exact hrun.1.imp fun _ _ hv => hv.grow hxN3 hloc3) hTP
    (hcerts.imp fun _ _ ⟨ck, he, hc, hcert⟩ => ⟨ck, ⟨he, hc⟩, hcert⟩) (fun c hc => by
      obtain ⟨⟨⟨raw, read, closed⟩, _, _⟩, _⟩ := hcfs c hc
      exact ⟨raw, read.mono hxN13.cells, freeBound_eq_zero_iff.mp closed⟩)
  have hcrs7 : List.Forall₂ (CtorRaw ck7.en.t.scope) (ctors.val.zip shapes.val) crs :=
    hcrs.imp fun _ _ h => h.mono hN37'
  have hlen := hcerts.length_eq
  have hg7 : GadgetsInv ck7.en.t rows3 ck7.gadgets := by rw [with_safety_gadgets hws7]; exact gadgetsInv_none
  obtain ⟨G8, self, _, _, _, _, _, _, _, _, _, _, _, hq8, _, _, hsn, _, _, _, _, _, _, _, _, hcertsM, hIs, _, _, _,
    hMiv, hMivLen, _, _, hcertsMin, hR, _, hdo, hTPR, -⟩ :=
    recursor_declarations_ok hrd hinv7 ho7 htys7 (by simpa only [vec_deref_val] using hcrs7)
      (by simpa only [vec_deref_val] using hlen) hrlen hcls7 hg7
  have hcounts := recursor_declarations_counts hrd hinv7 ho7 htys7 (by simpa only [vec_deref_val] using hcrs7)
      (by simpa only [vec_deref_val] using hlen) hrlen hcls7 hg7
  have hcl := recursor_rows_closed hTPR hcertsM hIs hMiv hcertsMin hR
    (by rw [← hcrs7.length_eq, hMiv.length_eq, hMivLen, List.length_zip, ← hlen, Nat.min_self])
    (by rw [hMiv.length_eq, hMivLen]) hcrsc hdo
  have hxN78 : TermArenasExtend t7.scope ck8.en.t.scope := ht7 ▸ hq8.xN
  have hxL78 : ArenaExtends t7.u.levels ck8.en.t.u.levels := ht7 ▸ hq8.xL
  have hN38 : TermArenasExtend ck3.en.t.scope ck8.en.t.scope := hN37.trans hxN78
  have hL38 := hxL7.trans hxL78
  have hE9Live := hE7Live.grow hxN78 hlw7.mem hq8.outer.levels.mem hxL78
  have hE9 : EnvOK ck8.en.t e7 ctx rows3 := by
    refine { hE9Live with reservedNamed := ?_ }
    intro text n reserved read
    cases hLive : ctx.live
    · rw [resolve_nonlive_env (ev := inp.env) hLive] at read
      exact hIE _ _ (hEI.reservedNamed text n reserved read)
    · apply hE9Live.reservedNamed text n reserved
      rwa [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE]),
        ← resolve_live_get _ _ _ hLive]
  have hrows : ∀ d ∈ (alloc.vec.Vec.deref decls).val, RowOK ck8.en.t e7 d := by
    rw [vec_deref_val]
    refine declOut_rowOK hdo hcl (fun n hn => ?_) (fun i n ind hni hind text hc ht => ?_)
    · rw [hsn] at hn
      exact (hrn n hn).trans_le (arenaLen_le_of_extends hEI.namesWF hE7Live.namesWF hIE)
    · rw [hsn] at hni
      obtain ⟨x, hx⟩ := arenaCell_of_lt hEI.namesWF (hrn n (List.mem_of_getElem? hni))
      obtain rfl := Option.some.inj (hc.symm.trans (hIE _ _ hx))
      exact hrsv i n ind hni hind text hx ht
  clear * - rows ctx inp inds recnames hntI t i0 levels names decls ck1 ck3 ck8 tempInp before3
    e7 checksIn checks3 p1 p2 p3 declared checked out rulesChecks checksOut without hws7 hwr hdcl
    hcr hir scope holder base hScopeIn hScopeBase start entry1 hEL G1 Δ1 ul hinv1 ho1 hX1 hev1 hctx1 hkn1 hpar1 huns1 hpart1
    hxN1 hrl hlv hlvC hall hallC hgI1 pqs hrun hTP hlitP hvfP hplen hrecF hils hgen1 himpZero hunif
    hProjsOk hKOk hLEOk hEtaOk hrecordAx hTempNames hTempMap hTempKeys hTempIntern hsubAx hEAxLive
    trackedTemp G3 Δ3 hinv3 ho3 hX13 hev3 hctx3 hk3 hpar3 huns3 hpart3 hxN3 hxL3 hloc3 hcerts hxN13
    hxL13 hMap1 hmap2 hres3 hCtorsFilt ds hds hsub1 hmap3 hsub2 hb3base hlw7 hsc7 hip7 hxL7 hE7Live
    hnt7 hknE7 hbf hbt hbfe hbte tracked3 hIE hkeysI from123 holder3 base3 hK3 hE7 hknc7 G7 Δ7 hinv7
    ho7 ht7 hev7 hctx7 hp7 htys7 hcls7 crs hcrs7 hlen G8 hq8 hsn hdo hcounts hxN78 hxL78 hN38 hL38
    hE9Live hE9 hrows rows3

resume_proof generate_inner_ok_parts := by
  have trackedD : CacheTracked declared :=
    declare_trackP cacheTracked_trackPred hdcl (tracked3.congr rfl rfl rfl rfl)
  have withoutVal : (alloc.vec.Vec.deref without).val = (alloc.vec.Vec.deref decls).val.map clearRules :=
    (vec_deref_val without).trans (without_rules_val hwr)
  have hrowsW : ∀ d ∈ (alloc.vec.Vec.deref without).val, RowOK ck8.en.t e7 d := by
    intro d hd
    rw [withoutVal] at hd
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd
    exact (hrows d0 hd0).clear_rules
  obtain ⟨hrecordD, progressD, hnD, hmD, hkD, hiD, freshD, hEDLive, hEDctx⟩ :=
    declare_ok hdcl hE9Live hrowsW
  have hDt : declared.t = ck8.en.t := by rw [hrecordD]
  have hDb : declared.base_verdicts = inp.base_verdicts := by rw [hrecordD, hb3base]
  have key8 := (stage_store_from p3.selectStore).1
  have store7 := checker_with_safety_store hws7 (by rw [key8]; exact hK3)
  have from4 : VerdictsFrom ck8.en.s checks3 inp.base_verdicts := by
    rw [← hb3base]
    exact (VerdictsFrom.of_eq _ (hq8.native.trans store7.1) (hq8.verdictKnown.trans store7.2)).trans
      (stage_store_from p3.selectStore).2
  have from8 := from4.trans from123
  let rowsD := ((alloc.vec.Vec.deref without).val.foldl
    (fun (r : U32 → Option env.Decl) d => Function.update r d.name (some d)) rows3)
  have hsubD : ∀ n d, rows3 n = some d → rowsD n = some d := by
    intro n d hd
    exact (foldl_update_eq_of_forall_ne (·.name) id (alloc.vec.Vec.deref without).val rows3 n (by
      intro x hx hxn
      exact freshD n d hd (List.mem_map.mpr ⟨x, hx, hxn⟩))).trans hd
  have hrkD : RowsKept inp.env declared.env :=
    rowsKept_of_rows hEL.table hEDLive.table (fun n d hd => hsubD n d (hsub2 n d (hsub1 n d hd)))
  have hkeysD : IndexExtends inp.env.name_keys declared.env.name_keys := by rw [hkD]; exact hkeysI
  have hnamesD : IndexExtends inp.env.names declared.env.names := by rw [hnD]; exact .of_extends hIE
  have holderD : HolderOK declared.t declared.env ck8.en.s.verdict_known ck8.en.s.native := by
    intro ctxt heads m mem
    rw [hDt] at *
    rcases from8 m mem with ⟨hm, key⟩ | ⟨hm, key⟩
    · exact HolderOK.grow holder (hxN13.trans hN38) (hxL13.trans hL38) hkeysD hnamesD hrkD ctxt (key ▸ heads) m hm
    · exact HolderOK.grow base (hxN13.trans hN38) (hxL13.trans hL38) hkeysD hnamesD hrkD ctxt (key ▸ heads) m hm
  have baseD : HolderOK declared.t declared.env declared.base_verdicts.1 declared.base_verdicts.2 := by
    rw [hDt, hDb]
    exact base.grow (hxN13.trans hN38) (hxL13.trans hL38) hkeysD hnamesD hrkD
  have he8 : ck8.en.env = e7 := hq8.env.trans hev7
  have hc8 : ck8.en.context = p3.ctx := hq8.context.trans hctx7
  have hk8 : ck8.en.known = p3.ctx.known :=
    hq8.known.trans (Result.ok_injective (hknc7.symm.trans hK3))
  have hScope8 : ScopeHolder scope ck8.en.s.verdict_known ck8.en.s.native :=
    ScopeHolder.of_provenance hScopeIn hScopeBase from8
  have hst8 : StoreInv (scope.world (staticWorld ck8.en.t e7 p3.ctx p3.ctx.known)) G8 ck8.en.s e7 := by
    have h := hq8.inv.toStoreInv
    change StoreInv (scope.world (engineWorld ck8.en)) G8 ck8.en.s ck8.en.env at h
    rw [congrArg scope.world (engineWorld_eq_staticWorld rfl he8 hc8 hk8), he8] at h
    exact h
  have hE8c := hE7.grow hxN78 hlw7.mem hq8.outer.levels.mem hxL78
  obtain ⟨_, _, _, _, _, _, _, hED8, _⟩ := declare_ok hdcl hE8c hrowsW
  obtain ⟨_, _, _, _, _, valid3, _⟩ :=
    stage_store_frame (p3.resolutions tracked3.cached.1) holder3 base3 p3.selectStore
  have hv8 : VerdictsOK ck8.en.t e7 p3.ctx ck8.en.s.native := by
    rw [← store7.1, ← hq8.native] at valid3
    exact VerdictsOK.grow valid3 hxN78 hxL78 (.refl _) (.refl _) (fun _ _ _ h => h) (rowsKept_refl _)
  have keepHeads : HeadsKept e7 p3.ctx declared.env p3.ctx :=
    fun text _ _ h => (resolve_nonlive_env (ev := e7) (p3.live tracked3.cached) text).trans h
  have keepNames : IndexExtends e7.names declared.env.names := by rw [hnD]; exact .refl _
  have keepKeys : IndexExtends e7.name_keys declared.env.name_keys := by rw [hkD]; exact .refl _
  have keepRows := rowsKept_of_rows hE8c.table hED8.table hsubD
  have worldGrow : WorldExtends (staticWorld ck8.en.t e7 p3.ctx p3.ctx.known)
      (staticWorld ck8.en.t declared.env p3.ctx p3.ctx.known) := by
    let en0 : nbe.Engine := { ck8.en with env := e7, context := p3.ctx, known := p3.ctx.known }
    let en1 : nbe.Engine := { en0 with env := declared.env }
    rw [← engineWorld_eq_staticWorld (en := en0) rfl rfl rfl rfl,
      ← engineWorld_eq_staticWorld (en := en1) rfl rfl rfl rfl]
    exact engineWorld_extends_rows (.refl _) (.refl _) hE8c.table hED8.table hsubD hnD rfl
      (fun _ hm => hm.grow (.refl _) (.refl _) keepKeys keepNames keepHeads keepRows)
  have hstD : StoreInv (scope.world (staticWorld ck8.en.t declared.env p3.ctx p3.ctx.known)) G8 ck8.en.s declared.env := by
    have valid := VerdictsOK.grow hv8 (.refl _) (.refl _) keepKeys keepNames keepHeads keepRows
    have resD : KnownResolutions declared.env p3.ctx p3.ctx.known := fun i text o ht ho =>
      (resolve_dead e7 declared.env p3.ctx text (p3.live tracked3.cached)).trans (p3.resolutions tracked3.cached.1 i text o ht ho)
    have natD := hScope8.nativeOK_static (reader := declared.env) (hq8.verdictKnown.trans (store7.2.trans key8))
      (p3.live tracked3.cached) resD valid
    exact (StoreInv.env_grow hst8 hE8c hED8 hsubD).mono_world_of_native (scope.mono worldGrow) natD
  have generation8 : ck8.en.s.generation = some p3.ctx.generation :=
    hq8.generation.trans ((checker_with_safety_generation hws7).trans (stage_store_generation p3.selectStore))
  have hEContextD : EnvOK ck8.en.t declared.env declared.context rowsD :=
    hEDctx (p3.ctx_eq ▸ hE8c) hE9Live
  clear * - scope rows ctx inp inds recnames hntI t i0 levels decls ck1 ck3 ck8 tempInp before3
    e7 p1 p2 p3 declared hwr hdcl hcr hir start entry1 hEL G1 Δ1 ul hinv1 ho1 hX1 hev1 hctx1 hkn1
    hpar1 huns1 hpart1 hxN1 hrl hlv hlvC hall hallC hgI1 pqs hrun hTP hlitP hvfP hplen hrecF hils
    hgen1 himpZero hunif hProjsOk hKOk hLEOk hEtaOk hrecordAx hTempNames hTempMap hTempKeys
    hTempIntern hsubAx hEAxLive trackedTemp G3 Δ3 hinv3 ho3 hX13 hev3 hctx3 hk3 hpar3 huns3 hpart3
    hxN3 hxL3 hloc3 hcerts hxN13 hxL13 hMap1 hmap2 hres3 hCtorsFilt ds hds hsub1 hmap3 hsub2 hb3base
    hsc7 hip7 hxL7 hE7Live hnt7 hknE7 hbf hbt hbfe hbte tracked3 G7 Δ7 hinv7 ho7 ht7 hev7 hctx7 hp7
    htys7 hcls7 crs hcrs7 hlen G8 hq8 hsn hdo hcounts hIE hN38 hL38 hE9 hrows trackedD withoutVal
    progressD hEDLive hDt hDb from8 hkeysI holderD baseD hScope8 hScopeBase hstD generation8 hEContextD rows3

resume_proof generate_inner_ok_parts := by
  have hNatD : NatReservedOK (staticWorld declared.t declared.env declared.context declared.context.known) := by
    let en : nbe.Engine :=
      { ck8.en with t := declared.t, env := declared.env, context := declared.context, known := declared.context.known }
    rw [← engineWorld_eq_staticWorld (en := en) rfl rfl rfl rfl]
    refine natReservedOK_engine (en := en) (hDt.symm ▸ hEContextD) trackedD.cached.1.knownOK ?_
    intro text fixed n resolves
    obtain ⟨o, spelled⟩ := spelling_returns hEDLive.table trackedD.total trackedD.route fixed
    have eq := Result.ok_injective ((trackedD.cached.2.2.2 text fixed o spelled).symm.trans resolves)
    exact (spelling_positive hEDLive.table (eq ▸ spelled)).2.1
  have entryD : GenerationCheckInput scope declared ck8.en.s
      (((alloc.vec.Vec.deref decls).val.map clearRules).foldl
        (fun r d => Function.update r d.name (some d)) rows3) := by
    rw [← withoutVal]
    refine ⟨hDt.symm ▸ hq8.outer.store, hDt.symm ▸ hq8.outer.levels, hDt.symm ▸ hq8.outer.inst,
      hDt.symm ▸ hEContextD, hDt.symm ▸ hEDLive, trackedD.cached.2.1, trackedD.cached.2.2.1, trackedD.cached.1,
      fun _ => hNatD, ?_, holderD, baseD, hScope8, hDb.symm ▸ hScopeBase⟩
    intro retained
    have genEq := retained_generation generation8 retained
    have contextEq : declared.context = p3.ctx := by
      rw [p3.ctx_eq] at genEq ⊢
      exact generation_context_eq progressD tracked3.cached.2.2.1 genEq
    exact ⟨G8, ck8.en.s.native, by rw [hDt, contextEq]; exact hstD⟩
  obtain ⟨hokO, hlwO, hinstO, hxNO, hxLO, hnO, hmO, hkO, hiO, hstO, hpresO, hEO, hfromO, hrecO, hprogO, hSafeO⟩ :=
    generate_phase5 hE9 hrows hwr rfl rfl hdcl entryD hcr hir
  have hDeclRec : ∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have hlenD : decls.val.length = inds.val.length := by simpa using hdo.length_eq
    obtain ⟨_, _, _, _, _, _, _, rules, hdk, _⟩ := hdo.get (i := j) hj (by simp; omega)
    exact ⟨_, _, _, _, rules, _, _, hdk⟩
  have hDeclNames : ∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name := by
    intro j hj
    have hlenD : decls.val.length = inds.val.length := by simpa using hdo.length_eq
    obtain ⟨_, _, hnm, _⟩ := hdo.get (i := j) hj (by simp; omega)
    rw [hsn] at hnm
    simpa using hnm
  -- The second stage fills only the empty spelling slots its temporary axiom formers supply.
  have hk1s := p1.spellings entry1 hEL.table
  rw [← hkn1] at hk1s
  have hk3s := p2.spellings trackedTemp hEAxLive.table
  rw [← hk3] at hk3s
  have view3 : tempInp.views = start.views := by rw [hrecordAx]
  have hntAx := hntI.congr hTempNames hTempMap hTempKeys hTempIntern
  have hcls := known_classify (added := inds.val.map (·.d.name)) hEL.table hEAxLive.table view3 hTempMap hntAx
    (fun n h => by
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
      change (List.foldl (fun (r : U32 → Option env.Decl) (i : inductive.Ind) =>
          Function.update r i.d.name (some (axiomRow i))) rows inds.val n).isSome = true
      rw [hsubAx n d hd]; rfl)
    (fun n h => by
      by_cases hn : n ∈ inds.val.map (·.d.name)
      · exact .inr hn
      · have hfold : List.foldl (fun (r : U32 → Option env.Decl) (i : inductive.Ind) =>
            Function.update r i.d.name (some (axiomRow i))) rows inds.val n = rows n :=
          foldl_update_eq_of_forall_ne (·.d.name) axiomRow inds.val rows n (by
            intro x hx hxn
            exact hn (List.mem_map.mpr ⟨x, hx, hxn⟩))
        change (List.foldl (fun (r : U32 → Option env.Decl) (i : inductive.Ind) =>
            Function.update r i.d.name (some (axiomRow i))) rows inds.val n).isSome = true at h
        rw [hfold] at h; exact .inl h)
    hk1s hk3s
  have hX13k : WorldExtends (scopedEngineWorld scope ck1.en) (scopedEngineWorld scope { ck3.en with known := ck1.en.known }) :=
    scope.mono (engineWorld_extends_known (added := inds.val.map (·.d.name)) hxN3 hxL3
      (by rw [hev1]; exact hEL.table) (by rw [hev3]; exact hEAxLive.table)
      hsubAx (by rw [hev3, hTempNames, hev1]) (by rw [hev3, hTempKeys, hev1])
      (by rw [hev1, hctx1, hkn1]; exact p1.resolutions entry1.cached.1)
      (by rw [hev3, hctx3, hk3]; exact p2.resolutions trackedTemp.cached.1)
      hcls (by rw [hev1, hev3]; exact rowsKept_of_rows hEL.table hEAxLive.table hsubAx))
  clear * - scope inp t levels ck8 before3 e7 p1 p2 p3 entry1 hEL G1 Δ1 ul hinv1 ho1 hX1 hev1 hpar1
    huns1 hpart1 hxN1 hrl hlv hlvC hall hallC hgI1 pqs hrun hTP hlitP hvfP hplen hrecF hils hgen1
    himpZero hunif hProjsOk hKOk hLEOk hEtaOk hTempNames hTempMap hsubAx hEAxLive trackedTemp G3 Δ3
    hinv3 ho3 hX13 hev3 hctx3 hk3 hpar3 huns3 hpart3 hxN3 hxL3 hloc3 hcerts hxN13 hxL13 hMap1 hmap2
    hres3 hCtorsFilt ds hds hsub1 hmap3 hsub2 hb3base hsc7 hip7 hxL7 hE7Live hnt7 hknE7 hbf hbt hbfe
    hbte tracked3 G7 Δ7 hinv7 ho7 ht7 hev7 hctx7 hp7 htys7 hcls7 crs hcrs7 hlen hq8 hcounts hIE hN38
    hL38 hrows from8 hkeysI hokO hlwO hinstO hxNO hxLO hnO hmO hkO hiO hstO hpresO hEO hfromO hrecO
    hprogO hSafeO hDeclRec hDeclNames hk1s hk3s hntAx hcls hX13k

finish_proof generate_inner_ok_parts := by
  let depInput : parse.Input := { before3 with t := ck8.en.t, env := e7 }
  have scopes1 := p1.spelling_agrees entry1.cached entry1.total entry1.route hEL.table
  have scopes2 := p2.spelling_agrees trackedTemp.cached trackedTemp.total trackedTemp.route hEAxLive.table
  have scopes3 := p3.spelling_agrees tracked3.cached tracked3.total tracked3.route hE7Live.table
  rw [vec_deref_val] at hEO hpresO hEtaOk
  rw [vec_deref_val ils] at hCtorsFilt hds
  refine ⟨G1, Δ1, ul, pqs, ds, G3, Δ3, G7, Δ7, hinv1,
    by rw [← p1.ctx_eq]; exact hX1, ho1.env, ⟨hev1, by rw [hev3, hTempMap]⟩,
    hpar1, huns1, hpart1, hrl, hlv, hlvC, hall, ?_, hgI1, hrun, hlitP, hTP, hvfP, hplen, hrecF,
    himpZero, hunif, hProjsOk, hKOk, hLEOk, hEtaOk, hCtorsFilt, hds, hils,
    ⟨hinv3, ho3, hctx3, hk3, by rw [hev3, hTempNames, hev1], hloc3⟩,
    ⟨hk1s, by simpa only [hTempNames] using hcls,
      fun i text m ht hi => by rw [hev3]; exact slot_of_spelling hEAxLive.table hk3s i text m ht hi⟩,
    by rw [hev3]; exact hntAx, ho3.levels,
    fun hs => hX13 (.inr (by rw [hgen1, stage_store_generation p1.selectStore, hs])),
    hX13k, hxN1, hxN3, hxL3, hpar3, huns3, hpart3,
    hcerts.imp fun _ _ ⟨ck, he, hc, cert⟩ => ⟨ck, by rw [he, hev3], hc, cert⟩,
    hsc7, hip7, hxL7, hinv7, ho7, ht7, hev7, hctx7, hbfe, hbte,
    hp7, htys7, hcls7, ⟨crs, hcrs7⟩, hlen, hbf, fun h => by rw [ht7]; exact hbt h,
    hokO, hlwO, hinstO,
    (hres3.trans_le (arenaLen_le_of_extends ho3.levels.mem hlwO.mem (hL38.trans hxLO))),
    (hxN13.trans hN38).trans hxNO, (hxL13.trans hL38).trans hxLO, hN38.trans hxNO, hL38.trans hxLO,
    hxNO, hxLO, hq8.xL, by rw [hnO]; exact hIE, hnt7.congr hnO hmO hkO hiO,
    by rw [known_new_name_map hmO, hknE7, known_new_name_map hmap3, known_new_name_map hmap2, known_new_name_map hMap1], hstO,
    fun d hd => (hrows d (by simpa only [vec_deref_val] using hd)).mono hxNO hq8.outer.levels.mem hlwO.mem hxLO hnO,
    fun n d hd => hpresO n d (hsub2 n d (hsub1 n d hd)), hEO, hDeclRec, hDeclNames,
    (by rw [show depInput.base_verdicts = inp.base_verdicts by rw [hb3base]] at hfromO
        exact hfromO.trans from8),
    by rw [hkO]; exact hkeysI, hrecO, hprogO, hcounts, scopes1, scopes2, scopes3,
    by simpa only [vec_deref_val] using hSafeO⟩
  exact hallC

/-- `inductive::generate_inner` on a non-nested block, along the calls of its run (`generate_inner_calls`).
Checks formers (stage 1), validates explicit inductive flags (`init_projs_eta`, `init_k_target`,
`check_large_elim`), checks constructors over temporary axiom formers inside `with_restored_decls`
together with `check_eta_certified_shape` (stage 2), resets the store keeping verdicts, declares
checked inductives and constructors, and builds/checks/installs recursors (stage 3). -/
theorem generate_inner_ok {cfg : limits.Config} {ctx : synthetic.Context}
    {inp : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {G : Ghost}
    (hokI : StoreOK inp.t.u.levels inp.t.scope) (hlwI : LevelArenaWF inp.t.u.levels) (hinstI : InstOK inp.t)
    (hEI : EnvOK inp.t inp.env ctx rows)
    (hntI : NameTablesOK inp.env) (hcI : inp.env.compact_name_intern = none)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < termLen inp.t.scope)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < termLen inp.t.scope)
    (hfs : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d)
    (hcfs : ∀ c ∈ ctors.val, DeclFacts inp.t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32)
    (hflags : ∀ c ∈ ctors.val, ∀ i ∈ inds.val, c.d.unsafe_ = i.d.unsafe_)
    (hrlen : inds.val.length ≤ recnames.val.length) (hrn : ∀ n ∈ recnames.val, n.val < arenaLen inp.env.names)
    (hrsv : ∀ (i : Nat) (n : U32) (ind : inductive.Ind), recnames.val[i]? = some n → inds.val[i]? = some ind →
      ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts → ind.d.unsafe_ = false)
    -- the calls of the run
    {t : term.Terms} {i0 : inductive.Ind} {levels params names recps : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {res elim : U32} {ils : alloc.vec.Vec U32}
    {recursive : Bool} {decls : alloc.vec.Vec env.Decl}
    {ck0 ck1 ck2 ck3 ck7 ck8 : check.Checker}
    {saved : env.SavedDecls} {evSaved restored truncated : env.Environment} {savedWritten : Option Usize}
    {tempInp inp1 before2 before3 : parse.Input} {t7 : term.Terms}
    {e7 : env.Environment} {checksIn checks3 : nbe.Store}
    (p1 : PackageCapture { inp with t } checksIn)
    (p2 : PackageCapture tempInp ck1.en.s)
    (p3 : PackageCapture { before3 with t := t7, env := e7 } checks3)
    {depCtx : synthetic.Context} {declared checked out : parse.Input} {rulesChecks checksOut : nbe.Store}
    {without : alloc.vec.Vec env.Decl}
    (hi0 : inds.val[0]? = some i0)
    (hpl : term.Terms.param_levels inp.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t))
    (hws : check.Checker.with_safety cfg t inp.env p1.ctx p1.selected i0.d.params i0.d.unsafe_ = Result.ok ck0)
    (hfd : inductive.check_formers_and_domains ck0 inds ctors i0.params (alloc.vec.Vec.new U32) =
      Result.ok (.Ok (res, ils), ck1, params))
    (hrec : inductive.has_recursive_ctor ck1.en.t inp.env ctors (alloc.vec.Vec.deref names) = Result.ok recursive)
    (hprojs : inductive.init_projs_eta inds recursive = Result.ok (.Ok ()))
    (hk : inductive.init_k_target ck1.en.t inds ctors res = Result.ok (.Ok ()))
    (hle : inductive.check_large_elim ck1.en.t inds res = Result.ok (.Ok ()))
    (hsave : SaveDeclsStep inp.env saved evSaved)
    (hwritten : env.Environment.written_len evSaved = Result.ok savedWritten)
    (haxioms : inductive.declare_inductive_formers_as_axioms
      { inp with t := ck1.en.t, env := evSaved, transaction_failed := true } inds = Result.ok (.Ok (), tempInp))
    (hc2 : check.Checker.continuing cfg tempInp.t tempInp.env p2.ctx p2.selected i0.d.params i0.d.unsafe_
      ck1.en.locals ck1.en.local_binders = Result.ok ck2)
    (hcc : inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) res
      i0.is_impredicative .Positive = Result.ok (.Ok shapes, ck3))
    (heta : inductive.check_eta_certified_shape inds (alloc.vec.Vec.deref shapes) = Result.ok (.Ok ()))
    (hrestore : env.Environment.restore_decls tempInp.env saved = Result.ok restored)
    (htrunc : env.Environment.truncate_writes restored savedWritten = Result.ok truncated)
    (hrefresh : parse.views.Input.refresh_context
      { tempInp with t := ck3.en.t, transaction_failed := inp.transaction_failed, env := truncated } false =
      Result.ok inp1)
    (hreset : nbe.Store.reset_keeping_verdicts ck3.en.s = Result.ok checks3)
    (hdci : inductive.declare_checked_inductives inp1 inds ctors
      (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = Result.ok (.Ok (), before2))
    (hdc : inductive.declare_constructors before2 ctors i0.params = Result.ok (.Ok (), before3))
    (hbr : (if i0.has_large_elim then do
          let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref i0.d.params)
          let recParams ← alloc.vec.Vec.insert i0.d.params 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level before3.t (.Param freshName)
          Result.ok (nextTerms, nextEnv, recParams, elimLevel)
        else Result.ok (before3.t, before3.env, i0.d.params, 0#u32)) = Result.ok (t7, e7, recps, elim))
    (hws7 : check.Checker.with_safety cfg t7 e7 p3.ctx p3.selected recps i0.d.unsafe_ = Result.ok ck7)
    (hrd : inductive.recursor_declarations ck7 inds ctors (alloc.vec.Vec.deref shapes) recnames
      (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) i0.is_k i0.has_large_elim elim =
      Result.ok (.Ok decls, ck8))
    (hdep : parse.views.Input.context { before3 with t := ck8.en.t, env := e7 } = Result.ok depCtx)
    (hwr : inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without)
    (hdcl : inductive.declare { before3 with t := ck8.en.t, env := e7 } (alloc.vec.Vec.deref without) =
      Result.ok (.Ok (), declared))
    (hcr : inductive.check_computation_rules declared cfg ck8.en.s (alloc.vec.Vec.deref decls) =
      Result.ok (.Ok (), checked, rulesChecks))
    (hir : inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out, checksOut))
    -- the entry: a fresh capture, its verdict holders and its store at the captured context
    (T : CacheTrack inp inp)
    (holder : HolderOK inp.t inp.env checksIn.verdict_known checksIn.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (hScopeIn : ScopeHolder scope checksIn.verdict_known checksIn.native)
    (hScopeBase : ScopeHolder scope inp.base_verdicts.1 inp.base_verdicts.2)
    {W0 : World} (hW0 : WorldExtends W0 (scope.world (staticWorld inp.t inp.env inp.context inp.context.known)))
    (hst : StoreInv W0 G checksIn inp.env) :
    ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (pqs : List (U32 × RawTerm)) (ds : List env.Decl)
      (G3 : Ghost) (Δ3 : Ctx) (G7 : Ghost) (Δ7 : Ctx),
      Inv (scopedEngineWorld scope ck1.en) G1 Δ1 ck1.en ∧ WorldExtends (scope.world (staticWorld inp.t inp.env inp.context inp.context.known)) (scopedEngineWorld scope ck1.en) ∧
      EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
      (ck1.en.env = inp.env ∧ ck3.en.env.name_map = inp.env.name_map) ∧
      Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
      LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
      List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
      List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val i0.d.params.val ∧
      (∀ ind ∈ inds.val, FormerCert (scopedEngineWorld scope ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val
        ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
      (∀ s (hs : s < inds.val.length), ∃ xs, xs.length = i0.params.val + (inds.val[s]'hs).indices.val ∧
          FormerCertClean (scopedEngineWorld scope ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
            (inds.val[s]'hs).d.ty i0.params.val xs ul ∧
          (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
            ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
          ∀ k (hk : k < xs.length), BinderPolarity (scopedEngineWorld scope ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
            (decide (s = 0)) i0.params.val k (xs[k]'hk)) ∧ GadgetsInv ck1.en.t rows ck1.gadgets ∧
      OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs ∧
      (∀ bytes, (∀ ind ∈ inds.val, RawLit bytes inp.t.scope ind.d.ty) →
        (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit bytes inp.t.scope root) →
        ∀ q ∈ pqs, ¬ RawHasLit (strGate bytes) q.2) ∧ TeleScoped (fun _ => False) pqs ∧ ValueFree ck1.en.locals pqs ∧
      params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (termCell ck1.en.t.scope) c.d.ty raw →
        ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true)
          (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true)
          (inductive.literal_has_occ inp.env (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true) a) ∧
      (i0.is_impredicative = true → ul = Lvl.zero) ∧
      (∀ ind ∈ inds.val, ind.is_impredicative = i0.is_impredicative ∧ ind.has_large_elim = i0.has_large_elim) ∧
      (∀ ind ∈ inds.val,
        (ind.has_projections = true →
          ind.ctors.val.length = 1 ∧ ind.indices.val = 0 ∧ ind.is_impredicative = false) ∧
        (ind.has_eta = true → ind.has_projections = true ∧ recursive = false)) ∧
      ((i0.is_k = true →
          inds.val.length = 1 ∧ universe.Terms.level_eq ck1.en.t res 0#u32 = Result.ok true ∧
          i0.ctors.val.length = 1 ∧ ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
        (∀ ind ∈ inds.val, ind.is_k = i0.is_k)) ∧
      (i0.has_large_elim = true →
        i0.is_impredicative = false ∧
        (term.Terms.positive ck1.en.t res = Result.ok true ∨
          (inds.val.length = 1 ∧
            (i0.ctors.val.length = 0 ∨
              (i0.ctors.val.length = 1 ∧ (i0.has_eta = true ∨ i0.is_k = true)))))) ∧
      ((∃ ind ∈ inds.val, ind.has_eta = true) →
        (∀ ind ∈ inds.val, ind.nested.val = 0) ∧
        (∀ sh ∈ shapes.val, ∀ o ∈ sh.val, o = none)) ∧
      (∀ i ∈ inds.val.take ils.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
      ils.val.length = inds.val.length ∧
      (Inv (scopedEngineWorld scope ck3.en) G3 Δ3 ck3.en ∧
        OuterOK (inds.val.foldl (fun (r : U32 → Option env.Decl) (i : inductive.Ind) =>
          Function.update r i.d.name (some (axiomRow i))) rows) ck3.en ∧
        ck3.en.context = p2.ctx ∧ ck3.en.known = p2.ctx.known ∧ ck3.en.env.names = ck1.en.env.names ∧
        (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧
      ((∀ (i : Nat) (text : Str) (o : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o → parse.views.Input.spelling inp text = Result.ok o) ∧
        (∀ (i : Nat) (text : Str) (o1 o3 : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o1 → (knownOptions ck3.en.known)[i]? = some o3 →
          o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ inds.val.map (·.d.name), o3 = some n ∧ arenaCell inp.env.names n.val = some text)) ∧
        ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck3.en.known)[i]? = some (some m) →
          nameGet ck3.en.env text = Result.ok (some m) ∧
            ((inds.val.foldl (fun (r : U32 → Option env.Decl) (i : inductive.Ind) =>
              Function.update r i.d.name (some (axiomRow i))) rows) m).isSome) ∧
      NameTablesOK ck3.en.env ∧
      LevelArenaWF ck3.en.t.u.levels ∧
      (p2.ctx = p1.ctx → WorldExtends (scopedEngineWorld scope ck1.en) (scopedEngineWorld scope ck3.en)) ∧
      WorldExtends (scopedEngineWorld scope ck1.en) (scopedEngineWorld scope { ck3.en with known := ck1.en.known }) ∧
      TermArenasExtend inp.t.scope ck1.en.t.scope ∧
      TermArenasExtend ck1.en.t.scope ck3.en.t.scope ∧
      ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
        ck0.en.context = p2.ctx ∧
        CtorCert (inds.val.foldl (fun (r : U32 → Option env.Decl) (i : inductive.Ind) =>
            Function.update r i.d.name (some (axiomRow i))) rows)
          (scopedEngineWorld scope ck3.en) G3.locals Δ3 ck0 ck3 x inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
          ul .Positive sh) ctors.val shapes.val ∧
      t7.scope = ck3.en.t.scope ∧ t7.instance_params = ck3.en.t.instance_params ∧
      ArenaExtends ck3.en.t.u.levels t7.u.levels ∧
      Inv (scopedEngineWorld scope ck7.en) G7 Δ7 ck7.en ∧
      OuterOK (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
        ck7.en ∧
      ck7.en.t = t7 ∧
      ck7.en.env = e7 ∧ ck7.en.context = p3.ctx ∧
      (i0.has_large_elim = false → e7 = before3.env ∧ t7 = ck3.en.t) ∧
      (i0.has_large_elim = true → ∃ n, inductive.fresh_universe before3.env (alloc.vec.Vec.deref i0.d.params) = Result.ok (n, e7) ∧
        term.Terms.level ck3.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7)) ∧
      Δ7.params = recps.val ∧ (∀ i ∈ inds.val, i.d.ty.val < termLen ck7.en.t.scope) ∧
      (∀ i ∈ inds.val, RawScoped ck7.en.t.scope i.d.ty (fun _ => False)) ∧
      (∃ crs, List.Forall₂ (CtorRaw ck7.en.t.scope) (ctors.val.zip shapes.val) crs) ∧
      ctors.val.length = shapes.val.length ∧
      (i0.has_large_elim = false → elim = 0#u32 ∧ recps = i0.d.params) ∧
      (i0.has_large_elim = true → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
        recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
      res.val < arenaLen out.t.u.levels ∧
      TermArenasExtend inp.t.scope out.t.scope ∧ ArenaExtends inp.t.u.levels out.t.u.levels ∧
      TermArenasExtend ck3.en.t.scope out.t.scope ∧ ArenaExtends ck3.en.t.u.levels out.t.u.levels ∧
      TermArenasExtend ck8.en.t.scope out.t.scope ∧ ArenaExtends ck8.en.t.u.levels out.t.u.levels ∧
      ArenaExtends ck7.en.t.u.levels ck8.en.t.u.levels ∧
      ArenaExtends inp.env.names out.env.names ∧ NameTablesOK out.env ∧
      nbe.Known.new out.env ctx = nbe.Known.new inp.env ctx ∧
      (∀ W', NativeOK W' ⟨checksOut, out.env⟩ → StoreInv W' Ghost.init checksOut out.env) ∧
      (∀ d ∈ decls.val, RowOK out.t out.env d) ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) n = some d0) ∧
      EnvOK out.t out.env ctx (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) ∧
      (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) ∧
      (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) ∧
      VerdictsFrom checksOut checksIn inp.base_verdicts ∧
      IndexExtends inp.env.name_keys out.env.name_keys ∧
      out = { before3 with t := out.t, env := out.env, context := out.context, generations := out.generations } ∧
      ContextProgress out before3 ∧
      (∀ d ∈ decls.val, CountsBelow d) ∧
      SpellingAgrees { inp with t } p1.ctx ∧ SpellingAgrees tempInp p2.ctx ∧
      SpellingAgrees { before3 with t := t7, env := e7 } p3.ctx ∧
      (∀ d ∈ decls.val, d.unsafe_ = false →
        SafeHeads (termCell ck8.en.t.scope)
          ((decls.val.map clearRules).foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
              (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) d.ty ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, SafeHeads (termCell ck8.en.t.scope)
            ((decls.val.map clearRules).foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
                (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) rule.rhs) :=
  @generate_inner_ok_parts scope cfg rows
    ctx inp inds ctors recnames G hokI hlwI hinstI hEI hntI hcI htys hctys
    hfs hcfs hflags hrlen hrn hrsv t i0 levels params names recps shapes res
    elim ils recursive decls ck0 ck1 ck2 ck3 ck7 ck8 saved evSaved restored
    truncated savedWritten tempInp inp1 before2 before3 t7 e7 checksIn checks3
    p1 p2 p3 depCtx declared checked out rulesChecks checksOut without hi0 hpl
    hws hfd hrec hprojs hk hle hsave hwritten haxioms hc2 hcc heta hrestore
    htrunc hrefresh hreset hdci hdc hbr hws7 hrd hdep hwr hdcl hcr hir T holder
    base hScopeIn hScopeBase W0 hW0 hst


end Layered.Check
