import Layered.Check.GenerateInner
import Layered.Check.FreshEngine
import Layered.Check.InternName
import Layered.Check.RecursorClosed
import Layered.Check.FreshUniverse

/-!
# `generate_inner` End to End

`inductive.rs:generate_inner` on a block without nested occurrences, from the input's invariants.
The phases run on checkers built over the input; between phases the checker is taken apart, the
input's environment gains the block's rows, and the next checker continues from the earlier one's
store.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

/-- A row of a `foldl` of updates is a row of the start or the update of one of the list's members. -/
theorem foldl_update_some {α : Type} (g : α → U32) (f : α → env.Decl) {n : U32} {d : env.Decl} :
    ∀ (l : List α) (r : U32 → Option env.Decl),
      l.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (g x) (some (f x))) r n = some d →
      r n = some d ∨ ∃ x ∈ l, g x = n ∧ d = f x
  | [], _, h => .inl h
  | x :: l, r, h => by
    rw [List.foldl_cons] at h
    rcases foldl_update_some g f l _ h with h1 | ⟨y, hy, hgy, rfl⟩
    · by_cases hn : n = g x
      · subst hn
        simp only [Function.update_self, Option.some.injEq] at h1
        exact .inr ⟨x, List.mem_cons_self, rfl, h1.symm⟩
      · rw [Function.update_of_ne hn] at h1
        exact .inl h1
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, hgy, rfl⟩

theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ b ∈ l2, ∃ a ∈ l1, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hr t, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hab⟩ := forall₂_exists_left t b h
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem vec_insert_zero {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.insert v 0#usize x = ok v') : v'.val = x :: v.val := by
  unfold alloc.vec.Vec.insert at h
  split at h
  · split at h
    · cases Result.ok_injective h
      simp [alloc.vec.Vec.from, alloc.vec.Vec.val]
    · simp at h
  · simp at h

include hF in
/-- The first phase of `generate_inner` (`inductive.rs:997-1020`): over the input with its universe
parameters interned, the type formers and the constructors' parameter domains are checked, and the
formers are declared. -/
theorem generate_phase1 {inp : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {kn : nbe.Known} {W : World} {G : Ghost}
    (hokI : StoreOK inp.t.u.levels inp.t.scope) (hlwI : LevelArenaWF inp.t.u.levels) (hinstI : InstOK inp.t)
    (hEI : EnvOK inp.t inp.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new inp.env synthetic.Context.LIVE = ok kn) (hWI : WorldOf inp.t inp.env kn W)
    (hstI : StoreInv W G inp.checks inp.env) (hNR : AuthorizedNatReserved)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < arenaLen inp.t.scope.nodes)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen inp.t.scope.nodes)
    (hfs : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d)
    {i0 : inductive.Ind} (hi0 : inds.val[0]? = some i0)
    {levels : alloc.vec.Vec U32} {t : term.Terms}
    (hpl : term.Terms.param_levels inp.t (alloc.vec.Vec.deref i0.d.params) = ok (levels, t))
    {ck : check.Checker}
    (hws : check.Checker.with_safety t inp.env synthetic.Context.LIVE inp.checks i0.d.params i0.d.unsafe_ = ok ck)
    {res : U32} {ils : alloc.vec.Vec U32} {ck1 : check.Checker} {params : alloc.vec.Vec U32}
    (hfd : inductive.check_formers_and_domains ck inds ctors i0.params (alloc.vec.Vec.new U32) =
      ok (.Ok (res, ils), ck1, params))
    {names : alloc.vec.Vec U32}
    {recursive : Bool}
    (hrec : inductive.has_recursive_ctor ck1.en.t inp.env synthetic.Context.LIVE ctors
      (alloc.vec.Vec.deref names) = ok recursive)
    {inp1 : parse.Input}
    (hdci : inductive.declare_checked_inductives { inp with t := ck1.en.t, checks := ck1.en.s } inds ctors
      (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = ok (.Ok (), inp1)) :
    ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (ds : List env.Decl),
      Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧ OuterOK rows ck1.en ∧ WorldExtends W (engineWorld ck1.en) ∧
      ck1.en.env = inp.env ∧ ck1.en.context = synthetic.Context.LIVE ∧ ck1.en.known = kn ∧
      ck1.en.«meta».val = [] ∧ Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
      ArenaExtends inp.t.scope.nodes ck1.en.t.scope.nodes ∧
      ArenaExtends inp.t.u.levels ck1.en.t.u.levels ∧
      LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
      List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
      List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val i0.d.params.val ∧
      (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val
        ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
      (∀ S, NamesFresh W S → (∀ ind ∈ inds.val, RawNamed inp.t.scope.nodes ind.d.ty S) →
        ∀ s (hs : s < inds.val.length), ∃ xs, xs.length = i0.params.val + (inds.val[s]'hs).indices.val ∧
          FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
            (inds.val[s]'hs).d.ty i0.params.val xs ul ∧
          (∀ k (hk : k < xs.length) xi, arenaCell ck1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
            ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
          ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
            (decide (s = 0)) i0.params.val k (xs[k]'hk)) ∧ GadgetsInv ck1.en.t rows ck1.gadgets ∧
      (∃ pqs, OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs ∧ TeleScoped (fun _ => False) pqs) ∧
      params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (arenaCell ck1.en.t.scope.nodes) c.d.ty raw →
        ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = ok true)
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = ok true) a) ∧
      inp1 = { inp with t := ck1.en.t, checks := ck1.en.s, env := inp1.env } ∧ inp1.env.names = inp.env.names ∧
      inp1.env.name_map = inp.env.name_map ∧ inp1.env.name_keys = inp.env.name_keys ∧
      inp1.env.name_intern = inp.env.name_intern ∧
      res.val < arenaLen ck1.en.t.u.levels ∧ ils.val.length = inds.val.length ∧
      (∀ i ∈ inds.val.take ils.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 →
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) n = some d0) ∧
      EnvOK ck1.en.t inp1.env synthetic.Context.LIVE (ds.foldl (fun r d => Function.update r d.name (some d)) rows) := by
  -- the universe parameters
  obtain ⟨hsc, hokT, hlwT, hinstT, hxLT⟩ := (terms_param_levels_steps hpl).ok hokI hlwI hinstI
  have hxNT : ArenaExtends inp.t.scope.nodes t.scope.nodes := by rw [hsc]; exact ArenaExtends.refl _
  have hET : EnvOK t inp.env synthetic.Context.LIVE rows :=
    hEI.grow hxNT hlwI.mem hlwT.mem hxLT
  -- the input's world as an engine
  obtain ⟨htc, hevc, hctxc, hknc, hnc, hmc, hlc, hgn⟩ := checker_with_safety_fields hws
  have hknc' : ck.en.known = kn := Result.ok_injective (hknc.symm.trans hKI)
  have hWM : engineWorld { ck.en with t := inp.t } = W := hWI _ rfl hevc hctxc hknc'
  obtain ⟨hoM, -⟩ := fresh_engine_outer (rows := rows) (en := { ck.en with t := inp.t }) rfl hevc hctxc hknc'
    hnc hmc hokI hlwI hinstI hEI hKI hWI
    (hNR.world hEI hKI hWI (en := { ck.en with t := inp.t }) rfl hevc hctxc hknc')
  obtain ⟨G0, Δ0, hinv0, ho0, hX0, -, -, hev0, hctx0, hkn0, -, hm0, hpar0, huns0, hpart0, -⟩ :=
    checker_with_safety_extends (rows := rows) (rows' := rows) (M := { ck.en with t := inp.t })
      (by rw [hWM]; change StoreInv W G inp.checks ck.en.env; rw [hevc]; exact hstI) hoM hws hokT hlwT hinstT hET (fun _ _ h => h)
      hxNT hxLT (by change ArenaExtends ck.en.env.names inp.env.names; rw [hevc]; exact ArenaExtends.refl _)
      (by rw [hknc']; exact hKI)
      (fun n ha => by
        rw [hF inp.t t inp.env synthetic.Context.LIVE rows n hokI hlwI hEI hxNT hxLT]
        simpa [hctxc, hevc] using ha)
      hNR
  rw [hWM] at hX0
  -- the type formers and the parameter domains
  obtain ⟨G1, ul, hq1, hres, hall, ⟨pqs, hrun, hTP⟩, hgI1, -, hlen, hils, hallC⟩ :=
    check_formers_and_domains_ok hF hinv0 ho0 hm0
      (fun i hi => lt_of_lt_of_le (htys i hi) (by rw [htc, hsc]))
      (fun c hc => lt_of_lt_of_le (hctys c hc) (by rw [htc, hsc]))
      (fun i hi => RawScoped.of_closed (hfs i hi).1 (by rw [htc, hsc]; exact ArenaExtends.refl _))
      (by simp [alloc.vec.Vec.new]) (fun g hg => by rw [hgn] at hg; cases hg) hfd res ils rfl
  simp only at hq1 hres hall hrun hlen hils hgI1 hallC
  have hX1 := hX0.trans hq1.wx
  have hev1 : ck1.en.env = inp.env := by rw [hq1.env, hev0]
  have hctx1 : ck1.en.context = synthetic.Context.LIVE := by rw [hq1.context, hctx0]
  have hkn1 : ck1.en.known = kn := by rw [hq1.known, hkn0, hknc']
  have hxN1 : ArenaExtends inp.t.scope.nodes ck1.en.t.scope.nodes := by
    have := hq1.xN; rw [htc] at this; exact hxNT.trans this
  have hxL1 : ArenaExtends inp.t.u.levels ck1.en.t.u.levels := by
    have := hq1.xL; rw [htc] at this; exact hxLT.trans this
  have hE1 : EnvOK ck1.en.t inp.env synthetic.Context.LIVE rows := by
    have := hq1.outer.env; rw [hev1, hctx1] at this; exact this
  have hlv : List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) := by
    have hx : ArenaExtends t.u.levels ck1.en.t.u.levels := by have := hq1.xL; rw [htc] at this; exact this
    have := terms_param_levels_lvl hpl hlwI
    rw [vec_deref_val] at this
    exact this.imp fun _ _ h => LvlEval.mono hx h
  have hlvC : List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val
      i0.d.params.val := by
    have hx : ArenaExtends t.u.levels ck1.en.t.u.levels := by have := hq1.xL; rw [htc] at this; exact this
    have := terms_param_levels_cells hpl hlwI
    rw [vec_deref_val] at this
    exact this.imp fun _ _ h => hx _ _ h
  -- the recursive constructors and the formers' rows
  have hnil : inds.val ≠ [] := by intro h; rw [h] at hi0; simp at hi0
  obtain ⟨hinp1, hn1, hm1, hk1, hi1, hres1, hcs, ds, hds, hsub, hE2⟩ := declare_checked_inductives_ok hdci hE1 hq1.outer.levels.mem hi0
    (fun i hi => by
      obtain ⟨⟨raw, hr, h0⟩, h2, h3⟩ := hfs i hi
      exact ⟨⟨raw, hr.mono hxN1, h0⟩, h2, h3⟩)
  refine ⟨G1, _, ul, ds, hq1.inv, hq1.outer, hX1, hev1, hctx1, hkn1, by rw [hq1.meta]; exact hm0, hpar0, huns0,
    hpart0, hxN1, hxL1, hres, hlv, hlvC, hall, fun S hfr hN => ?_, hgI1, ⟨pqs, hrun, hTP⟩, hlen hnil, fun hrf => ?_, by rw [hinp1], hn1, hm1, hk1, hi1, hres1, hils,
    by simpa [alloc.vec.Vec.deref] using hcs, by simpa [alloc.vec.Vec.deref] using hds, hsub, hE2⟩
  · -- the input's world, read at the checker over the instantiated universe parameters
    have hEM : EnvOK ({ ck.en with t := inp.t } : nbe.Engine).t ({ ck.en with t := inp.t } : nbe.Engine).env
        synthetic.Context.LIVE rows := by
      change EnvOK inp.t ck.en.env _ rows
      rw [hevc]; exact hEI
    have hfr0 : NamesFresh (engineWorld ck.en) S :=
      (show NamesFresh (engineWorld { ck.en with t := inp.t }) S by rw [hWM]; exact hfr).engine hEM rfl rfl
        (by rw [htc]; exact hxNT)
    intro s hs
    obtain ⟨xs, hl, hc, hvf, hpol⟩ :=
      hallC S hfr0 (fun i hi => (hN i hi).mono (by rw [htc, hsc]; exact ArenaExtends.refl _)) s hs
    exact ⟨xs, hl, hc, fun k hk xi hcx lid l hgl hidx => hq1.inv.ghost_local hgl fun ty val h =>
      hvf k hk xi hcx ty val (by rw [hidx] at h; exact h), hpol⟩
  · rw [hrf] at hrec
    exact has_recursive_ctor_false hq1.outer.store.terms.nodesWF hrec

#print axioms generate_phase1

/-- A continuing checker caches no gadgets. -/
theorem checker_continuing_gadgets {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {locals : alloc.vec.Vec (U32 × Option U32)}
    {lb : alloc.vec.Vec (U32 × U32)} {ck : check.Checker}
    (h : check.Checker.continuing t ev ctx s params unsafe_ locals lb = ok ck) : ck.gadgets = none := by
  unfold check.Checker.continuing at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

include hF in
/-- The second phase of `generate_inner` (`inductive.rs:1020-1035`): a checker continuing from the first
phase's locals over the environment with the formers checks the constructors, which are declared. -/
theorem generate_phase2 {rows1 : U32 → Option env.Decl}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {inp1 : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {params levels names : Slice U32} {np : Usize} {v : alloc.vec.Vec U32}
    {unsafe_ : Bool}
    (hinv1 : Inv (engineWorld ck1.en) G1 Δ1 ck1.en) (ho1 : OuterOK rows ck1.en)
    (hE1 : EnvOK ck1.en.t inp1.env synthetic.Context.LIVE rows1) (hsub1 : ∀ n d, rows n = some d → rows1 n = some d)
    (hn1 : inp1.env.names = ck1.en.env.names) (hmp1 : inp1.env.name_map = ck1.en.env.name_map)
    (hnk1 : inp1.env.name_keys = ck1.en.env.name_keys)
    (hkn1 : nbe.Known.new inp1.env synthetic.Context.LIVE = ok ck1.en.known)
    (hauth : AuthorizedMono) (hctx1 : ck1.en.context = synthetic.Context.LIVE) (hNR : AuthorizedNatReserved)
    {ck2 : check.Checker}
    (hc2 : check.Checker.continuing ck1.en.t inp1.env synthetic.Context.LIVE ck1.en.s v unsafe_ ck1.en.locals
      ck1.en.local_binders = ok ck2)
    (hsafe : ∀ c ∈ ctors.val, c.d.unsafe_ = false)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen ck1.en.t.scope.nodes)
    {res : U32} {ul : Lvl} (hrl : LvlEval (arenaCell ck1.en.t.u.levels) res ul)
    {pqs : List (U32 × RawTerm)} (hps : OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs)
    {refl : Bool} {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {ck3 : check.Checker}
    (hcc : inductive.check_ctors ck2 ctors inds params levels res names .Positive = ok (.Ok (refl, shapes), ck3))
    {inp2 : parse.Input}
    (hdc : inductive.declare_constructors { inp1 with t := ck3.en.t, checks := ck3.en.s } ctors np = ok (.Ok (), inp2))
    (hfs : ∀ c ∈ ctors.val, DeclFacts ck1.en.t inp1.env c.d ∧ c.fields.val ≤ 2 ^ 32) :
    ∃ (G3 : Ghost) (Δ2 : Ctx), Inv (engineWorld ck3.en) G3 Δ2 ck3.en ∧ OuterOK rows1 ck3.en ∧
      WorldExtends (engineWorld ck1.en) (engineWorld ck3.en) ∧ ck3.en.env = inp1.env ∧
      ck3.en.context = synthetic.Context.LIVE ∧ ck3.en.known = ck1.en.known ∧ ck3.en.«meta».val = [] ∧
      Δ2.params = v.val ∧ Δ2.unsafe_ = unsafe_ ∧ Δ2.partial_ = false ∧
      ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes ∧ ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added) ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = inp1.env ∧
        ck0.en.context = synthetic.Context.LIVE ∧
        CtorCert rows1 (engineWorld ck3.en) G3.locals Δ2 ck0 ck3 x inds params levels ul .Positive sh)
        ctors.val shapes.val ∧
      inp2 = { inp1 with t := ck3.en.t, checks := ck3.en.s, env := inp2.env } ∧ inp2.env.names = inp1.env.names ∧
      inp2.env.name_map = inp1.env.name_map ∧ inp2.env.name_keys = inp1.env.name_keys ∧
      inp2.env.name_intern = inp1.env.name_intern ∧
      (∀ (n : U32) (d : env.Decl), rows1 n = some d → (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
          rows1) n = some d) ∧
      EnvOK ck3.en.t inp2.env synthetic.Context.LIVE (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
          rows1) := by
  obtain ⟨G2, Δ2', hinv2, ho2, hX2, -, hloc2, -, ht2, hev2, hctx2, hm2, -, hpar2, huns2, hpart2⟩ :=
    phase_continuing (rows := rows) (rows' := rows1) hinv1 ho1 hE1 hsub1 (by rw [hn1]; exact ArenaExtends.refl _)
      hkn1 (fun n ha => hauth _ _ _ _ rows rows1 n ho1.store ho1.levels (by rw [← hctx1]; exact ho1.env) hE1
        (ArenaExtends.refl _) (ArenaExtends.refl _) hsub1 (names_eq_steps hn1 hmp1 hnk1).1
        (names_eq_steps hn1 hmp1 hnk1).2.1 (names_eq_steps hn1 hmp1 hnk1).2.2.1 (names_eq_steps hn1 hmp1 hnk1).2.2.2.1
        (names_eq_steps hn1 hmp1 hnk1).2.2.2.2
        (by rw [← hctx1]; exact ha))
      hNR hc2
  obtain ⟨G3, hq3, -, hm3, hcerts⟩ := check_ctors_ok hF hcc
    (fun x hx => ⟨hsafe x hx, ho2.decodes (by rw [ht2]; exact hctys x hx)⟩) hinv2 ho2 hm2
    (by rw [ht2]; exact hrl) (by rw [ht2, hloc2]; exact hps)
    (fun g hg => by rw [checker_continuing_gadgets hc2] at hg; cases hg)
  have hev3 : ck3.en.env = inp1.env := by rw [hq3.env, hev2]
  have hctx3 : ck3.en.context = synthetic.Context.LIVE := by rw [hq3.context, hctx2]
  have hE3 : EnvOK ck3.en.t inp1.env synthetic.Context.LIVE rows1 := by
    have := hq3.outer.env; rw [hev3, hctx3] at this; exact this
  have hxN3 : ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes := by
    have := hq3.xN; rw [ht2] at this; exact this
  have hxL3 : ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels := by
    have := hq3.xL; rw [ht2] at this; exact this
  obtain ⟨hinp2, hn2, hm2', hk2', hi2', hsub2, hE2⟩ := declare_constructors_ok hdc hE3 (fun c hc => by
    obtain ⟨⟨⟨raw, hr, h0⟩, h2, h3⟩, h4⟩ := hfs c hc
    exact ⟨⟨⟨raw, hr.mono hxN3, h0⟩, h2, h3⟩, h4⟩)
  obtain ⟨added, hadd⟩ := hq3.locals
  refine ⟨G3, Δ2', hq3.inv, hq3.outer, hX2.trans hq3.wx, hev3, hctx3, by rw [hq3.known]; exact hX2.known, hm3,
    hpar2, huns2, hpart2, hxN3, hxL3, ⟨added, by rw [hadd, hloc2]⟩,
    hcerts.imp fun _ _ ⟨ck0, he, hc, hcert⟩ => ⟨ck0, by rw [he, hev2], by rw [hc, hctx2], hcert⟩,
    by rw [hinp2], hn2, hm2', hk2', hi2', hsub2, hE2⟩

#print axioms generate_phase2

include hF in
/-- The third phase of `generate_inner` (`inductive.rs:1036-1048`): a checker continuing from the second
phase's locals over the environment with the constructors decides whether the family eliminates only
into `Prop`. -/
theorem generate_phase3 {rows1 rows2 : U32 → Option env.Decl} {ck3 : check.Checker} {G3 : Ghost} {Δ3 : Ctx}
    {ev2 : env.Environment} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {params : Slice U32}
    {v : alloc.vec.Vec U32} {unsafe_ : Bool}
    (hinv3 : Inv (engineWorld ck3.en) G3 Δ3 ck3.en) (ho3 : OuterOK rows1 ck3.en)
    (hE2 : EnvOK ck3.en.t ev2 synthetic.Context.LIVE rows2) (hsub2 : ∀ n d, rows1 n = some d → rows2 n = some d)
    (hn2 : ev2.names = ck3.en.env.names) (hmp2 : ev2.name_map = ck3.en.env.name_map)
    (hnk2 : ev2.name_keys = ck3.en.env.name_keys) (hkn2 : nbe.Known.new ev2 synthetic.Context.LIVE = ok ck3.en.known)
    (hauth : AuthorizedMono) (hctx3 : ck3.en.context = synthetic.Context.LIVE) (hNR : AuthorizedNatReserved)
    {ck4 : check.Checker}
    (hc4 : check.Checker.continuing ck3.en.t ev2 synthetic.Context.LIVE ck3.en.s v unsafe_ ck3.en.locals
      ck3.en.local_binders = ok ck4)
    {res : U32} {b : Bool} {ck5 : check.Checker}
    (heo : inductive.eliminates_only_into_prop ck4 inds ctors params res = ok (.Ok b, ck5))
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen ck3.en.t.scope.nodes)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck3.en.t.scope.nodes ck3.en.locals) params.val pqs) :
    ∃ (G5 : Ghost) (Δ4 : Ctx), Inv (engineWorld ck5.en) G5 Δ4 ck5.en ∧ OuterOK rows2 ck5.en ∧
      WorldExtends (engineWorld ck3.en) (engineWorld ck5.en) ∧ ck5.en.env = ev2 ∧
      ck5.en.context = synthetic.Context.LIVE ∧ ck5.en.known = ck3.en.known ∧ ck5.en.«meta».val = [] ∧
      Δ4.params = v.val ∧ Δ4.unsafe_ = unsafe_ ∧ Δ4.partial_ = false ∧
      ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes ∧ ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
      (b = false → term.Terms.positive ck3.en.t res = ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
        (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
          RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
          FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ4 ck5.en rc params.val.length pqs)) := by
  obtain ⟨G4, Δ4, hinv4, ho4, hX4, -, hloc4, -, ht4, hev4, hctx4, hm4, -, hpar4, huns4, hpart4⟩ :=
    phase_continuing (rows := rows1) (rows' := rows2) hinv3 ho3 hE2 hsub2
      (by rw [hn2]; exact ArenaExtends.refl _) hkn2
      (fun n ha => hauth _ _ _ _ rows1 rows2 n ho3.store ho3.levels (by rw [← hctx3]; exact ho3.env) hE2
        (ArenaExtends.refl _) (ArenaExtends.refl _) hsub2 (names_eq_steps hn2 hmp2 hnk2).1
        (names_eq_steps hn2 hmp2 hnk2).2.1 (names_eq_steps hn2 hmp2 hnk2).2.2.1 (names_eq_steps hn2 hmp2 hnk2).2.2.2.1
        (names_eq_steps hn2 hmp2 hnk2).2.2.2.2
        (by rw [← hctx3]; exact ha))
      hNR hc4
  obtain ⟨G5, hq5, hb⟩ := eliminates_only_into_prop_ok hF heo hinv4 ho4 hm4
    (fun c hc => by rw [ht4]; exact hctys c hc) (by rw [ht4, hloc4]; exact hps)
  have hxN : ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes := by
    have := hq5.xN; rw [ht4] at this; exact this
  have hxL : ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels := by
    have := hq5.xL; rw [ht4] at this; exact this
  refine ⟨G5, Δ4, hq5.inv, hq5.outer, hX4.trans hq5.wx, by rw [hq5.env, hev4], by rw [hq5.context, hctx4],
    by rw [hq5.known]; exact hX4.known, by rw [hq5.«meta»]; exact hm4, hpar4, huns4, hpart4, hxN, hxL,
    fun hb0 => ?_⟩
  rcases hb hb0 with h | h | ⟨h1, c0, rc, hc0, hr, hf⟩
  · left; rw [ht4] at h; exact h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h1, c0, rc, hc0, by rw [ht4] at hr; exact hr, hf⟩)

#print axioms generate_phase3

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
    (hps : List.Forall₂ (VarOK ckF.en.t.scope.nodes ckF.en.locals) ps.val pqs)
    (hTP : TeleScoped (fun _ => False) pqs)
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32}
    (h : CtorTele (arenaCell ckF.en.t.scope.nodes) (CtorStep rows W T Δ ckF np ps ul .Positive inds lvls)
      s e xs s'' ef) :
    ∀ re, RawTermDenotes (arenaCell ckF.en.t.scope.nodes) e re → (∀ i, ¬ FreeIn i re) →
      TeleScoped (fun _ => False) s.1 → (s.1.length ≤ np.val → s.1 = pqs.take s.1.length) →
      (∀ rest, s''.1 = s.1 ++ rest → List.Forall₂ (VarOK ckF.en.t.scope.nodes ckF.en.locals) xs rest) →
      ∀ rs, List.Forall₂ (ShapeDen ckF.en.t.scope.nodes) s.2.2.val rs →
        (∀ rsh n, some (rsh, n) ∈ rs → ∀ i, ¬ FreeIn i rsh) →
        ∃ rs', List.Forall₂ (ShapeDen ckF.en.t.scope.nodes) s''.2.2.val rs' ∧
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
    have hvq : VarOK ckF.en.t.scope.nodes ckF.en.locals x q ∧
        ∀ rest, s''.1 = s'.1 ++ rest → List.Forall₂ (VarOK ckF.en.t.scope.nodes ckF.en.locals) xs rest := by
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
      obtain ⟨qp, hqp, hvp⟩ := forall₂_getElem?_some hps hpx
      obtain rfl := VarOK.functional hvq.1 hvp
      have hs1 : s'.1 = pqs.take s'.1.length := by
        rw [hs', hpre (Nat.le_of_lt hlt), List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left (Nat.le_of_lt hpl), List.take_add_one, hqp]
        simp
      exact ih rb0 hrb0 hrb0c (by rw [hs1]; exact hTP.take _) (fun _ => hs1) hvq.2 rs (by rw [hsh]; exact hrs)
        hrsc
    · obtain ⟨-, -, -, ⟨g, -, hUn⟩, -, hpos⟩ := hFd (Nat.le_of_not_lt hlt)
      have hqS : ∀ i, FreeIn i q.2 → addQs (fun _ => False) s.1 i.val := fun i hi =>
        hraS i (freeIn_unannotates hUn hi)
      have hTs' : TeleScoped (fun _ => False) s'.1 := by
        rw [hs']; exact hTs.append ⟨hqS, trivial⟩
      have hpre' : s'.1.length ≤ np.val → s'.1 = pqs.take s'.1.length := fun hle => by
        rw [hs', List.length_append, List.length_singleton] at hle
        omega
      obtain ⟨cA, cB, nm, po, -, hst, -, -, -, -, -, -, -, hxN, -, hlB, hout, hsh⟩ := hpos rfl
      rcases hsh with ⟨-, hsh, -⟩ | ⟨fam, xs', i3, pps, rfam, hpo, hsh, -, hpps, hfam, hi3⟩
      · exact ih rb0 hrb0 hrb0c hTs' hpre' hvq.2 (rs ++ [none])
          (by rw [hsh]; exact List.rel_append hrs (.cons trivial .nil))
          (fun rsh n hm i => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hrsc rsh n hm i
            · simp at hm)
      · -- a recursive field: its shape is closed
        obtain ⟨raw', ps', hsteps, -, -, hsome, -⟩ := hout
        obtain ⟨hfam', -, -, hxs', -⟩ := hsome fam xs' hpo
        obtain rfl := RawTermDenotes.functional hfam (hfam'.mono hxN)
        have hpq : pps = ps' :=
          forall₂_varOK_functional hpps (by simpa using hxs'.imp fun _ _ hv => hv.grow hxN hlB)
        subst hpq
        have hE := hst.2.2.2.1
        have hrows : ∀ n d value hints V, rows n = some d → d.kind = .Definition value hints →
            RawTermDenotes (arenaCell cB.en.t.scope.nodes) value V → ∀ i, ¬ FreeIn i V := by
          intro n d value hints V hd hk hV i hi
          obtain ⟨raw, hr, h0⟩ := hE.valueClosed n d value hints hd hk
          rw [RawTermDenotes.functional hV hr] at hi
          exact freeBound_eq_zero_iff.mp h0 i hi
        obtain ⟨hT, hR⟩ := hsteps.scoped hrows hraS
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
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck'.en.t.scope.nodes ck'.en.locals) params.val pqs)
    (hTP : TeleScoped (fun _ => False) pqs) :
    ∀ {cs : List inductive.Ctor} {shs : List (alloc.vec.Vec (Option (U32 × Usize)))},
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, Q ck0 ∧
        CtorCert rows W T Δ ck0 ck' x inds params levels ul .Positive sh) cs shs →
      (∀ c ∈ cs, ∃ raw, RawTermDenotes (arenaCell ck'.en.t.scope.nodes) c.d.ty raw ∧ ∀ i, ¬ FreeIn i raw) →
      ∃ crs, List.Forall₂ (CtorRaw ck'.en.t.scope.nodes) (cs.zip shs) crs ∧
        ∀ cr ∈ crs, (∀ i, ¬ FreeIn i cr.2.1) ∧ ∀ rsh n, some (rsh, n) ∈ cr.2.2 → ∀ i, ¬ FreeIn i rsh
  | _, _, .nil, _ => ⟨[], .nil, fun _ h => by cases h⟩
  | c :: cs, sh :: shs, .cons ⟨_, _, i0, xs, qsF, _, _, _, hi0, _, hrun, _, hT, _⟩ t, hty => by
    obtain ⟨raw, hr, hcl⟩ := hty c List.mem_cons_self
    obtain ⟨rs, hrs, hrsc⟩ := ctorTele_shapes hps hTP hT raw hr hcl trivial
      (fun _ => by simp) (fun rest he => by simp only [List.nil_append] at he; rw [← he]; exact hrun.1) [] .nil
      (fun _ _ h => by cases h)
    obtain ⟨crs, hcrs, hcrsc⟩ := ctorRaw_of_certs hps hTP t fun c' hc' => hty c' (List.mem_cons_of_mem _ hc')
    refine ⟨(c, raw, rs) :: crs, .cons ⟨rfl, hr, hrs⟩ hcrs, fun cr hcr => ?_⟩
    rcases List.mem_cons.mp hcr with rfl | hcr
    · exact ⟨hcl, hrsc⟩
    · exact hcrsc cr hcr

/-- The eliminator universe of a family that may eliminate into any sort (`inductive.rs:1049-1056`):
a fresh universe name, interned into the environment, and its level, interned into the term store. -/
theorem elim_universe_ok {rows' : U32 → Option env.Decl} {t t' : term.Terms} {ev ev' : env.Environment}
    {ps : Slice U32} {n elim : U32}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev synthetic.Context.LIVE rows') (hfu : inductive.fresh_universe ev ps = ok (n, ev'))
    (hl : term.Terms.level t (level_ast.Univ.Param n) = ok (elim, t')) :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧ t'.scope = t.scope ∧
      ArenaExtends t.u.levels t'.u.levels ∧ arenaCell t'.u.levels elim.val = some (level_ast.Univ.Param n) ∧
      EnvOK t' ev' synthetic.Context.LIVE rows' ∧ ArenaExtends ev.names ev'.names := by
  obtain ⟨hk, hg, hkeep, hc⟩ := fresh_universe_interns hfu
  obtain ⟨ht', hok', hlw', hinst', hxL, hcell⟩ := terms_level_ok hok hlw hinst hl
  have hsc : t'.scope = t.scope := by rw [ht']
  refine ⟨hok', hlw', hinst', hsc, hxL, hcell, ?_, (hkeep hE.namesWF).2⟩
  exact (hE.intern hk hg hkeep hc).grow (by rw [hsc]; exact ArenaExtends.refl _) hlw.mem hlw'.mem hxL

/-- The fourth phase of `generate_inner` (`inductive.rs:1057-1060`): a fresh checker over the term store
and the environment with the eliminator universe, under the recursors' universe parameters. -/
theorem generate_phase4 {rows2 : U32 → Option env.Decl} {ck5 : check.Checker} {G5 : Ghost} {Δ5 : Ctx}
    {t7 : term.Terms} {e : env.Environment} {v1 : alloc.vec.Vec U32} {unsafe_ : Bool} {ck7 : check.Checker}
    (hinv5 : Inv (engineWorld ck5.en) G5 Δ5 ck5.en) (ho5 : OuterOK rows2 ck5.en) (hNR : AuthorizedNatReserved)
    (hok7 : StoreOK t7.u.levels t7.scope) (hlw7 : LevelArenaWF t7.u.levels) (hinst7 : InstOK t7)
    (hE7 : EnvOK t7 e synthetic.Context.LIVE rows2)
    (hxN7 : ArenaExtends ck5.en.t.scope.nodes t7.scope.nodes) (hxL7 : ArenaExtends ck5.en.t.u.levels t7.u.levels)
    (hnames7 : ArenaExtends ck5.en.env.names e.names)
    (hkn7 : nbe.Known.new e synthetic.Context.LIVE = ok ck5.en.known)
    (hauth7 : ∀ n, NativeMatch ck5.en.t ck5.en.env ck5.en.context n →
      NativeMatch t7 e synthetic.Context.LIVE n)
    (hws : check.Checker.with_safety t7 e synthetic.Context.LIVE ck5.en.s v1 unsafe_ = ok ck7) :
    ∃ (G7 : Ghost) (Δ7 : Ctx), Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧ OuterOK rows2 ck7.en ∧
      WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) ∧ StoreInv (engineWorld ck7.en) G7 ck7.en.s e ∧
      ck7.en.t = t7 ∧ ck7.en.env = e ∧ ck7.en.context = synthetic.Context.LIVE ∧ ck7.en.known = ck5.en.known ∧
      ck7.en.locals.val = [] ∧ ck7.en.«meta».val = [] ∧ Δ7.params = v1.val ∧ Δ7.unsafe_ = unsafe_ ∧
      Δ7.partial_ = false := by
  obtain ⟨G7, Δ7, hinv7, ho7, hX7, hst7, ht7, hev7, hctx7, hkn7', hloc7, hm7, hp7, hu7, hpa7, -⟩ :=
    checker_with_safety_extends hinv5.toStoreInv ho5 hws hok7 hlw7 hinst7 hE7 (fun _ _ h => h) hxN7 hxL7
      hnames7 hkn7 hauth7 hNR
  exact ⟨G7, Δ7, hinv7, ho7, hX7, hst7, ht7, hev7, hctx7, hkn7', hloc7, hm7, hp7, hu7, hpa7⟩

#print axioms generate_phase4

/-- A checker made by `Checker::with_safety` holds no gadgets yet. -/
theorem with_safety_gadgets {t : term.Terms} {e : env.Environment} {ctx : synthetic.Context} {st : nbe.Store}
    {ps : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (h : check.Checker.with_safety t e ctx st ps unsafe_ = ok ck) : ck.gadgets = none := by
  unfold check.Checker.with_safety at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- A checker holding no gadgets keeps the gadget invariant over any rows. -/
theorem gadgetsInv_none {t : term.Terms} {rows : U32 → Option env.Decl} : GadgetsInv t rows none :=
  fun _ h => by cases h

/-- The known constants of an environment depend only on its name map. -/
theorem known_new_name_map {ev ev' : env.Environment} (h : ev'.name_map = ev.name_map) (ctx : synthetic.Context) :
    nbe.Known.new ev' ctx = nbe.Known.new ev ctx := by
  have hc : ∀ text, synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev' text =
      synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev text := fun text => by
    unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call env.Environment.impl.name_map
    rw [h]
  unfold nbe.Known.new synthetic.known nbe.Known.resolved
  simp only [hc]

/-- `inductive::check_computation_rules` (`inductive.rs:1742-1747`) changes only the term store and the
checking store, growing the term store and keeping its invariants. -/
def ComputationRulesFrame : Prop :=
  ∀ (inp inp' : parse.Input) (recs : Slice env.Decl),
    inductive.check_computation_rules inp recs = ok (.Ok (), inp') →
    StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
    inp' = { inp with t := inp'.t, checks := inp'.checks } ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧
      LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧ ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
      ArenaExtends inp.t.u.levels inp'.t.u.levels

/-- An admissible row stays admissible over a larger term store and an environment with the same names. -/
theorem RowOK.mono {t t' : term.Terms} {ev ev' : env.Environment} {d : env.Decl} (h : RowOK t ev d)
    (hn : ArenaExtends t.scope.nodes t'.scope.nodes) (hlw : InMemoryArenaWF t.u.levels)
    (hlw' : InMemoryArenaWF t'.u.levels) (hl : ArenaExtends t.u.levels t'.u.levels) (hnm : ev'.names = ev.names) :
    RowOK t' ev' d := by
  obtain ⟨⟨r1, hr1, h1⟩, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨⟨r1, hr1.mono hn, h1⟩, fun val hints hk => ?_, fun np ni nm nmin rules k ind r hk hm => ?_,
    fun np ni ctors rec refl nst all res idx hk =>
      Nat.lt_of_lt_of_le (h4 np ni ctors rec refl nst all res idx hk) (arenaLen_le_of_extends hlw hlw' hl),
    h5, by rw [hnm]; exact h6, by rw [hnm]; exact h7, h8⟩
  · obtain ⟨r, hr, h0⟩ := h2 val hints hk
    exact ⟨r, hr.mono hn, h0⟩
  · obtain ⟨r', hr, h0⟩ := h3 np ni nm nmin rules k ind r hk hm
    exact ⟨r', hr.mono hn, h0⟩

theorem foldl_update_not_mem {n : U32} :
    ∀ (ds : List env.Decl) (r : U32 → Option env.Decl), n ∉ ds.map (·.name) →
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r n = r n
  | [], _, _ => rfl
  | d :: ds, r, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    rw [List.foldl_cons, foldl_update_not_mem ds _ hn.2, Function.update_of_ne hn.1]

theorem foldl_update_congr :
    ∀ (ds : List env.Decl) (r r' : U32 → Option env.Decl), (∀ n, n ∉ ds.map (·.name) → r n = r' n) →
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r =
        ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r'
  | [], _, _, h => funext fun n => h n List.not_mem_nil
  | d :: ds, r, r', h => by
    rw [List.foldl_cons, List.foldl_cons]
    refine foldl_update_congr ds _ _ fun n hn => ?_
    by_cases hd : n = d.name
    · subst hd; simp only [Function.update_self]
    · rw [Function.update_of_ne hd, Function.update_of_ne hd]
      exact h n (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hd, hn⟩)

theorem clearRules_name (d : env.Decl) : (clearRules d).name = d.name := by
  unfold clearRules; split <;> rfl

/-- Installing the full rows over their rule-free ones leaves the full rows. -/
theorem foldl_update_clearRules (ds : List env.Decl) (r : U32 → Option env.Decl) :
    ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        ((ds.map clearRules).foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r) =
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r :=
  foldl_update_congr ds _ _ fun n hn => foldl_update_not_mem _ r (by
    rw [List.map_map]; simpa only [Function.comp_def, clearRules_name] using hn)

/-- The last phase of `generate_inner` (`inductive.rs:1061-1072`): the generated recursors are declared
without their rules, the computation rules are checked, and the rules are installed, resetting the
checking store. -/
theorem generate_phase5 (hccr : ComputationRulesFrame) {rows2 : U32 → Option env.Decl} {inp2 : parse.Input}
    {t9 : term.Terms} {e : env.Environment} {s20 : nbe.Store} {decls : Slice env.Decl}
    {v2 : alloc.vec.Vec env.Decl} {inp3 inp4 inp5 : parse.Input}
    (hok9 : StoreOK t9.u.levels t9.scope) (hlw9 : LevelArenaWF t9.u.levels) (hinst9 : InstOK t9)
    (hE9 : EnvOK t9 e synthetic.Context.LIVE rows2) (hrows : ∀ d ∈ decls.val, RowOK t9 e d)
    (hwr : inductive.without_rules decls = ok v2)
    (hdc : inductive.declare { inp2 with t := t9, env := e, checks := s20 } (alloc.vec.Vec.deref v2) =
      ok (.Ok (), inp3))
    (hcr : inductive.check_computation_rules inp3 decls = ok (.Ok (), inp4))
    (hir : inductive.install_rules inp4 decls = ok inp5) :
    StoreOK inp5.t.u.levels inp5.t.scope ∧ LevelArenaWF inp5.t.u.levels ∧ InstOK inp5.t ∧
      ArenaExtends t9.scope.nodes inp5.t.scope.nodes ∧ ArenaExtends t9.u.levels inp5.t.u.levels ∧
      inp5.env.names = e.names ∧ inp5.env.name_map = e.name_map ∧ inp5.env.name_keys = e.name_keys ∧
      inp5.env.name_intern = e.name_intern ∧
      (∀ W, StoreInv W Ghost.init inp5.checks inp5.env) ∧
      (∀ (n : U32) (d0 : env.Decl), rows2 n = some d0 →
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) n
          = some d0) ∧
      EnvOK inp5.t inp5.env synthetic.Context.LIVE
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) ∧
      inp5 = { inp2 with t := inp5.t, env := inp5.env, checks := inp5.checks } := by
  have hv2 : (alloc.vec.Vec.deref v2).val = decls.val.map clearRules := by
    rw [← without_rules_val hwr]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  obtain ⟨hinp3, hn3, hm3, hk3, hi3, hnot3, hE3⟩ := declare_ok hdc hE9 (fun d hd => by
    rw [hv2] at hd
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd
    exact (hrows d0 hd0).clear_rules)
  have ht3 : inp3.t = t9 := by rw [hinp3]
  obtain ⟨hinp4, hok4, hlw4, hinst4, hxN4, hxL4⟩ :=
    hccr inp3 inp4 decls hcr (by rw [ht3]; exact hok9) (by rw [ht3]; exact hlw9) (by rw [ht3]; exact hinst9)
  rw [ht3] at hxN4 hxL4
  have hev4 : inp4.env = inp3.env := by rw [hinp4]
  have hE4 : EnvOK inp4.t inp4.env synthetic.Context.LIVE
      ((alloc.vec.Vec.deref v2).val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) := by
    rw [hev4]; exact hE3.grow hxN4 hlw9.mem hlw4.mem hxL4
  obtain ⟨ht5, hn5, hm5, hk5, hi5, hst5, hE5, hinp5⟩ := install_rules_ok hir hE4 (fun d hd =>
    (hrows d hd).mono hxN4 hlw9.mem hlw4.mem hxL4 (by rw [hev4, hn3]))
  have hfold := foldl_update_clearRules decls.val rows2
  rw [hv2, hfold] at hE5
  refine ⟨by rw [ht5]; exact hok4, by rw [ht5]; exact hlw4, by rw [ht5]; exact hinst4, by rw [ht5]; exact hxN4,
    by rw [ht5]; exact hxL4, by rw [hn5, hev4, hn3], by rw [hm5, hev4, hm3], by rw [hk5, hev4, hk3], by rw [hi5, hev4, hi3],
    fun W => (store_default_inv hst5).1, fun n d0 hd0 => ?_, by rw [ht5]; exact hE5, ?_⟩
  swap
  · rw [hinp5, hinp4, hinp3]
  have hnm := hnot3 n d0 hd0
  rw [hv2, List.map_map] at hnm
  simp only [Function.comp_def, clearRules_name] at hnm
  rw [foldl_update_not_mem decls.val rows2 hnm]
  exact hd0

#print axioms generate_phase5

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
  · intro _ _ _ _ _ _ _ _ _ h; rw [hk] at h; cases h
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
    {N : verified_arena.Arena expr_ast.Node} {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {np nInds : Usize} {k : Bool}
    {t : term.Terms} {ev : env.Environment} {decls : List env.Decl}
    (hd : List.Forall₂ (DeclOut self inds N Pv Mv Miv P M Mi Rs Is np nInds k) decls (inds.zipIdx 0))
    (hcl : ∀ d ∈ decls, TermClosed t d.ty ∧ ∀ np ni nm nmin (rules : alloc.vec.Vec env.Rule) k ind,
      d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, TermClosed t r.rhs)
    (hnm : ∀ n ∈ self.names.val, n.val < arenaLen ev.names)
    (hrsv : ∀ (i : Nat) (n : U32) (ind : inductive.Ind), self.names.val[i]? = some n → inds[i]? = some ind →
      ∀ text, arenaCell ev.names n.val = some text → text ∈ reservedTexts → ind.d.unsafe_ = false) :
    ∀ d ∈ decls, RowOK t ev d := by
  intro d hdm
  have hd' := forall₂_imp_mem
    (S := fun a b => b ∈ inds.zipIdx 0 ∧ DeclOut self inds N Pv Mv Miv P M Mi Rs Is np nInds k a b) hd
    fun _ _ hab hb => ⟨hb, hab⟩
  obtain ⟨ik, hik, hD⟩ := forall₂_mem_left hd' hdm
  obtain ⟨iq, -, hname, -, hunsafe, hpart, -, rules, hk, -⟩ := hD
  obtain ⟨-, hget⟩ := mem_zipIdx_get hik
  rw [Nat.sub_zero] at hget
  obtain ⟨hty, hrhs⟩ := hcl d hdm
  exact RowOK.recursor hk hty (hrhs _ _ _ _ _ _ _ hk)
    (fun text hc ht => by rw [hunsafe]; exact hrsv ik.2 d.name ik.1 hname hget text hc ht) hpart
    (hnm _ (List.mem_of_getElem? hname))

#print axioms declOut_rowOK

/-- The locals a checker saves before handing back its parts are the engine's locals. -/
theorem saved_locals_eq {en : nbe.Engine} {s : Slice (U32 × Option U32)} {sl : alloc.vec.Vec (U32 × Option U32)}
    (hs : nbe.Engine.impl.locals en = ok s)
    (hsl : alloc.slice.Slice.to_vec (BuiltinClone (U32 × Option U32)) s = ok sl) : sl = en.locals := by
  unfold nbe.Engine.impl.locals at hs
  cases Result.ok_injective hs
  have hsp := alloc.slice.Slice.to_vec_spec (BuiltinClone (U32 × Option U32)) (alloc.vec.Vec.deref en.locals)
    (fun _ _ => rfl)
  rw [hsl, WP.spec_ok] at hsp
  exact alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using (congrArg Slice.val hsp).symm)

include hF in
/-- `inductive::generate_inner` (`inductive.rs:991-1075`) on a non-nested block. Over an input whose term
store and environment satisfy the invariants, the formers are checked and declared (phase 1), the
constructors are checked and declared (phase 2), and whether the family eliminates only into `Prop` is
decided (phase 3), with their certificates. The recursors' checker `t7` satisfies the premises of
`recursor_declarations_ok` and runs `recursor_declarations` to the generated rows, whose types and
rule right-hand sides are closed; the output's term store and environment satisfy the invariants, its
checking store is fresh, and its environment holds exactly the input's rows, the formers', the
constructors' and the generated recursors'. -/
theorem generate_inner_ok (hauth : AuthorizedMono)
    (hccr : ComputationRulesFrame) (hNR : AuthorizedNatReserved)
    {inp : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {kn : nbe.Known} {W : World} {G : Ghost}
    (hokI : StoreOK inp.t.u.levels inp.t.scope) (hlwI : LevelArenaWF inp.t.u.levels) (hinstI : InstOK inp.t)
    (hEI : EnvOK inp.t inp.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new inp.env synthetic.Context.LIVE = ok kn) (hWI : WorldOf inp.t inp.env kn W)
    (hstI : StoreInv W G inp.checks inp.env) (hntI : NameTablesOK inp.env)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < arenaLen inp.t.scope.nodes)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen inp.t.scope.nodes)
    (hfs : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d)
    (hcfs : ∀ c ∈ ctors.val, DeclFacts inp.t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32)
    (hsafe : ∀ c ∈ ctors.val, c.d.unsafe_ = false)
    (hrlen : inds.val.length ≤ recnames.val.length) (hrn : ∀ n ∈ recnames.val, n.val < arenaLen inp.env.names)
    (hrsv : ∀ (i : Nat) (n : U32) (ind : inductive.Ind), recnames.val[i]? = some n → inds.val[i]? = some ind →
      ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts → ind.d.unsafe_ = false)
    {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {res : U32} {ils : alloc.vec.Vec U32}
    {out : parse.Input}
    (h : inductive.generate_inner inp inds ctors recnames = ok (.Ok (decls, recursive, reflexive, res, ils), out)) :
    ∃ (i0 : inductive.Ind) (ck1 : check.Checker) (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (params : alloc.vec.Vec U32)
      (pqs : List (U32 × RawTerm)) (names levels : alloc.vec.Vec U32) (ds : List env.Decl)
      (ck3 : check.Checker) (G3 : Ghost) (Δ3 : Ctx) (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (ck5 : check.Checker) (G5 : Ghost) (Δ5 : Ctx) (b : Bool) (t7 : term.Terms),
      inds.val[0]? = some i0 ∧
      Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧ WorldExtends W (engineWorld ck1.en) ∧
      EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
      (ck1.en.env = inp.env ∧ ck3.en.env.name_map = inp.env.name_map) ∧
      Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
      LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
      List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
      List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val i0.d.params.val ∧
      (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val
        ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
      (∀ S, NamesFresh W S → (∀ ind ∈ inds.val, RawNamed inp.t.scope.nodes ind.d.ty S) →
        ∀ s (hs : s < inds.val.length), ∃ xs, xs.length = i0.params.val + (inds.val[s]'hs).indices.val ∧
          FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
            (inds.val[s]'hs).d.ty i0.params.val xs ul ∧
          (∀ k (hk : k < xs.length) xi, arenaCell ck1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
            ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
          ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
            (decide (s = 0)) i0.params.val k (xs[k]'hk)) ∧ GadgetsInv ck1.en.t rows ck1.gadgets ∧
      OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs ∧ params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (arenaCell ck1.en.t.scope.nodes) c.d.ty raw →
        ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = ok true)
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = ok true) a) ∧
      (∀ i ∈ inds.val.take ils.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
      ils.val.length = inds.val.length ∧
      (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = synthetic.Context.LIVE ∧ ck3.en.known = ck1.en.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧ WorldExtends (engineWorld ck1.en) (engineWorld ck3.en) ∧
      LevelArenaWF ck3.en.t.u.levels ∧
      ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes ∧
      ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
        ck0.en.context = synthetic.Context.LIVE ∧
        CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
          (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
          ul .Positive sh) ctors.val shapes.val ∧
      Inv (engineWorld ck5.en) G5 Δ5 ck5.en ∧ WorldExtends (engineWorld ck3.en) (engineWorld ck5.en) ∧
      LevelArenaWF ck5.en.t.u.levels ∧
      ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes ∧
      ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
      Δ5.params = i0.d.params.val ∧ Δ5.unsafe_ = i0.d.unsafe_ ∧ Δ5.partial_ = false ∧
      (b = false → term.Terms.positive ck3.en.t res = ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
        (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
          RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
          FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) ∧
      t7.scope = ck5.en.t.scope ∧ t7.instance_params = ck5.en.t.instance_params ∧
      ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
      names.val = inds.val.map (·.d.name) ∧
      (∃ (t0 : term.Terms) (ck0 : check.Checker) (input1 : parse.Input) (ck2 : check.Checker)
          (input2 : parse.Input) (ck4 : check.Checker),
        term.Terms.param_levels inp.t (alloc.vec.Vec.deref i0.d.params) = ok (levels, t0) ∧
        check.Checker.with_safety t0 inp.env synthetic.Context.LIVE inp.checks i0.d.params i0.d.unsafe_ = ok ck0 ∧
        inductive.check_formers_and_domains ck0 inds ctors i0.params (alloc.vec.Vec.new U32) =
          ok (.Ok (res, ils), ck1, params) ∧
        inductive.has_recursive_ctor ck1.en.t inp.env synthetic.Context.LIVE ctors (alloc.vec.Vec.deref names) =
          ok recursive ∧
        inductive.declare_checked_inductives { inp with t := ck1.en.t, checks := ck1.en.s } inds ctors
          (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = ok (.Ok (), input1) ∧
        check.Checker.continuing input1.t input1.env synthetic.Context.LIVE input1.checks i0.d.params i0.d.unsafe_
          ck1.en.locals ck1.en.local_binders = ok ck2 ∧
        inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) res
          (alloc.vec.Vec.deref names) .Positive = ok (.Ok (reflexive, shapes), ck3) ∧
        inductive.declare_constructors { input1 with t := ck3.en.t, checks := ck3.en.s } ctors i0.params =
          ok (.Ok (), input2) ∧
        check.Checker.continuing input2.t input2.env synthetic.Context.LIVE input2.checks i0.d.params i0.d.unsafe_
          ck3.en.locals ck3.en.local_binders = ok ck4 ∧
        inductive.eliminates_only_into_prop ck4 inds ctors (alloc.vec.Vec.deref params) res = ok (.Ok b, ck5)) ∧
      (∃ (ck7 : check.Checker) (G7 : Ghost) (Δ7 : Ctx) (ck8 : check.Checker) (recps : alloc.vec.Vec U32) (k : Bool)
          (elim : U32),
          Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧
          OuterOK (ctors.val.foldl
            (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
            ck7.en ∧
          ck7.en.«meta».val = [] ∧ WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) ∧ ck7.en.t = t7 ∧
          (∃ e7, ck7.en.env = e7 ∧
            check.Checker.with_safety t7 e7 synthetic.Context.LIVE ck5.en.s recps i0.d.unsafe_ = ok ck7 ∧
            (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
            (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) = ok (n, e7) ∧
              term.Terms.level ck5.en.t (level_ast.Univ.Param n) = ok (elim, t7))) ∧
          Δ7.params = recps.val ∧ (∀ i ∈ inds.val, i.d.ty.val < arenaLen ck7.en.t.scope.nodes) ∧
          (∀ i ∈ inds.val, RawScoped ck7.en.t.scope.nodes i.d.ty (fun _ => False)) ∧
          (∃ crs, List.Forall₂ (CtorRaw ck7.en.t.scope.nodes) (ctors.val.zip shapes.val) crs) ∧
          ctors.val.length = shapes.val.length ∧
          inductive.recursor_declarations ck7 inds ctors (alloc.vec.Vec.deref shapes) recnames
            (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) k elim = ok (.Ok decls, ck8) ∧
          (k = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = ok true ∧
            ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
          (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
          (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
            recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
          (StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
            res.val < arenaLen out.t.u.levels ∧
            ArenaExtends inp.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends inp.t.u.levels out.t.u.levels ∧
            ArenaExtends ck5.en.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends ck5.en.t.u.levels out.t.u.levels ∧
            ArenaExtends ck8.en.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends ck8.en.t.u.levels out.t.u.levels ∧
            ArenaExtends ck7.en.t.u.levels ck8.en.t.u.levels ∧
            ArenaExtends inp.env.names out.env.names ∧ NameTablesOK out.env ∧
            (∀ W', StoreInv W' Ghost.init out.checks out.env) ∧
            (∀ d ∈ decls.val, RowOK out.t out.env d) ∧
            (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → (decls.val.foldl
              (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              (ctors.val.foldl
                (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                  Function.update r c.d.name (some (ctorRow i0.params c)))
                (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                  rows))) n = some d0) ∧
            EnvOK out.t out.env synthetic.Context.LIVE (decls.val.foldl
              (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              (ctors.val.foldl
                (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                  Function.update r c.d.name (some (ctorRow i0.params c)))
                (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                  rows))) ∧
            out = { inp with t := out.t, env := out.env, checks := out.checks })) := by
  unfold inductive.generate_inner at h
  -- phase 1
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default, bind_ok] at h
  obtain ⟨names, hnames, h3⟩ := bind_eq_ok h
  have hnv : names.val = inds.val.map (·.d.name) := by
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter at hnames
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hnames
    obtain ⟨l, hl, hnames⟩ := bind_eq_ok hnames
    have hl' := iterToList_spec (map_pops
      (f := inductive.generate_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32) slice_pops
      (g := fun _ (x : inductive.Ind) => x.d.name)
      (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm,
        (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩)) _ _ _ hl
    split at hnames
    · cases Result.ok_injective hnames
      rw [alloc.vec.Vec.from_val, hl']
      simp [sliceRest]
    · simp at hnames
  obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
  have hi0 : inds.val[0]? = some i1 := by simpa using slice_index_usize_eq hi1
  obtain ⟨ps, hps, h5⟩ := bind_eq_ok h4
  obtain ⟨⟨levels, t⟩, hpl, h6⟩ := bind_eq_ok h5
  try simp only [Aeneas.Std.uncurry_apply_pair] at h6
  obtain ⟨⟨t1, _⟩, ht1, h7⟩ := bind_eq_ok h6
  try simp only [Aeneas.Std.uncurry_apply_pair] at h7
  obtain ⟨⟨s1, _⟩, hs1, h8⟩ := bind_eq_ok h7
  try simp only [Aeneas.Std.uncurry_apply_pair] at h8
  obtain ⟨v, hv, h9⟩ := bind_eq_ok h8
  obtain ⟨ck, hws, h10⟩ := bind_eq_ok h9
  obtain ⟨⟨r0, ck1, params⟩, hfd, h11⟩ := bind_eq_ok h10
  try simp only [Aeneas.Std.uncurry_apply_pair] at h11
  obtain ⟨s2, hs2, h12⟩ := bind_eq_ok h11
  obtain ⟨sl, hsl, h13⟩ := bind_eq_ok h12
  obtain ⟨sb, hsb, h14⟩ := bind_eq_ok h13
  obtain ⟨⟨t2, s3⟩, hip, h15⟩ := bind_eq_ok h14
  try simp only [Aeneas.Std.uncurry_apply_pair] at h15
  rw [vec_clone_ok (fun _ => rfl) i1.d.params] at hps
  rw [vec_clone_ok (fun _ => rfl) ps] at hv
  have hps' := Result.ok_injective hps
  have hv' := Result.ok_injective hv
  subst hps' hv'
  have ht1' := take_terms ht1
  have hs1' := take_store hs1
  subst ht1' hs1'
  unfold check.Checker.into_parts nbe.Engine.into_parts at hip
  obtain ⟨ht2, hs3⟩ := Prod.mk.inj (Result.ok_injective hip)
  subst ht2 hs3
  have hsl1 := saved_locals_eq hs2 hsl
  rw [vec_clone_ok (fun _ => rfl) ck1.en.local_binders] at hsb
  have hsb1 := Result.ok_injective hsb
  subst hsl1 hsb1
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h15)).1
  | Ok val =>
  obtain ⟨result1, index_levels⟩ := val
  try simp only at h15
  obtain ⟨recursive1, hrec, h16⟩ := bind_eq_ok h15
  obtain ⟨⟨r1, input1⟩, hdci, h17⟩ := bind_eq_ok h16
  try simp only [Aeneas.Std.uncurry_apply_pair] at h17
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h17)).1
  | Ok u1 =>
  cases u1
  try simp only at h17
  -- the walk of phase 2
  obtain ⟨⟨t3, _⟩, ht3, h18⟩ := bind_eq_ok h17
  try simp only [Aeneas.Std.uncurry_apply_pair] at h18
  obtain ⟨⟨s7, _⟩, hs7, h19⟩ := bind_eq_ok h18
  try simp only [Aeneas.Std.uncurry_apply_pair] at h19
  obtain ⟨ck2, hc2, h20⟩ := bind_eq_ok h19
  obtain ⟨⟨checked, ck3⟩, hcc, h21⟩ := bind_eq_ok h20
  try simp only [Aeneas.Std.uncurry_apply_pair] at h21
  obtain ⟨s11, hs11, h22⟩ := bind_eq_ok h21
  obtain ⟨sl1, hsl1, h23⟩ := bind_eq_ok h22
  obtain ⟨sb1, hsb1, h24⟩ := bind_eq_ok h23
  obtain ⟨⟨t4, s12⟩, hip2, h25⟩ := bind_eq_ok h24
  try simp only [Aeneas.Std.uncurry_apply_pair] at h25
  have ht3' := take_terms ht3
  have hs7' := take_store hs7
  subst ht3' hs7'
  unfold check.Checker.into_parts nbe.Engine.into_parts at hip2
  obtain ⟨ht4, hs12⟩ := Prod.mk.inj (Result.ok_injective hip2)
  subst ht4 hs12
  have hsl1' := saved_locals_eq hs11 hsl1
  rw [vec_clone_ok (fun _ => rfl) ck3.en.local_binders] at hsb1
  have hsb1' := Result.ok_injective hsb1
  subst hsl1' hsb1'
  cases checked with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h25)).1
  | Ok val1 =>
  obtain ⟨reflexive1, shapes⟩ := val1
  try simp only at h25
  obtain ⟨⟨r2, input2⟩, hdc, h26⟩ := bind_eq_ok h25
  try simp only [Aeneas.Std.uncurry_apply_pair] at h26
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h26)).1
  | Ok u2 =>
  cases u2
  try simp only at h26
  -- the walk of phase 3
  obtain ⟨⟨t5, _⟩, ht5, h27⟩ := bind_eq_ok h26
  try simp only [Aeneas.Std.uncurry_apply_pair] at h27
  obtain ⟨⟨s13, _⟩, hs13, h28⟩ := bind_eq_ok h27
  try simp only [Aeneas.Std.uncurry_apply_pair] at h28
  obtain ⟨ck4, hc4, h29⟩ := bind_eq_ok h28
  obtain ⟨⟨op, ck5⟩, heo, h30⟩ := bind_eq_ok h29
  try simp only [Aeneas.Std.uncurry_apply_pair] at h30
  obtain ⟨⟨ck6, k⟩, hk, h31⟩ := bind_eq_ok h30
  try simp only [Aeneas.Std.uncurry_apply_pair] at h31
  obtain ⟨⟨t6, s15⟩, hip3, h32⟩ := bind_eq_ok h31
  try simp only [Aeneas.Std.uncurry_apply_pair] at h32
  have ht5' := take_terms ht5
  have hs13' := take_store hs13
  subst ht5' hs13'
  have hkk : ck6 = ck5 ∧ (k = true ↔ inds.val.length = 1 ∧
      universe.Terms.level_eq ck5.en.t result1 0#u32 = ok true ∧ ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) := by
    split at hk
    · rename_i hl1
      have hl1' : inds.val.length = 1 := by
        have : (Slice.len inds).val = 1 := by rw [hl1]; rfl
        exact this
      obtain ⟨b0, hb0, hk1⟩ := bind_eq_ok hk
      split at hk1
      · rename_i hbt
        split at hk1
        · rename_i hc1
          obtain ⟨c, hc, hk2⟩ := bind_eq_ok hk1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk2)
          have hcl : ctors.val = [c] := by
            have hlen : ctors.val.length = 1 := by
              have : (Slice.len ctors).val = 1 := by rw [hc1]; rfl
              exact this
            obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
            have hg := slice_index_usize_eq hc
            rw [ha] at hg ⊢
            have hg' : ([a] : List inductive.Ctor)[0]? = some c := hg
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hg'
            rw [hg']
          refine ⟨rfl, fun hd => ⟨hl1', by rw [hb0, hbt], c, hcl, of_decide_eq_true hd⟩, ?_⟩
          rintro ⟨-, -, c', hc', hf⟩
          rw [hcl] at hc'
          cases hc'
          exact decide_eq_true hf
        · rename_i hc1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk1)
          refine ⟨rfl, (fun h => by cases h), ?_⟩
          rintro ⟨-, -, c', hc', -⟩
          exact absurd (UScalar.eq_of_val_eq (by
            change ctors.val.length = (1#usize).val; rw [hc']; rfl)) hc1
      · rename_i hbf
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk1)
        refine ⟨rfl, (fun h => by cases h), ?_⟩
        rintro ⟨-, hlt, -⟩
        rw [hlt] at hb0
        cases Result.ok_injective hb0
        exact absurd rfl hbf
    · rename_i hl1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
      refine ⟨rfl, (fun h => by cases h), ?_⟩
      rintro ⟨hlen, -⟩
      exact absurd (UScalar.eq_of_val_eq (by change inds.val.length = (1#usize).val; rw [hlen]; rfl)) hl1
  obtain ⟨hck6, hkeq⟩ := hkk
  subst ck6
  unfold check.Checker.into_parts nbe.Engine.into_parts at hip3
  obtain ⟨ht6, hs15⟩ := Prod.mk.inj (Result.ok_injective hip3)
  subst ht6 hs15
  cases op with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h32)).1
  | Ok val2 =>
  try simp only at h32
  -- the walk of phases 4 and 5
  obtain ⟨⟨t7, e, recps, elim⟩, hbr, h33⟩ := bind_eq_ok h32
  try simp only [Aeneas.Std.uncurry_apply_pair] at h33
  obtain ⟨⟨t8, _⟩, ht8, h34⟩ := bind_eq_ok h33
  try simp only [Aeneas.Std.uncurry_apply_pair] at h34
  obtain ⟨⟨s16, _⟩, hs16, h35⟩ := bind_eq_ok h34
  try simp only [Aeneas.Std.uncurry_apply_pair] at h35
  obtain ⟨v1, hv1, h36⟩ := bind_eq_ok h35
  obtain ⟨ck7, hws7, h37⟩ := bind_eq_ok h36
  obtain ⟨⟨generated, ck8⟩, hrd, h38⟩ := bind_eq_ok h37
  try simp only [Aeneas.Std.uncurry_apply_pair] at h38
  obtain ⟨⟨t9, s20⟩, hip4, h39⟩ := bind_eq_ok h38
  try simp only [Aeneas.Std.uncurry_apply_pair] at h39
  have ht8' := take_terms ht8
  have hs16' := take_store hs16
  subst t8 hs16'
  rw [vec_clone_ok (fun _ => rfl) recps] at hv1
  have hv1' := Result.ok_injective hv1
  subst hv1'
  unfold check.Checker.into_parts nbe.Engine.into_parts at hip4
  obtain ⟨ht9, hs20⟩ := Prod.mk.inj (Result.ok_injective hip4)
  subst ht9 hs20
  cases generated with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h39)).1
  | Ok val3 =>
  try simp only at h39
  obtain ⟨rdep, -, h40⟩ := bind_eq_ok h39
  cases rdep with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h40)).1
  | Ok u3 =>
  try simp only at h40
  obtain ⟨v2, hwr, h41⟩ := bind_eq_ok h40
  obtain ⟨⟨r3, input3⟩, hdcl, h42⟩ := bind_eq_ok h41
  try simp only [Aeneas.Std.uncurry_apply_pair] at h42
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h42)).1
  | Ok u4 =>
  cases u4
  try simp only at h42
  obtain ⟨⟨r4, input4⟩, hcr, h43⟩ := bind_eq_ok h42
  try simp only [Aeneas.Std.uncurry_apply_pair] at h43
  cases r4 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h43)).1
  | Ok u5 =>
  cases u5
  try simp only at h43
  obtain ⟨input5, hir, h44⟩ := bind_eq_ok h43
  have hfin := Result.ok_injective h44
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hfin
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := hfin
  -- phase 1
  obtain ⟨G1, Δ1, ul, ds, hinv1, ho1, hX1, hev1, hctx1, hkn1, hm1, hpar1, huns1, hpart1, hxN1, hxL1, hrl, hlv, hlvC, hall,
    hallC, hgI1, ⟨pqs, hrun, hTP⟩, hplen, hrecF, hinp1, hn1, hmap1, hkeys1, hint1, hres1, hils, hcs, hds, hsub1, hE1⟩ :=
    generate_phase1 hF hokI hlwI hinstI hEI hKI hWI hstI hNR htys hctys hfs hi0 hpl hws
      hfd hrec hdci
  have hit1 : input1.t = ck1.en.t := by rw [hinp1]
  have hic1 : input1.checks = ck1.en.s := by rw [hinp1]
  rw [hit1, hic1] at hc2
  have hknI1 : nbe.Known.new input1.env synthetic.Context.LIVE = ok ck1.en.known := by
    rw [known_new_name_map hmap1, hKI, hkn1]
  -- phase 2
  obtain ⟨G3, Δ3, hinv3, ho3, hX3, hev3, hctx3, hk3, hm3, hpar3, huns3, hpart3, hxN3, hxL3, hloc3, hcerts, hinp2,
    hn2, hmap2, hkeys2, hint2, hsub2, hE2⟩ :=
    generate_phase2 hF hinv1 ho1 hE1 hsub1 (by rw [hn1, hev1]) (by rw [hmap1, hev1]) (by rw [hkeys1, hev1])
      hknI1 hauth hctx1 hNR hc2 hsafe
      (fun c hc => Nat.lt_of_lt_of_le (hctys c hc)
        (arenaLen_le_of_extends hokI.terms.nodesWF ho1.store.terms.nodesWF hxN1)) hrl
      (by rw [vec_deref_val]; exact hrun) hcc hdc
      (fun c hc => by
        obtain ⟨⟨⟨raw, hr, h0⟩, h2, h3⟩, h4⟩ := hcfs c hc
        exact ⟨⟨⟨raw, hr.mono hxN1, h0⟩, fun text hc' ht => h2 text (by rw [← hn1]; exact hc') ht,
          by rw [hn1]; exact h3⟩, h4⟩)
  have hX13 := hX1.trans hX3
  have hxN13 := hxN1.trans hxN3
  have hit2 : input2.t = ck3.en.t := by rw [hinp2]
  have hic2 : input2.checks = ck3.en.s := by rw [hinp2]
  rw [hit2, hic2] at hc4
  have hknI2 : nbe.Known.new input2.env synthetic.Context.LIVE = ok ck3.en.known := by
    rw [known_new_name_map hmap2, hk3]; exact hknI1
  have hk3' : ck3.en.known = kn := by rw [hk3, hkn1]
  -- phase 3
  obtain ⟨G5, Δ5, hinv5, ho5, hX5, hev5, hctx5, hk5, hm5, hpar5, huns5, hpart5, hxN5, hxL5, hb⟩ :=
    generate_phase3 hF hinv3 ho3 hE2 hsub2 (by rw [hn2, hev3]) (by rw [hmap2, hev3]) (by rw [hkeys2, hev3]) hknI2
      hauth hctx3 hNR hc4 heo
      (fun c hc => Nat.lt_of_lt_of_le (hctys c hc)
        (arenaLen_le_of_extends hokI.terms.nodesWF ho3.store.terms.nodesWF hxN13))
      (by rw [vec_deref_val]; exact hrun.1.imp fun _ _ hv => hv.grow hxN3 hloc3)
  rw [vec_deref_val] at hb
  have hX15 := hX13.trans hX5
  have hxN15 := hxN13.trans hxN5
  have hk5' : ck5.en.known = kn := by rw [hk5, hk3']
  have hE5 : EnvOK ck5.en.t input2.env synthetic.Context.LIVE
      (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i1.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)) := by
    have := ho5.env; rw [hev5, hctx5] at this; exact this
  -- the eliminator universe
  have hnt2 : NameTablesOK input2.env := (hntI.congr hn1 hmap1 hkeys1 hint1).congr hn2 hmap2 hkeys2 hint2
  have hbranch : StoreOK t7.u.levels t7.scope ∧ LevelArenaWF t7.u.levels ∧ InstOK t7 ∧ t7.scope = ck5.en.t.scope ∧
      t7.instance_params = ck5.en.t.instance_params ∧ ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
      EnvOK t7 e synthetic.Context.LIVE
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i1.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)) ∧
      ArenaExtends input2.env.names e.names ∧
      nbe.Known.new e synthetic.Context.LIVE = nbe.Known.new input2.env synthetic.Context.LIVE ∧ NameTablesOK e ∧
      (∀ n, NativeMatch ck5.en.t ck5.en.env ck5.en.context n →
        NativeMatch t7 e synthetic.Context.LIVE n) ∧
      (val2 = true → elim = 0#u32 ∧ recps = i1.d.params) ∧
      (val2 = false → ∃ n, arenaCell t7.u.levels elim.val = some (level_ast.Univ.Param n) ∧
        recps.val = n :: i1.d.params.val ∧ n ∉ i1.d.params.val) ∧
      (val2 = true → e = input2.env ∧ t7 = ck5.en.t) ∧
      (val2 = false → ∃ n, inductive.fresh_universe input2.env (alloc.vec.Vec.deref i1.d.params) = ok (n, e) ∧
        term.Terms.level ck5.en.t (level_ast.Univ.Param n) = ok (elim, t7)) := by
    cases val2 with
    | true =>
      simp only [↓reduceIte] at hbr
      have hb1 := Result.ok_injective hbr
      simp only [Prod.mk.injEq] at hb1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hb1
      exact ⟨ho5.store, ho5.levels, ho5.inst, rfl, rfl, ArenaExtends.refl _, hE5, ArenaExtends.refl _, rfl, hnt2,
        fun n ha => by rw [hev5, hctx5] at ha; exact ha, fun _ => ⟨rfl, rfl⟩, (fun hf => by cases hf),
        fun _ => ⟨rfl, rfl⟩, fun hf => by cases hf⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr
      obtain ⟨⟨n, e1⟩, hfu', hb1⟩ := bind_eq_ok hbr
      try simp only [Aeneas.Std.uncurry_apply_pair] at hb1
      obtain ⟨recps1, hins, hb2⟩ := bind_eq_ok hb1
      obtain ⟨⟨elim1, t10⟩, hlev, hb3⟩ := bind_eq_ok hb2
      try simp only [Aeneas.Std.uncurry_apply_pair] at hb3
      have hb4 := Result.ok_injective hb3
      simp only [Prod.mk.injEq] at hb4
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hb4
      obtain ⟨hok', hlw', hinst', hsc, hxL, hcell, hE', hnm⟩ :=
        elim_universe_ok ho5.store ho5.levels ho5.inst hE5 hfu' hlev
      obtain ⟨hknE, hnps, hntE, hauthF⟩ := fresh_universe_ok hauth hnt2 hfu'
      refine ⟨hok', hlw', hinst', hsc, (by rw [(terms_level_ok ho5.store ho5.levels ho5.inst hlev).1]), hxL, hE',
        hnm, hknE, hntE,
        fun m ha => hauthF ck5.en.t _ _ _ m ho5.store ho5.levels hE5 hE' (by rw [hsc]; exact ArenaExtends.refl _) hxL
          (fun _ _ h => h) (by rw [← hev5, ← hctx5]; exact ha), (fun ht => by cases ht),
        fun _ => ⟨n, hcell, vec_insert_zero hins, by rw [vec_deref_val] at hnps; exact hnps⟩,
        (fun ht => by cases ht), fun _ => ⟨n, hfu', hlev⟩⟩
  obtain ⟨hok7, hlw7, hinst7, hsc7, hip7, hxL7, hE7, hnm7, hknE, hntE, hauth7, hbt, hbf, hbte, hbfe⟩ := hbranch
  refine ⟨i1, ck1, G1, Δ1, ul, params, pqs, names, levels, ds, ck3, G3, Δ3, shapes, ck5, G5, Δ5, val2, t7, hi0,
    hinv1, hX1, ho1.env, ⟨hev1, by rw [hev3, hmap1]⟩, hpar1, huns1, hpart1, hrl, hlv, hlvC, hall, hallC, hgI1, hrun, hplen, hrecF, hcs, hds, hils,
    ⟨hinv3, ho3, hctx3, hk3, by rw [hev3, hn1, hev1], hloc3⟩, hX3, ho3.levels, hxN3, hxL3, hpar3, huns3, hpart3,
    hcerts.imp fun _ _ ⟨ck0, he, hc, hcert⟩ => ⟨ck0, by rw [he, hev3], hc, hcert⟩,
    hinv5, hX5, ho5.levels, hxN5, hxL5, hpar5, huns5, hpart5, hb, hsc7, hip7, hxL7, hnv,
    ⟨_, _, input1, _, input2, _, hpl, hws, hfd, hrec, hdci, by rw [hit1, hic1]; exact hc2, hcc, hdc, by rw [hit2, hic2]; exact hc4, heo⟩,
    ?_⟩
  -- phase 4
  obtain ⟨G7, Δ7, hinv7, ho7, hX7, -, ht7, hev7, hctx7, -, -, hm7, hp7, -, -⟩ :=
    generate_phase4 hinv5 ho5 hNR hok7 hlw7 hinst7 hE7
      (by rw [hsc7]; exact ArenaExtends.refl _) hxL7 (by rw [hev5]; exact hnm7)
      (by rw [hknE, hk5]; exact hknI2) hauth7 hws7
  have hN57 : ArenaExtends ck5.en.t.scope.nodes ck7.en.t.scope.nodes := by
    rw [ht7, hsc7]; exact ArenaExtends.refl _
  have htys7 : ∀ i ∈ inds.val, i.d.ty.val < arenaLen ck7.en.t.scope.nodes := fun i hi =>
    Nat.lt_of_lt_of_le (htys i hi)
      (arenaLen_le_of_extends hokI.terms.nodesWF ho7.store.terms.nodesWF (hxN15.trans hN57))
  obtain ⟨crs, hcrs, hcrsc⟩ := ctorRaw_of_certs
    (Q := fun ck0 : check.Checker => ck0.en.env = input1.env ∧ ck0.en.context = synthetic.Context.LIVE)
    (pqs := pqs) (by rw [vec_deref_val]; exact hrun.1.imp fun _ _ hv => hv.grow hxN3 hloc3) hTP
    (hcerts.imp fun _ _ ⟨ck0, he, hc, hcert⟩ => ⟨ck0, ⟨he, hc⟩, hcert⟩) (fun c hc => by
    obtain ⟨⟨⟨raw, hr, h0⟩, -, -⟩, -⟩ := hcfs c hc
    exact ⟨raw, hr.mono hxN13, freeBound_eq_zero_iff.mp h0⟩)
  have hcrs7 : List.Forall₂ (CtorRaw ck7.en.t.scope.nodes) (ctors.val.zip shapes.val) crs :=
    hcrs.imp fun _ _ hc => hc.mono (hxN5.trans hN57)
  have hlen : ctors.val.length = shapes.val.length := hcerts.length_eq
  have hcls7 : ∀ i ∈ inds.val, RawScoped ck7.en.t.scope.nodes i.d.ty (fun _ => False) := fun i hi =>
    RawScoped.of_closed (hfs i hi).1 (hxN15.trans hN57)
  obtain ⟨G8, self, _, _, _, _, _, _, _, _, _, _, _, hq8, -, -, -, hsn, -, -, -, -, -, -, -, -, hcertsM, hIs, -, -, -,
    hMiv, hMivLen, -, hcertsMin, hR, -, hdo, hTPR⟩ :=
    recursor_declarations_ok hF hrd hinv7 ho7 hm7 htys7 (by rw [vec_deref_val]; exact hcrs7)
      (by rw [vec_deref_val]; exact hlen) hrlen hcls7 (by rw [with_safety_gadgets hws7]; exact gadgetsInv_none)
  refine ⟨ck7, G7, Δ7, ck8, recps, k, elim, hinv7, ho7, hm7, hX7, ht7,
    ⟨e, hev7, hws7, fun hb => ⟨by rw [(hbte hb).1, hev5], (hbte hb).2⟩,
      fun hb => by obtain ⟨n, h1, h2⟩ := hbfe hb; exact ⟨n, by rw [hev5]; exact h1, h2⟩⟩, hp7, htys7, hcls7, ⟨crs, hcrs7⟩, hlen, hrd, hkeq,
    hbt, fun hf => by rw [ht7]; exact hbf hf, ?_⟩
  -- the generated rows are closed
  have hcl := recursor_rows_closed hTPR hcertsM hIs hMiv hcertsMin hR
      (by rw [← hcrs7.length_eq, hMiv.length_eq, hMivLen, List.length_zip, ← hlen, Nat.min_self])
    (by rw [hMiv.length_eq, hMivLen]) (fun cr hcr => hcrsc cr hcr) hdo
  -- phase 5
  have hIE : ArenaExtends inp.env.names e.names := by
    have : input2.env.names = inp.env.names := by rw [hn2, hn1]
    rw [← this]; exact hnm7
  have hE9 : EnvOK ck8.en.t e synthetic.Context.LIVE
      (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i1.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)) := by
    have := hq8.outer.env; rw [hq8.env, hev7, hq8.context, hctx7] at this; exact this
  have hrows : ∀ d ∈ (alloc.vec.Vec.deref val3).val, RowOK ck8.en.t e d := by
    rw [vec_deref_val]
    refine declOut_rowOK hdo hcl (fun n hn => ?_) (fun i n ind hni hind text hc ht => ?_)
    · rw [hsn] at hn
      exact Nat.lt_of_lt_of_le (hrn n hn) (arenaLen_le_of_extends hEI.namesWF hE7.namesWF hIE)
    · rw [hsn] at hni
      obtain ⟨x, hx⟩ := arenaCell_of_lt hEI.namesWF (hrn n (List.mem_of_getElem? hni))
      obtain rfl := Option.some.inj (hc.symm.trans (hIE _ _ hx))
      exact hrsv i n ind hni hind text hx ht
  obtain ⟨hokO, hlwO, hinstO, hxNO, hxLO, hnO, hmO, hkO, hiO, hstO, hpresO, hEO, hfrO⟩ :=
    generate_phase5 hccr hq8.outer.store hq8.outer.levels hq8.outer.inst hE9 hrows hwr hdcl hcr hir
  rw [vec_deref_val] at hEO
  have hN58 : ArenaExtends ck5.en.t.scope.nodes ck8.en.t.scope.nodes := by
    have := hq8.xN; rw [ht7, hsc7] at this; exact this
  have hL58 : ArenaExtends ck5.en.t.u.levels ck8.en.t.u.levels := by
    have := hq8.xL; rw [ht7] at this; exact hxL7.trans this
  exact ⟨hokO, hlwO, hinstO,
    Nat.lt_of_lt_of_le hres1 (arenaLen_le_of_extends ho1.levels.mem hlwO.mem
      (((hxL3.trans hxL5).trans hL58).trans hxLO)),
    (hxN15.trans hN58).trans hxNO,
    (((hxL1.trans hxL3).trans hxL5).trans hL58).trans hxLO,
    hN58.trans hxNO, hL58.trans hxLO, hxNO, hxLO, hq8.xL, by rw [hnO]; exact hIE, hntE.congr hnO hmO hkO hiO, hstO,
    fun d hd => (hrows d (by rw [vec_deref_val]; exact hd)).mono hxNO hq8.outer.levels.mem hlwO.mem hxLO hnO,
    fun n d0 hd0 => by rw [vec_deref_val] at hpresO; exact hpresO n d0 (hsub2 n d0 (hsub1 n d0 hd0)), hEO,
    by rw [hfrO, hinp2, hinp1]⟩

#print axioms generate_inner_ok
#print axioms ctorRaw_of_certs
#print axioms elim_universe_ok
#print axioms known_new_name_map

end Layered.Check
