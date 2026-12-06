import Layered.Check.NameScoping
import Layered.Check.Positive

/-!
# Type Formers of an Inductive Block (`inductive.rs`: `check_type_formers`)

`check_type_formers` infers each type former's type, reduces it and walks its telescope
(`type_former_telescope`): the first family binds the block's parameters as fresh checked locals, the
others reuse them, and indices bind fresh locals. The walk's end reduces to a sort (`ensure_sort`)
whose level all families share. Every step moves the engine invariant forward in the world of the
checker's engine (`QuotePost`), and the certificates (`TeleSteps`, `FormerCert`) hold in the final
world.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

/-- Handles of checker locals in the order they were opened: `Free` nodes of recorded locals whose
indices strictly increase. -/
def OpenedRun (nodes : verified_arena.Arena expr_ast.Node) (locals : alloc.vec.Vec (U32 × Option U32))
    (vs : List U32) (qs : List (U32 × RawTerm)) : Prop :=
  List.Forall₂ (VarOK nodes locals) vs qs ∧ qs.Pairwise (fun a b => a.1.val < b.1.val)

theorem VarOK.lt_len {nodes : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q : U32 × RawTerm} (h : VarOK nodes locals v q) : q.1.val < locals.val.length := by
  obtain ⟨_, _, _, hl, _⟩ := h
  exact (List.getElem?_eq_some_iff.mp hl).1

theorem VarOK.grow {a b : verified_arena.Arena expr_ast.Node} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q : U32 × RawTerm} (h : VarOK a locals v q) (hx : ArenaExtends a b)
    (hl : ∃ added, locals'.val = locals.val ++ added) : VarOK b locals' v q := by
  obtain ⟨added, hl⟩ := hl
  have hlt := h.lt_len
  obtain ⟨ty, val, hc, hloc, hr⟩ := h
  exact ⟨ty, val, hx _ _ hc, by rw [hl, List.getElem?_append_left hlt]; exact hloc, hr.mono hx⟩

theorem VarOK.functional {nodes : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q q' : U32 × RawTerm} (h1 : VarOK nodes locals v q) (h2 : VarOK nodes locals v q') : q = q' := by
  obtain ⟨ty, val, hc, hl, hr⟩ := h1
  obtain ⟨ty', val', hc', hl', hr'⟩ := h2
  have h1' : q.1 = q'.1 := by rw [hc] at hc'; simpa using hc'
  rw [h1', hl'] at hl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  exact Prod.ext h1' (RawTermDenotes.functional hr hr')

theorem forall₂_varOK_functional {N : verified_arena.Arena expr_ast.Node} {L : alloc.vec.Vec (U32 × Option U32)} :
    ∀ {vs : List U32} {q1 q2 : List (U32 × RawTerm)}, List.Forall₂ (VarOK N L) vs q1 →
      List.Forall₂ (VarOK N L) vs q2 → q1 = q2
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 t1, .cons h2 t2 => by rw [VarOK.functional h1 h2, forall₂_varOK_functional t1 t2]

theorem forall₂_take' {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β} (n : Nat), List.Forall₂ R l1 l2 → List.Forall₂ R (l1.take n) (l2.take n)
  | _, _, 0, _ => by simp
  | _, _, _ + 1, .nil => by simp
  | _, _, n + 1, .cons h t => by simp only [List.take_succ_cons]; exact .cons h (forall₂_take' n t)

theorem forall₂_append' {α β : Type} {R : α → β → Prop} {l1 m1 : List α} {l2 m2 : List β}
    (h1 : List.Forall₂ R l1 l2) (h2 : List.Forall₂ R m1 m2) : List.Forall₂ R (l1 ++ m1) (l2 ++ m2) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

theorem OpenedRun.grow {a b : verified_arena.Arena expr_ast.Node} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} (h : OpenedRun a locals vs qs) (hx : ArenaExtends a b)
    (hl : ∃ added, locals'.val = locals.val ++ added) : OpenedRun b locals' vs qs :=
  ⟨h.1.imp (fun _ _ hv => hv.grow hx hl), h.2⟩

/-- The parameters `hs` still to be bound, in order: each is a local whose type and value mention only
the allowed locals `F`, the parameters before it and nothing at or after its own index, and avoid the
names `S`. -/
def ParamsAhead (nodes : verified_arena.Arena expr_ast.Node) (locals : alloc.vec.Vec (U32 × Option U32))
    (S : U32 → Bool) : (Nat → Prop) → List U32 → Prop
  | _, [] => True
  | F, h :: hs => ∃ q, VarOK nodes locals h q ∧
      (∀ ty val, locals.val[q.1.val]? = some (ty, val) →
        RawScoped nodes ty (fun i => F i ∧ i < q.1.val) ∧ RawNamed nodes ty S ∧
        ∀ e, val = some e → RawScoped nodes e (fun i => F i ∧ i < q.1.val) ∧ RawNamed nodes e S) ∧
      ParamsAhead nodes locals S (fun i => F i ∨ i = q.1.val) hs

theorem forall₂_mem_left_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {a : α}, a ∈ l1 → ∃ b ∈ l2, R a b
  | _, _, .nil, _, ha => by cases ha
  | _, _, .cons hr hrest, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hr'⟩ := forall₂_mem_left_mem hrest ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr'⟩

/-- A lookup in a list keeps its result in an extension of the list. -/
theorem getElem?_append_of_some {α : Type} {L added : List α} {k : Nat} {x : α} (h : L[k]? = some x) :
    (L ++ added)[k]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

/-- The locals of the handles `qs` carry no value. -/
def ValueFree (locals : alloc.vec.Vec (U32 × Option U32)) (qs : List (U32 × RawTerm)) : Prop :=
  ∀ q ∈ qs, ∀ ty val, locals.val[q.1.val]? = some (ty, val) → val = none

theorem ValueFree.grow {L L' : alloc.vec.Vec (U32 × Option U32)} {qs : List (U32 × RawTerm)}
    (h : ValueFree L qs) (hl : ∃ added, L'.val = L.val ++ added) (hlt : ∀ q ∈ qs, q.1.val < L.val.length) :
    ValueFree L' qs := fun q hq ty val hk => by
  obtain ⟨added, hadd⟩ := hl
  rw [hadd, List.getElem?_append_left (hlt q hq)] at hk
  exact h q hq ty val hk

/-- The locals bound by a telescope's binders carry no value when the handles' locals do. -/
theorem binders_valueFree {nodes : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {xs : List (U32 × U32)} {qs : List (U32 × RawTerm)}
    (hqs : List.Forall₂ (VarOK nodes locals) (xs.map (·.1)) qs) (hv : ValueFree locals qs) :
    ∀ k (hk : k < xs.length) xi, arenaCell nodes (xs[k]'hk).1.val = some (.Free xi) →
      ∀ ty val, locals.val[xi.val]? = some (ty, val) → val = none := by
  intro k hk xi hc ty val hl
  have hlen : (xs.map (·.1)).length = qs.length := hqs.length_eq
  have hkq : k < qs.length := by rw [← hlen]; simpa using hk
  obtain ⟨_, _, hc', -, -⟩ := hqs.get (i := k) (by simpa using hk) hkq
  simp only [List.get_eq_getElem, List.getElem_map] at hc'
  rw [hc] at hc'
  cases hc'
  exact hv _ (List.getElem_mem hkq) ty val hl

theorem ParamsAhead.grow {a b : verified_arena.Arena expr_ast.Node} {L L' : alloc.vec.Vec (U32 × Option U32)}
    {S : U32 → Bool} (hx : ArenaExtends a b) (hl : ∃ added, L'.val = L.val ++ added) :
    ∀ {F : Nat → Prop} {hs : List U32}, ParamsAhead a L S F hs → ParamsAhead b L' S F hs
  | _, [], _ => trivial
  | _, _ :: _, ⟨q, hv, hty, hrest⟩ => by
    obtain ⟨added, hadd⟩ := hl
    refine ⟨q, hv.grow hx ⟨added, hadd⟩, fun ty val hk => ?_, ParamsAhead.grow hx ⟨added, hadd⟩ hrest⟩
    rw [hadd, List.getElem?_append_left hv.lt_len] at hk
    obtain ⟨h1, h2, h3⟩ := hty ty val hk
    exact ⟨h1.mono hx fun _ h => h, h2.mono hx, fun e he => ⟨((h3 e he).1).mono hx fun _ h => h, (h3 e he).2.mono hx⟩⟩

theorem ParamsAhead.mono {nodes : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {S : U32 → Bool} : ∀ {F F' : Nat → Prop} {hs : List U32}, (∀ i, F i → F' i) →
      ParamsAhead nodes locals S F hs → ParamsAhead nodes locals S F' hs
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, hF, ⟨q, hv, hty, hrest⟩ =>
    ⟨q, hv, fun ty val hk => by
      obtain ⟨h1, h2, h3⟩ := hty ty val hk
      have hm : ∀ i, (_ ∧ i < q.1.val) → _ ∧ i < q.1.val := fun i hi => ⟨hF i hi.1, hi.2⟩
      exact ⟨h1.mono (ArenaExtends.refl _) hm, h2, fun e he =>
        ⟨(h3 e he).1.mono (ArenaExtends.refl _) hm, (h3 e he).2⟩⟩,
      ParamsAhead.mono (fun i hi => hi.imp (hF i) id) hrest⟩

/-- Parameters opened in order, whose locals are scoped and avoid `S` as binders of a telescope, are
bound in order. -/
theorem ParamsAhead.of_locals {nodes : verified_arena.Arena expr_ast.Node}
    {locals : alloc.vec.Vec (U32 × Option U32)} {S : U32 → Bool} :
    ∀ (pre : List (U32 × RawTerm)) {ps : List U32} {qs rest : List (U32 × RawTerm)},
      List.Forall₂ (VarOK nodes locals) ps qs → (pre ++ qs ++ rest).Pairwise (fun a b => a.1.val < b.1.val) →
      LocalsScoped nodes locals.val (addQs (fun _ => False) (pre ++ qs ++ rest)) →
      LocalsNamed nodes locals.val S (addQs (fun _ => False) (pre ++ qs ++ rest)) →
      ParamsAhead nodes locals S (addQs (fun _ => False) pre) ps
  | _, [], [], _, .nil, _, _, _ => trivial
  | pre, _ :: _, q :: qs, rest, .cons hv hrest, hpw, hL, hN => by
    have hpw' : (pre ++ (q :: (qs ++ rest))).Pairwise (fun a b => a.1.val < b.1.val) := by simpa using hpw
    have hafter : ∀ r ∈ q :: (qs ++ rest), q.1.val ≤ r.1.val := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_append.mp hpw').2.1).1 r hr)
    have hin : addQs (fun _ => False) (pre ++ q :: qs ++ rest) q.1.val := .inr ⟨q, by simp, rfl⟩
    refine ⟨q, hv, fun ty val hk => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hL q.1.val ty val hk hin
      obtain ⟨n1, n2⟩ := hN q.1.val ty val hk hin
      have hm : ∀ i, (addQs (fun _ => False) (pre ++ q :: qs ++ rest) i ∧ i < q.1.val) →
          addQs (fun _ => False) pre i ∧ i < q.1.val := fun i ⟨hi, hlt⟩ => by
        refine ⟨?_, hlt⟩
        rcases hi with hi | ⟨r, hr, rfl⟩
        · exact hi.elim
        · have hr' : r ∈ pre ++ (q :: (qs ++ rest)) := by simpa using hr
          rcases List.mem_append.mp hr' with hr' | hr'
          · exact .inr ⟨r, hr', rfl⟩
          · exact absurd (hafter r hr') (by omega)
      exact ⟨h1.mono (ArenaExtends.refl _) hm, n1, fun e he => ⟨(h2 e he).mono (ArenaExtends.refl _) hm, n2 e he⟩⟩
    · have heq : pre ++ [q] ++ qs ++ rest = pre ++ q :: qs ++ rest := by simp
      refine ParamsAhead.mono (fun i hi => ?_)
        (ParamsAhead.of_locals (pre ++ [q]) hrest (by rw [heq]; exact hpw) (by rw [heq]; exact hL)
          (by rw [heq]; exact hN))
      rcases hi with hi | ⟨r, hr, rfl⟩
      · exact hi.elim
      · rcases List.mem_append.mp hr with hr | hr
        · exact .inl (.inr ⟨r, hr, rfl⟩)
        · rw [List.mem_singleton.mp hr]; exact .inr rfl

theorem OpenedRun.push {a : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} {v : U32} {q : U32 × RawTerm} (h : OpenedRun a locals vs qs)
    (hv : VarOK a locals v q) (hgt : ∀ p ∈ qs, p.1.val < q.1.val) :
    OpenedRun a locals (vs ++ [v]) (qs ++ [q]) :=
  ⟨forall₂_append' h.1 (.cons hv .nil), List.pairwise_append.mpr ⟨h.2, by simp, fun p hp b hb => by
    simp only [List.mem_singleton] at hb
    subst hb
    exact hgt p hp⟩⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {b : β} (hb : b ∈ l2) : ∃ a, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, hr⟩
    · exact ih hb

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} (ha : a ∈ l1) : ∃ b, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, hr⟩
    · exact ih ha

/-- Every handle of an opened run is a node of the arena. -/
theorem OpenedRun.lt_arena {nodes : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} (h : OpenedRun nodes locals vs qs) (hw : InMemoryArenaWF nodes) :
    ∀ v ∈ vs, v.val < arenaLen nodes := fun v hv => by
  obtain ⟨q, hq⟩ := forall₂_mem_left h.1 hv
  obtain ⟨_, _, hc, _, _⟩ := hq
  exact arenaCell_some_lt hw hc

include hF in
/-- `Checker::ensure_sort` (`check.rs:340-351`): the weak head normal form of `e` is a sort node, and
either `e` itself or a certified reduct of it. -/
theorem ensure_sort_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < arenaLen ck.en.t.scope.nodes) (h : check.Checker.ensure_sort ck e = ok (.Ok l, ck')) :
    ∃ G' w, QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      arenaCell ck'.en.t.scope.nodes w.val = some (.«Sort» l) ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) ∧
      w.val < arenaLen ck'.en.t.scope.nodes ∧
      ∀ W T S F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w := by
  unfold check.Checker.ensure_sort at h
  obtain ⟨⟨r0, ck1⟩, hw, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective h)).1
    cases this
  | Ok w =>
    obtain ⟨G1, hq, hck, hlt, hc, hclw⟩ := checker_whnf_ok hF hinv ho he hw
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    simp only [lift] at hi
    cases Result.ok_injective hi
    have hcell := arena_index_cell hq.outer.store.terms.nodesWF hn
    rw [cast_usize_val] at hcell
    cases n with
    | «Sort» l0 =>
      obtain ⟨hl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hl
      exact ⟨G1, w, hq, hck, hcell, hc, hlt, hclw⟩
    | _ =>
      all_goals
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := (Prod.mk.inj (Result.ok_injective h)).1
        cases this

include hF in
/-- `Checker::local` (`check.rs`): appending a checker local writes its free variable; the engine
invariant moves to the world of the written engine. -/
theorem checker_local_inv {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty r : U32}
    {val binder : Option U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (h : check.Checker.local ck ty val binder = ok (r, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧ ck'.en.locals.val = ck.en.locals.val ++ [(ty, val)] ∧
      ArenaExtends ck.en.t.scope.nodes ck'.en.t.scope.nodes ∧ ScopeOnly ck.en.t ck'.en.t ∧
      arenaCell ck'.en.t.scope.nodes r.val = some (.Free x) ∧
      ck' = { ck with en := { ck.en with t := ck'.en.t, locals := ck'.en.locals, local_binders := ck'.en.local_binders } } ∧
      Inv (engineWorld ck'.en) G Δ ck'.en ∧ OuterOK rows ck'.en ∧ ck'.en.«meta».val = [] := by
  have hsc := checker_local_scope h
  obtain ⟨x, t', lv, lb, rfl, hx, hlv, hst, hxt, hu, hcell⟩ := checker_local_ok ho.store h
  obtain ⟨hinv', ho', -⟩ := hinv.term_step hF ho hlv hst (by rw [hu]; exact ho.levels)
    (ho.inst.scope_grow hsc hxt) hxt (by rw [hu]; exact ArenaExtends.refl _)
    (fun k y hk => by
      change ck.en.«meta».val[k]? = some y at hk
      rw [hmeta] at hk
      simp at hk)
  exact ⟨x, hx, hlv, hxt, hsc, hcell, rfl, hinv', ho', hmeta⟩

/-- `Terms::max` (`term.rs`) interns the maximum of two levels. -/
theorem terms_max_ok {t t' : term.Terms} {a b i : U32} {u v : Lvl} (hw : LevelArenaWF t.u.levels)
    (ha : LvlEval (arenaCell t.u.levels) a u) (hb : LvlEval (arenaCell t.u.levels) b v)
    (h : term.Terms.max t a b = ok (i, t')) :
    t' = { t with u := t'.u } ∧ LevelArenaWF t'.u.levels ∧ ArenaExtends t.u.levels t'.u.levels ∧
      LvlEval (arenaCell t'.u.levels) i (u.max v) := by
  unfold term.Terms.max at h
  obtain ⟨⟨i0, u0⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold term.Universes.max at hu
  obtain ⟨⟨o, a1, mp⟩, hmm, hu⟩ := bind_eq_ok hu
  obtain ⟨i1, hexp, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  cases o with
  | none => simp [core.option.Option.expect] at hexp
  | some idx =>
    simp only [core.option.Option.expect] at hexp
    cases Result.ok_injective hexp
    obtain ⟨hw', hx, he⟩ := make_max_lvlEval hw ha hb hmm
    exact ⟨rfl, hw', hx, he⟩

include hF in
/-- Interning levels only: the term scope is unchanged and the level arena only grows. -/
theorem _root_.Layered.Nbe.Physical.Inv.levels_step {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {t' : term.Terms} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hs : t'.scope = en.t.scope) (hw : LevelArenaWF t'.u.levels)
    (hx : ArenaExtends en.t.u.levels t'.u.levels) (hinst : InstOK t') :
    Inv (engineWorld { en with t := t' }) G Δ { en with t := t' } ∧ OuterOK rows { en with t := t' } ∧
      WorldExtends (engineWorld en) (engineWorld { en with t := t' }) := by
  have hok : StoreOK t'.u.levels t'.scope := by rw [hs]; exact ho.store.mono_levels hx hw.mem
  exact hinv.term_step hF ho (lv := en.locals) (lb := en.local_binders) (xs := []) (by simp) hok hw hinst
    (by rw [hs]; exact ArenaExtends.refl _) hx
    (fun k y hk => by rw [hs]; exact ho.metas k y hk)

include hF in
/-- `Checker::local` as a checker step. -/
theorem checker_local_post {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty r : U32}
    {val binder : Option U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (h : check.Checker.local ck ty val binder = ok (r, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧ ck'.en.locals.val = ck.en.locals.val ++ [(ty, val)] ∧
      arenaCell ck'.en.t.scope.nodes r.val = some (.Free x) ∧ ck'.gadgets = ck.gadgets ∧
      QuotePost rows G Δ ck.en ck'.en G ∧ ck'.en.«meta».val = [] := by
  have hsc := checker_local_scope h
  obtain ⟨x, t', lv, lb, rfl, hx, hlv, hst, hxt, hu, hcell⟩ := checker_local_ok ho.store h
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step hF ho hlv hst (by rw [hu]; exact ho.levels)
    (ho.inst.scope_grow hsc hxt) hxt (by rw [hu]; exact ArenaExtends.refl _)
    (fun k y hk => by
      change ck.en.«meta».val[k]? = some y at hk
      rw [hmeta] at hk
      simp at hk)
  exact ⟨x, hx, hlv, hcell, rfl, ⟨hinv', ho', .refl _, .refl _ _, hxt, by rw [hu]; exact ArenaExtends.refl _,
    rfl, rfl, rfl, ⟨_, hlv⟩, rfl, hX, rfl⟩, hmeta⟩

include hF in
/-- `Terms::subst` on the engine's terms as a checker step, while the checker has locals. -/
theorem subst_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {e v r : U32} {t' : term.Terms}
    {te tv : RawTerm} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hmeta : en.«meta».val = []) (_hloc : en.locals.val ≠ [])
    (he : RawTermDenotes (arenaCell en.t.scope.nodes) e te) (hv : RawTermDenotes (arenaCell en.t.scope.nodes) v tv)
    (h : term.Terms.subst en.t e v = ok (r, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧
      RawTermDenotes (arenaCell t'.scope.nodes) r (te.substOne tv 0) := by
  obtain ⟨hso, hok', hx, hr⟩ := terms_subst_ok ho.store he hv h
  have hu : t'.u = en.t.u := by rw [hso]
  have hsc : ScopeOnly en.t t' := hso
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step hF ho (lv := en.locals) (lb := en.local_binders) (xs := [])
    (by simp) hok' (by rw [hu]; exact ho.levels) (ho.inst.scope_grow hsc hx) hx (by rw [hu]; exact ArenaExtends.refl _)
    (fun k y hk => by
      change en.«meta».val[k]? = some y at hk
      rw [hmeta] at hk
      simp at hk)
  exact ⟨⟨hinv', ho', .refl _, .refl _ _, hx, by rw [hu]; exact ArenaExtends.refl _, rfl, rfl, rfl,
    ⟨[], by simp⟩, rfl, hX, rfl⟩, hr⟩

theorem WhnfCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {e w : U32} (h : WhnfCert W T Δ e w)
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T') : WhnfCert W' T' Δ e w := by
  obtain ⟨τe, ue, τw, uw, a, b, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨τe, ue, τw, uw, a, b, h1.mono hX hg, h2.mono hX hg, h3.mono hX hg, h4.mono hX hg, h5.mono hX hg,
    h6.mono hX hg, h7.mono hX hg⟩

/-- How a type former's telescope peels in the term store `nodes`: each step reads a Π node at the
current reduct, binds the local term `x` for its domain, and reduces the instantiated body to the
next reduct, which is either the body itself or a certified reduct of it. The walk ends at a reduct
that is not a Π node. -/
inductive TeleSteps (W : World) (T : LocalTable) (Δ : Ctx) (nodes : Nat → Option expr_ast.Node) :
    U32 → List (U32 × U32) → U32 → Prop
  | stop {e : U32} {n : expr_ast.Node} : nodes e.val = some n → (∀ a b, n ≠ .Pi a b) →
      TeleSteps W T Δ nodes e [] e
  | pi {e a b x e2 e3 ef : U32} {xs : List (U32 × U32)} {rb rx : RawTerm} :
      nodes e.val = some (.Pi a b) →
      RawTermDenotes nodes b rb → RawTermDenotes nodes x rx → RawTermDenotes nodes e2 (rb.substOne rx 0) →
      (e3 = e2 ∨ WhnfCert W T Δ e2 e3) →
      TeleSteps W T Δ nodes e3 xs ef → TeleSteps W T Δ nodes e ((x, a) :: xs) ef

theorem TeleSteps.last_cell {W : World} {T : LocalTable} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node}
    {e ef : U32} {xs : List (U32 × U32)} (h : TeleSteps W T Δ nodes e xs ef) :
    ∃ n, nodes ef.val = some n ∧ ∀ a b, n ≠ .Pi a b := by
  induction h with
  | stop hc hnp => exact ⟨_, hc, hnp⟩
  | pi _ _ _ _ _ _ ih => exact ih

/-- Clean telescope walk mirroring `TeleSteps`: every genuine `WhnfCert` step
`(e2, e3)` actually taken by the walk at depth `k` has its chosen reduct `e3` free-variable-closed
under the active binders `F ∪ {xi}` and its constant names in `K` (without constraining unrelated
convertible handles in the arena). -/
inductive TeleStepsClean (W : World) (T : LocalTable) (Δ : Ctx) (nodes : Nat → Option expr_ast.Node)
    (K : U32 → Prop) : (Nat → Prop) → U32 → List (U32 × U32) → U32 → Prop where
  | stop {F : Nat → Prop} {e : U32} {nd : expr_ast.Node}
      (hc : nodes e.val = some nd) (hnp : ∀ a b, nd ≠ .Pi a b) :
      TeleStepsClean W T Δ nodes K F e List.nil e
  | pi {F : Nat → Prop} {e a b x e2 e3 ef : U32} {xs : List (U32 × U32)} {rb rx : RawTerm}
      (hc : nodes e.val = some (.Pi a b))
      (hrb : RawTermDenotes nodes b rb) (hrx : RawTermDenotes nodes x rx)
      (he2 : RawTermDenotes nodes e2 (rb.substOne rx 0))
      (hstep : e3 = e2 ∨
        (WhnfCert W T Δ e2 e3 ∧
          (∀ i, CTermFrees W.node e3 i → F i ∨ ∃ xi : U32, nodes x.val = some (.Free xi) ∧ i = xi.val) ∧
          (∀ c, (CTermNames W.node e2 c ∨ CTermNames W.node e3 c) → K c)))
      (hrest : TeleStepsClean W T Δ nodes K
        (fun idx => F idx ∨ ∃ xi : U32, nodes x.val = some (.Free xi) ∧ idx = xi.val) e3 xs ef) :
      TeleStepsClean W T Δ nodes K F e ((x, a) :: xs) ef

/-- Every `TeleStepsClean` walk forgets to a `TypeFormers.TeleSteps` walk. -/
theorem TeleStepsClean.toTeleSteps {W : World} {T : LocalTable} {Δ : Ctx}
    {nodes : Nat → Option expr_ast.Node} {K : U32 → Prop}
    {F : Nat → Prop} {w ef : U32} {xs : List (U32 × U32)}
    (h : TeleStepsClean W T Δ nodes K F w xs ef) :
    TeleSteps W T Δ nodes w xs ef := by
  induction h with
  | stop hc hnp => exact .stop hc hnp
  | pi hc hrb hrx he2 hstep _ ih =>
    exact .pi hc hrb hrx he2 (hstep.imp id And.left) ih

theorem TeleStepsClean.start_cell {W : World} {T : LocalTable} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node}
    {K : U32 → Prop} {F : Nat → Prop} {e ef : U32} {xs : List (U32 × U32)}
    (h : TeleStepsClean W T Δ nodes K F e xs ef) : ∃ n, nodes e.val = some n := by
  cases h with
  | stop hc _ => exact ⟨_, hc⟩
  | pi hc _ _ _ _ _ => exact ⟨_, hc⟩

/-- A clean telescope walk stays clean as the world, the local table and the node arena grow over
decoding cells. -/
theorem TeleStepsClean.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {a b : verified_arena.Arena expr_ast.Node}
    {K : U32 → Prop} (hX : WorldExtends W W') (hg : LocalTable.Grows T T') (hx : ArenaExtends a b)
    (hn : ∀ e, W.node e = arenaCell a e.val) (hn' : ∀ e, W'.node e = arenaCell b e.val)
    (hwf : InMemoryArenaWF a) (hdec : ∀ e : U32, e.val < arenaLen a → ∃ raw, RawTermDenotes (arenaCell a) e raw) :
    ∀ {F : Nat → Prop} {e ef : U32} {xs : List (U32 × U32)},
      TeleStepsClean W T Δ (arenaCell a) K F e xs ef → TeleStepsClean W' T' Δ (arenaCell b) K F e xs ef := by
  have hxW : ∀ e n, W.node e = some n → W'.node e = some n := fun e n h => by
    rw [hn] at h; rw [hn']; exact hx _ _ h
  intro F e ef xs h
  induction h with
  | stop hc hnp => exact .stop (hx _ _ hc) hnp
  | @pi F e a' b' x e2 e3 ef xs rb rx hc hrb hrx he2 hstep hrest ih =>
    obtain ⟨n0, hc0⟩ : ∃ n, arenaCell a x.val = some n := by cases hrx <;> exact ⟨_, ‹_›⟩
    have hxe : ∀ xi, arenaCell b x.val = some (.Free xi) ↔ arenaCell a x.val = some (.Free xi) := fun xi => by
      rw [hx _ _ hc0, hc0]
    have hF : (fun idx => F idx ∨ ∃ xi : U32, arenaCell b x.val = some (.Free xi) ∧ idx = xi.val) =
        (fun idx => F idx ∨ ∃ xi : U32, arenaCell a x.val = some (.Free xi) ∧ idx = xi.val) :=
      funext fun idx => by simp only [hxe]
    refine .pi (hx _ _ hc) (hrb.mono hx) (hrx.mono hx) (he2.mono hx) ?_ (by rw [hF]; exact ih)
    rcases hstep with h | ⟨hw, hfr, hnm⟩
    · exact .inl h
    · obtain ⟨n3, hc3⟩ := hrest.start_cell
      obtain ⟨r3, hr3⟩ := hdec e3 (arenaCell_some_lt hwf hc3)
      refine .inr ⟨hw.mono hX hg, fun i hi => ?_, fun c hc' => ?_⟩
      · rcases hfr i (cTermFrees_back hxW hn hi hr3) with h | ⟨xi, hxi, he⟩
        · exact .inl h
        · exact .inr ⟨xi, (hxe xi).mpr hxi, he⟩
      · rcases hc' with hc' | hc'
        · exact hnm c (.inl (cTermNames_back hxW hn hc' he2))
        · exact hnm c (.inr (cTermNames_back hxW hn hc' hr3))

theorem usize_sub_val {a b c : Usize} (h : a - b = ok c) (hle : b.val ≤ a.val) : c.val = a.val - b.val := by
  have hsp := UScalar.sub_spec (x := a) (y := b) hle
  rw [h, WP.spec_ok] at hsp
  exact hsp.1

theorem TeleSteps.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx}
    {a b : verified_arena.Arena expr_ast.Node} {e ef : U32} {xs : List (U32 × U32)}
    (h : TeleSteps W T Δ (arenaCell a) e xs ef) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends a b) : TeleSteps W' T' Δ (arenaCell b) e xs ef := by
  induction h with
  | stop hc hnp => exact .stop (hn _ _ hc) hnp
  | pi hc hb hx he2 hw _ ih =>
    exact .pi (hn _ _ hc) (hb.mono hn) (hx.mono hn) (he2.mono hn) (hw.imp id (·.mono hX hg)) ih

/-- `Checker::annotation` (`check.rs`): the term `p` is a checker local's free variable, and the
annotation is that local's type. -/
theorem annotation_ok {ck : check.Checker} {p pt : U32} (hwf : InMemoryArenaWF ck.en.t.scope.nodes)
    (h : check.Checker.annotation ck p = ok pt) :
    ∃ (i : U32) (o : Option U32), arenaCell ck.en.t.scope.nodes p.val = some (.Free i) ∧
      ck.en.locals.val[i.val]? = some (pt, o) := by
  unfold check.Checker.annotation at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨⟨i2, o⟩, hidx, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Engine.impl.locals at hs
  cases Result.ok_injective hs
  simp only [lift] at hi1
  cases Result.ok_injective hi1
  have hl := slice_index_usize_eq hidx
  rw [cast_usize_val] at hl
  unfold check.Checker.free at hi
  obtain ⟨s', hs', hi⟩ := bind_eq_ok hi
  obtain ⟨j, hj, hi⟩ := bind_eq_ok hi
  obtain ⟨n, hn, hi⟩ := bind_eq_ok hi
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs'
  cases Result.ok_injective hs'
  simp only [lift] at hj
  cases Result.ok_injective hj
  have hcell := arena_index_cell hwf hn
  rw [cast_usize_val] at hcell
  cases n with
  | Free i3 =>
    cases Result.ok_injective hi
    exact ⟨i, o, hcell, by simpa [alloc.vec.Vec.deref] using hl⟩
  | _ => all_goals simp at hi

theorem rtd_cell {nodes : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm}
    (h : RawTermDenotes nodes e r) : ∃ n, nodes e.val = some n := by
  cases h <;> exact ⟨_, ‹_›⟩

theorem QuotePost.lvl {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G')
    {m : U32} {u : Lvl} (hm : LvlEval (arenaCell en.t.u.levels) m u) :
    LvlEval (arenaCell en'.t.u.levels) m u :=
  LvlEval.mono h.xL hm

/-- A constructor's parameter domain `d` converts with the type of the block's parameter `p`, a checker
local. -/
def ParamCert (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (d p : U32) : Prop :=
  ∃ (i pt : U32) (o : Option U32) (va vb : CVal), arenaCell en.t.scope.nodes p.val = some (.Free i) ∧
    en.locals.val[i.val]? = some (pt, o) ∧ Replays W T Δ (.eval CEnv.empty d va) ∧
    Replays W T Δ (.eval CEnv.empty pt vb) ∧ ConvReplays W T Δ va vb

theorem ParamCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine} {d p : U32}
    (h : ParamCert W T Δ en d p) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends en.t.scope.nodes en'.t.scope.nodes)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) : ParamCert W' T' Δ en' d p := by
  obtain ⟨added, hadd⟩ := hloc
  obtain ⟨i, pt, o, va, vb, hc, hl, hRa, hRb, hcv⟩ := h
  refine ⟨i, pt, o, va, vb, hn _ _ hc, ?_, hRa.mono hX hg, hRb.mono hX hg, hcv.mono hX hg⟩
  rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1]
  exact hl

/-- Two certified handles of the same node name the same local. -/
theorem VarOK.idx_eq {a b : verified_arena.Arena expr_ast.Node} {l l' : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q q' : U32 × RawTerm} (h : VarOK a l v q) (h' : VarOK b l' v q') (hx : ArenaExtends a b) :
    q.1 = q'.1 := by
  obtain ⟨_, _, hc, -, -⟩ := h
  obtain ⟨_, _, hc', -, -⟩ := h'
  have := hx _ _ hc
  rw [hc'] at this
  simpa using this.symm

/-- What a type former's telescope binds for the binder `xa = (x, a)` at position `k`: a checker local
`x`, which is the block's `k`-th parameter when `k < np`, either opened fresh at the domain `a`
stripped of gadget annotations or a parameter whose type converts with `a`. -/
def BinderFact (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (gs : Option inductive.Gadgets)
    (params : alloc.vec.Vec U32) (np k : Nat) (xa : U32 × U32) : Prop :=
  ∃ q, VarOK en.t.scope.nodes en.locals xa.1 q ∧ (k < np → params.val[k]? = some xa.1) ∧
    ((∃ ra g ty, gs = some g ∧ RawTermDenotes (arenaCell en.t.scope.nodes) xa.2 ra ∧
        Unannotates g.unary.val g.binary.val ra q.2 ∧ en.locals.val[q.1.val]? = some (ty, none)) ∨
      ParamCert W T Δ en xa.2 xa.1)

theorem BinderFact.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {params params' : alloc.vec.Vec U32} {np k : Nat} {xa : U32 × U32}
    (h : BinderFact W T Δ en gs params np k xa) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends en.t.scope.nodes en'.t.scope.nodes)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hp : params.val <+: params'.val)
    (hgs : ∀ g, gs = some g → gs' = some g) :
    BinderFact W' T' Δ en' gs' params' np k xa := by
  obtain ⟨q, hv, hk, hor⟩ := h
  refine ⟨q, hv.grow hn hloc, fun hlt => ?_, ?_⟩
  · obtain ⟨tl, htl⟩ := hp
    rw [← htl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp (hk hlt)).1]
    exact hk hlt
  · rcases hor with ⟨ra, g, ty, hgs0, hr, hu, hl⟩ | hpc
    · obtain ⟨added, hadd⟩ := hloc
      refine .inl ⟨ra, g, ty, hgs g hgs0, hr.mono hn, hu, ?_⟩
      rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1]
      exact hl
    · exact .inr (hpc.mono hX hg hn hloc)

/-- Which way a type former's binder `xa` at position `k` is bound: opened fresh at its domain stripped
of gadget annotations, except at a parameter position of a family other than the first, where it is the
first family's parameter, whose type converts with the domain. -/
def BinderPolarity (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (gs : Option inductive.Gadgets)
    (first : Bool) (np k : Nat) (xa : U32 × U32) : Prop :=
  ((first = true ∨ np ≤ k) → ∃ q, VarOK en.t.scope.nodes en.locals xa.1 q ∧ ∃ ra g ty, gs = some g ∧
      RawTermDenotes (arenaCell en.t.scope.nodes) xa.2 ra ∧ Unannotates g.unary.val g.binary.val ra q.2 ∧
      en.locals.val[q.1.val]? = some (ty, none)) ∧
    ((first = false ∧ k < np) → ParamCert W T Δ en xa.2 xa.1)

theorem BinderPolarity.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {first : Bool} {np k : Nat} {xa : U32 × U32}
    (h : BinderPolarity W T Δ en gs first np k xa) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends en.t.scope.nodes en'.t.scope.nodes)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hgs : ∀ g, gs = some g → gs' = some g) :
    BinderPolarity W' T' Δ en' gs' first np k xa := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hc => ?_, fun hc => (h2 hc).mono hX hg hn hloc⟩
  obtain ⟨q, hv, ra, g, ty, hgs0, hr, hu, hl⟩ := h1 hc
  obtain ⟨added, hadd⟩ := hloc
  refine ⟨q, hv.grow hn ⟨added, hadd⟩, ra, g, ty, hgs g hgs0, hr.mono hn, hu, ?_⟩
  rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1]
  exact hl

include hF in
/-- `inductive::type_former_telescope` loop (`inductive.rs:1417-1451`): an accepted walk peels Π
binders off the reduct of a type former, binding the parameters (fresh checked locals for the first
family, the first family's locals for the others) and the indices (fresh locals) and reducing each
instantiated body; it stops at a reduct that is not a Π node. -/
theorem former_tele_loop_ok :
    ∀ (ck : check.Checker) (ty : U32) (np : Usize) (first : Bool) (params : alloc.vec.Vec U32) (ty1 : U32)
      (count : Usize) (il : Option U32)
      (out : _root_.Sum (Usize × U32 × U32 × check.Checker × alloc.vec.Vec U32)
        ((core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker ×
          alloc.vec.Vec U32)),
      inductive.type_former_telescope_loop ck ty np first params ty1 count il = ok out →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        ck.en.«meta».val = [] → ty1.val < arenaLen ck.en.t.scope.nodes →
        ∀ pqs, OpenedRun ck.en.t.scope.nodes ck.en.locals params.val pqs →
        (first = false → ValueFree ck.en.locals pqs) →
        (first = true → count.val ≤ np.val → params.val.length = count.val) →
        (∀ m, il = some m → ∃ u, LvlEval (arenaCell ck.en.t.u.levels) m u) →
        GadgetsInv ck.en.t rows ck.gadgets →
        match out with
        | .inl (cnt, tyF, ilF, ckF, pF) => ∃ G' xs, QuotePost rows G Δ ck.en ckF.en G' ∧
            TeleSteps (engineWorld ckF.en) G'.locals Δ (arenaCell ckF.en.t.scope.nodes) ty1 xs tyF ∧
            cnt.val = count.val + xs.length ∧ (∃ u, LvlEval (arenaCell ckF.en.t.u.levels) ilF u) ∧
            (∃ pqs', OpenedRun ckF.en.t.scope.nodes ckF.en.locals pF.val pqs') ∧
            ((first = false ∨ np.val ≤ count.val) → pF = params) ∧
            (first = true → count.val ≤ np.val →
              pF.val.length = params.val.length + min (np.val - count.val) xs.length) ∧
            params.val <+: pF.val ∧
            GadgetsInv ckF.en.t rows ckF.gadgets ∧ (∀ g, ck.gadgets = some g → ckF.gadgets = some g) ∧
            (∀ k (hk : k < xs.length),
              BinderFact (engineWorld ckF.en) G'.locals Δ ckF.en ckF.gadgets pF np.val (count.val + k) (xs[k]'hk)) ∧
            (∀ k (hk : k < xs.length), BinderPolarity (engineWorld ckF.en) G'.locals Δ ckF.en ckF.gadgets first np.val
              (count.val + k) (xs[k]'hk)) ∧
            ∃ qs, List.Forall₂ (VarOK ckF.en.t.scope.nodes ckF.en.locals) (xs.map (·.1)) qs ∧
              (∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), np.val ≤ count.val + k' → k < k' →
                (qs[k]'hk).1.val < (qs[k']'hk').1.val) ∧
              (∀ k' (hk' : k' < qs.length), np.val ≤ count.val + k' →
                ck.en.locals.val.length ≤ (qs[k']'hk').1.val) ∧
              ValueFree ckF.en.locals qs ∧
              ∀ F S, (∀ i, F i → i < ck.en.locals.val.length) → LocalsScoped ck.en.t.scope.nodes ck.en.locals.val F →
                RawScoped ck.en.t.scope.nodes ty1 F → (first = false → params.val.length ≤ np.val) →
                (first = false → ParamsAhead ck.en.t.scope.nodes ck.en.locals S F (params.val.drop count.val)) →
                NamesFresh (engineWorld ck.en) S → LocalsNamed ck.en.t.scope.nodes ck.en.locals.val S F →
                RawNamed ck.en.t.scope.nodes ty1 S →
                TeleScoped F qs ∧ LocalsScoped ckF.en.t.scope.nodes ckF.en.locals.val (addQs F qs) ∧
                LocalsNamed ckF.en.t.scope.nodes ckF.en.locals.val S (addQs F qs) ∧
                RawScoped ckF.en.t.scope.nodes tyF (addQs F qs) ∧ RawNamed ckF.en.t.scope.nodes tyF S ∧
                TeleStepsClean (engineWorld ckF.en) G'.locals Δ (arenaCell ckF.en.t.scope.nodes) (fun c => S c = false)
                  F ty1 xs tyF
        | .inr q => ∃ e, q.1 = .Err e := by
  partial_induct inductive.type_former_telescope_loop
  intro loop ih ck ty np first params ty1 count il out h0 G Δ hinv ho hmeta hty1 pqs hparams hnone0 hlen0 hil hgI
  obtain ⟨s, hs, hA⟩ := bind_eq_ok h0
  obtain ⟨i, hi, hB⟩ := bind_eq_ok hA
  obtain ⟨n, hn, hC⟩ := bind_eq_ok hB
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift] at hi
  cases Result.ok_injective hi
  have hcell := arena_index_cell ho.store.terms.nodesWF hn
  rw [cast_usize_val] at hcell
  cases n with
  | Pi a b =>
    obtain ⟨rty, hrty⟩ := ho.decodes hty1
    obtain ⟨ra, rb, hrpi, hra, hrb⟩ := raw_inv hcell hrty
    obtain ⟨s1, hs1, hD⟩ := bind_eq_ok hC
    have hdom : ∀ (ck1 : check.Checker) (params1 : alloc.vec.Vec U32) (il1 : Option U32) (b1 x : U32),
        s1 = .inl (ck1, params1, il1, b1, x) →
        ∃ G1, QuotePost rows G Δ ck.en ck1.en G1 ∧ ck1.en.locals.val ≠ [] ∧ b1 = b ∧
          x.val < arenaLen ck1.en.t.scope.nodes ∧
          (∃ pqs1, OpenedRun ck1.en.t.scope.nodes ck1.en.locals params1.val pqs1) ∧
          ((first = false ∨ np.val ≤ count.val) → params1 = params) ∧
          (first = true → count.val < np.val → params1.val = params.val ++ [x]) ∧
          GadgetsInv ck1.en.t rows ck1.gadgets ∧ (∀ g, ck.gadgets = some g → ck1.gadgets = some g) ∧
          BinderFact (engineWorld ck1.en) G1.locals Δ ck1.en ck1.gadgets params1 np.val count.val (x, a) ∧
          BinderPolarity (engineWorld ck1.en) G1.locals Δ ck1.en ck1.gadgets first np.val count.val (x, a) ∧
          ((∃ q added tyl, VarOK ck1.en.t.scope.nodes ck1.en.locals x q ∧ (∀ i, FreeIn i q.2 → FreeIn i ra) ∧
              (∀ c, ConstIn c q.2 → ConstIn c ra) ∧
              ck1.en.locals.val = ck.en.locals.val ++ added ++ [(tyl, none)] ∧
              q.1.val = (ck.en.locals.val ++ added).length ∧
              RawTermDenotes (arenaCell ck1.en.t.scope.nodes) tyl q.2 ∧ (first = false → np.val ≤ count.val)) ∨
            (first = false ∧ count.val < np.val ∧ params.val[count.val]? = some x)) ∧
          (np.val ≤ count.val → ∀ q, VarOK ck1.en.t.scope.nodes ck1.en.locals x q →
            ck.en.locals.val.length ≤ q.1.val) ∧
          (∀ m, il1 = some m → ∃ u, LvlEval (arenaCell ck1.en.t.u.levels) m u) := by
      intro ck1 params1 il1 b1 x hs1eq
      rw [hs1eq] at hs1
      split at hs1
      · rename_i hcnt
        obtain ⟨s2, hs2, hE⟩ := bind_eq_ok hs1
        cases s2 with
        | inr p =>
          simp only [bind_ok] at hE
          cases Result.ok_injective hE
        | inl t' =>
          obtain ⟨ckA, paramsA, xA⟩ := t'
          obtain ⟨s3', hs3e, hE'⟩ := bind_eq_ok hE
          have hs3eq := (Result.ok_injective hs3e).symm
          subst hs3eq
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : ckA = ck1 ∧ paramsA = params1 ∧ il = il1 ∧ b = b1 ∧ xA = x := by
            have := Result.ok_injective hE'
            simp only [Sum.inl.injEq, Prod.mk.injEq] at this
            exact this
          split at hs2
          · rename_i hfst
            obtain ⟨⟨a1, ckg⟩, hun, hF1⟩ := bind_eq_ok hs2
            obtain ⟨⟨r, ck2⟩, hcl, hF2⟩ := bind_eq_ok hF1
            obtain ⟨g, rfl, hsome, hgOK, hunr⟩ :=
              unannotated_gadgets ho.env.table ho.store.terms.nodesWF ho.levels.mem hgI hun
            obtain ⟨ra1, hra1, hUn⟩ := hunr ra hra
            cases r with
            | Err _ =>
              cases Result.ok_injective hF2
            | Ok val =>
              obtain ⟨params', hpush, hF3⟩ := bind_eq_ok hF2
              obtain ⟨rfl, rfl, rfl⟩ : ck2 = ckA ∧ params' = paramsA ∧ val = xA := by
                have := Result.ok_injective hF3
                simp only [Sum.inl.injEq, Prod.mk.injEq] at this
                exact this
              obtain ⟨xi, hxi, hloc2, -, hx2, -, hcellv, -, -, -, hgad2, G1, hq, -⟩ :=
                checked_local_ok hF (ck := { ck with gadgets := some g }) hinv ho hmeta hcl
              have hpv := Layered.Nbe.vec_push hpush
              have hxi' : xi.val = ck.en.locals.val.length := hxi
              have hpl : params.val.length = count.val := hlen0 hfst (Nat.le_of_lt hcnt)
              refine ⟨G1, hq, by rw [hloc2]; simp, rfl, arenaCell_some_lt hq.outer.store.terms.nodesWF hcellv,
                ⟨pqs ++ [(xi, ra1)], ?_⟩, fun h => ?_, fun _ _ => hpv,
                by rw [hgad2]; exact hgOK.mono hq.xN hq.xL, fun g0 h0 => by rw [hgad2, hsome g0 h0],
                ⟨(xi, ra1), ⟨a1, none, hcellv, ?_, hra1.mono hx2⟩, fun _ => ?_,
                  .inl ⟨ra, g, a1, hgad2, hra.mono hx2, hUn, ?_⟩⟩,
                ⟨fun _ => ⟨(xi, ra1), ⟨a1, none, hcellv, (by rw [hloc2, hxi]; simp), hra1.mono hx2⟩, ra, g, a1, hgad2,
                  hra.mono hx2, hUn, (by rw [hloc2, hxi]; simp)⟩, fun h => absurd (hfst.symm.trans h.1) (by simp)⟩,
                .inl ⟨(xi, ra1), [], a1, ⟨a1, none, hcellv, by rw [hloc2, hxi]; simp, hra1.mono hx2⟩,
                  fun i hi => freeIn_unannotates hUn hi, fun c hc => constIn_unannotates hUn hc, by rw [hloc2]; simp,
                  by rw [hxi']; simp, hra1.mono hx2, fun h => by rw [hfst] at h; cases h⟩,
                fun h => absurd hcnt (Nat.not_lt.mpr h),
                fun m hm => ?_⟩
              · rw [hpv]
                refine (hparams.grow hq.xN hq.locals).push ⟨a1, none, hcellv, ?_, hra1.mono hx2⟩ ?_
                · rw [hloc2, hxi]
                  simp
                · intro p hp
                  obtain ⟨v, hv⟩ := forall₂_mem_right hparams.1 hp
                  have := hv.lt_len
                  change p.1.val < xi.val
                  omega
              · rcases h with h | h
                · rw [hfst] at h; cases h
                · exact absurd hcnt (Nat.not_lt.mpr h)
              · rw [hloc2, hxi]
                simp
              · rw [hpv, List.getElem?_append_right (by omega)]
                simp [hpl]
              · rw [hloc2, hxi]
                simp
              · obtain ⟨u, hu⟩ := hil m hm
                exact ⟨u, hq.lvl hu⟩
          · rename_i hfst
            obtain ⟨p, hp, hF1⟩ := bind_eq_ok hs2
            obtain ⟨pt, hpt, hF2⟩ := bind_eq_ok hF1
            obtain ⟨s3, hs3, hF3⟩ := bind_eq_ok hF2
            obtain ⟨s4, hs4, hF4⟩ := bind_eq_ok hF3
            cases s4 with
            | inl p1 =>
              cases Result.ok_injective hF4
            | inr t4 =>
              obtain ⟨ck2, params2, p2⟩ := t4
              obtain ⟨rfl, rfl, rfl⟩ : ck2 = ckA ∧ params2 = paramsA ∧ p2 = xA := by
                have := Result.ok_injective hF4
                simp only [Sum.inl.injEq, Prod.mk.injEq] at this
                exact this
              obtain ⟨li, lo, hcli, hli⟩ := annotation_ok ho.store.terms.nodesWF hpt
              have hpmem : p ∈ params.val := List.mem_of_getElem? (vec_index hp)
              cases s3 with
              | inr p1 =>
                cases Result.ok_injective hs4
              | inl ckB =>
                have hq0 : ∃ G0, QuotePost rows G Δ ck.en ckB.en G0 ∧ ckB.gadgets = ck.gadgets := by
                  split at hs3
                  · obtain ⟨⟨r, ckI⟩, hinf, hs3'⟩ := bind_eq_ok hs3
                    cases r with
                    | Err _ => cases Result.ok_injective hs3'
                    | Ok _ =>
                      cases Result.ok_injective hs3'
                      obtain ⟨G0, hq0, hckI, -⟩ := infer_sort_post hF hinv ho hinf
                      exact ⟨G0, hq0, (congrArg check.Checker.gadgets hckI).trans rfl⟩
                  · cases Result.ok_injective hs3
                    exact ⟨G, QuotePost.refl hinv ho, rfl⟩
                obtain ⟨G0, hq0, hgB⟩ := hq0
                obtain ⟨⟨r, ckC⟩, hdq, hG1⟩ := bind_eq_ok hs4
                obtain ⟨s5, hs5, hG2⟩ := bind_eq_ok hG1
                have hs5eq : s5 = .inr (ck2, params2, p2) := by
                  cases s5 <;> exact Result.ok_injective hG2
                subst hs5eq
                cases r with
                | Err _ =>
                  cases Result.ok_injective hs5
                | Ok bv =>
                  cases bv with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs5
                    obtain ⟨_, _, hs5'⟩ := bind_eq_ok hs5
                    cases Result.ok_injective hs5'
                  | true =>
                    simp only [↓reduceIte] at hs5
                    obtain ⟨rfl, rfl, rfl⟩ : ckC = ck2 ∧ params = params2 ∧ p = p2 := by
                      have := Result.ok_injective hs5
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
                      exact this
                    obtain ⟨G3, va, vb, hp3, hckC, hRa, hRb, hconv⟩ :=
                      checker_defeq_true (engineWorld ckB.en) hq0.inv hdq
                    have hgadA : ckC.gadgets = ck.gadgets := ((congrArg check.Checker.gadgets hckC).trans rfl).trans hgB
                    have hq03 := QuotePost.of_engine hq0.outer hp3
                    have hq3 := hq0.trans hq03
                    obtain ⟨qp, hqp⟩ := forall₂_mem_left hparams.1 hpmem
                    obtain ⟨added3, hadd3⟩ := hq3.locals
                    refine ⟨G3, hq3, ?_, rfl, hq3.lt ho (hparams.lt_arena ho.store.terms.nodesWF p hpmem),
                      ⟨pqs, hparams.grow hq3.xN hq3.locals⟩, fun _ => rfl, fun h _ => absurd h hfst,
                      by rw [hgadA]; exact hgI.mono hq3.xN hq3.xL, fun g0 h0 => by rw [hgadA]; exact h0,
                      ⟨qp, hqp.grow hq3.xN hq3.locals, fun _ => vec_index hp,
                        .inr ⟨li, pt, lo, va, vb, hq3.xN _ _ hcli, by
                          rw [hadd3, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hli).1]; exact hli,
                          hRa.mono hq03.wx (fun _ _ _ h => h), hRb.mono hq03.wx (fun _ _ _ h => h),
                          hconv.mono hq03.wx (fun _ _ _ h => h)⟩⟩,
                      ⟨fun h => (h.elim hfst (fun h' => absurd hcnt (Nat.not_lt.mpr h'))).elim,
                        fun _ => ⟨li, pt, lo, va, vb, hq3.xN _ _ hcli, by
                          rw [hadd3, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hli).1]; exact hli,
                          hRa.mono hq03.wx (fun _ _ _ h => h), hRb.mono hq03.wx (fun _ _ _ h => h),
                          hconv.mono hq03.wx (fun _ _ _ h => h)⟩⟩,
                      .inr ⟨by simpa using hfst, hcnt, vec_index hp⟩,
                      fun h => absurd hcnt (Nat.not_lt.mpr h),
                      fun m hm => ?_⟩
                    · obtain ⟨added, hadd⟩ := hq3.locals
                      rw [hadd]
                      intro hnil
                      have := List.append_eq_nil_iff.mp hnil
                      rw [this.1] at hli
                      simp at hli
                    · obtain ⟨u, hu⟩ := hil m hm
                      exact ⟨u, hq3.lvl hu⟩
      · rename_i hcnt
        obtain ⟨⟨r, ckI⟩, hinf, hE⟩ := bind_eq_ok hs1
        cases r with
        | Err _ =>
          cases Result.ok_injective hE
        | Ok l =>
          obtain ⟨G1, hqI, hckI, τ, u, hlv, -, -⟩ := infer_sort_post hF hinv ho hinf
          have hgI' : ckI.gadgets = ck.gadgets := (congrArg check.Checker.gadgets hckI).trans rfl
          obtain ⟨⟨ckM, i1⟩, hmx, hE1⟩ := bind_eq_ok hE
          obtain ⟨⟨a1, ckU⟩, hun, hE2⟩ := bind_eq_ok hE1
          obtain ⟨⟨xv, ckL⟩, hloc, hE3⟩ := bind_eq_ok hE2
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : ckL = ck1 ∧ params = params1 ∧ some i1 = il1 ∧ b = b1 ∧ xv = x := by
            have := Result.ok_injective hE3
            simp only [Sum.inl.injEq, Prod.mk.injEq] at this
            exact this
          have hqM : ∃ uM, QuotePost rows G Δ ck.en ckM.en G1 ∧ LvlEval (arenaCell ckM.en.t.u.levels) i1 uM ∧
              ckM.gadgets = ck.gadgets := by
            cases il with
            | none =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmx)
              exact ⟨u, hqI, hlv, hgI'⟩
            | some m =>
              obtain ⟨⟨val1, t⟩, hmax, hmx'⟩ := bind_eq_ok hmx
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmx')
              obtain ⟨um, hum⟩ := hil m rfl
              obtain ⟨ht, hw, hx, hev⟩ := terms_max_ok hqI.outer.levels (hqI.lvl hum) hlv hmax
              have hsc : t.scope = ckI.en.t.scope := by rw [ht]
              have hinst : InstOK t := by rw [ht]; exact hqI.outer.inst.level_grow hx
              obtain ⟨hinvM, hoM, hXM⟩ := hqI.inv.levels_step hF hqI.outer hsc hw hx hinst
              exact ⟨_, hqI.trans (QuotePost.of_terms hinvM hoM (by rw [hsc]; exact ArenaExtends.refl _) hx hXM), hev,
                hgI'⟩
          obtain ⟨uM, hqM, hevM, hgM⟩ := hqM
          obtain ⟨g, rfl, hsome, hgOK, hunr⟩ := unannotated_gadgets hqM.outer.env.table hqM.outer.store.terms.nodesWF
            hqM.outer.levels.mem (by rw [hgM]; exact hgI.mono hqM.xN hqM.xL) hun
          obtain ⟨ra1, hra1, hUn⟩ := hunr ra (hra.mono hqM.xN)
          obtain ⟨xi, hxi, hlocL, hcellL, hgadL, hqL, -⟩ := checker_local_post hF (ck := { ckM with gadgets := some g })
            hqM.inv hqM.outer (by rw [hqM.meta]; exact hmeta) hloc
          have hq := hqM.trans hqL
          obtain ⟨addM, haddM⟩ := hqM.locals
          refine ⟨G1, hq, by rw [hlocL]; simp, rfl, arenaCell_some_lt hq.outer.store.terms.nodesWF hcellL,
            ⟨pqs, hparams.grow hq.xN hq.locals⟩, fun _ => rfl, fun _ h => absurd h hcnt,
            by rw [hgadL]; exact hgOK.mono hqL.xN hqL.xL,
            fun g0 h0 => by rw [hgadL, hsome g0 (by rw [hgM]; exact h0)],
            ⟨(xi, ra1), ⟨a1, none, hcellL, by rw [hlocL, hxi]; simp, hra1.mono hqL.xN⟩, fun h => absurd h hcnt,
              .inl ⟨ra, g, a1, hgadL, hra.mono hq.xN, hUn, by rw [hlocL, hxi]; simp⟩⟩,
            ⟨fun _ => ⟨(xi, ra1), ⟨a1, none, hcellL, (by rw [hlocL, hxi]; simp), hra1.mono hqL.xN⟩, ra, g, a1, hgadL,
              hra.mono hq.xN, hUn, (by rw [hlocL, hxi]; simp)⟩, fun h => absurd h.2 hcnt⟩,
            .inl ⟨(xi, ra1), addM, a1, ⟨a1, none, hcellL, by rw [hlocL, hxi]; simp, hra1.mono hqL.xN⟩,
              fun i hi => freeIn_unannotates hUn hi, fun c hc => constIn_unannotates hUn hc,
              by rw [hlocL]; exact congrArg (· ++ [(a1, none)]) haddM,
              by rw [← haddM]; exact hxi, hra1.mono hqL.xN, fun _ => Nat.le_of_not_lt hcnt⟩, fun _ q hq' => ?_,
              fun m hm => ?_⟩
          · obtain ⟨_, _, hc, -, -⟩ := hq'
            rw [hcellL] at hc
            have hq1 : xi = q.1 := by simpa using hc
            have h1 : xi.val = ckM.en.locals.val.length := hxi
            obtain ⟨added, hadd⟩ := hqM.locals
            rw [← hq1, h1, hadd, List.length_append]
            omega
          simp only [Option.some.injEq] at hm
          subst hm
          exact ⟨uM, hqL.lvl hevM⟩
    have hdomErr : ∀ r0 c0, s1 = .inr (r0, c0) → ∃ e, r0 = .Err e := by
      intro r0 c0 hs1eq
      rw [hs1eq] at hs1
      unwind hs1
      all_goals
        first
          | (have hq := Result.ok_injective hs1
             simp only [Sum.inr.injEq, Prod.mk.injEq] at hq
             obtain ⟨rfl, -⟩ := hq
             exact ⟨_, rfl⟩)
          | (have hq := Result.ok_injective hs1
             simp at hq)
    revert hD
    cases s1 with
    | inr p =>
      intro hD
      obtain ⟨r0, c0⟩ := p
      obtain ⟨e0, rfl⟩ := hdomErr r0 c0 rfl
      simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at hD
      cases Result.ok_injective hD
      exact ⟨_, rfl⟩
    | inl t =>
      intro hD
      obtain ⟨ck1, params1, il1, b1, x⟩ := t
      obtain ⟨G1, hq1, hloc1, rfl, hx1, ⟨pqs1, hp1⟩, hkeep1, hpush1, hgI1, hmono1, hbf1, hpol1, hnew1, hfresh1, hil1⟩ :=
        hdom _ _ _ _ _ rfl
      obtain ⟨s2, hs2', hK⟩ := bind_eq_ok hD
      obtain ⟨⟨ty2, t1⟩, hsub, hL⟩ := bind_eq_ok hs2'
      obtain ⟨rx, hrx⟩ := hq1.outer.decodes hx1
      obtain ⟨hq2, hr2⟩ := subst_post hF hq1.inv hq1.outer (by rw [hq1.meta]; exact hmeta) hloc1
        (hrb.mono hq1.xN) hrx hsub
      obtain ⟨⟨r2, ck2⟩, hwh, hM⟩ := bind_eq_ok hL
      cases r2 with
      | Err _ =>
        have hs2eq := (Result.ok_injective hM).symm
        subst hs2eq
        obtain ⟨s3, hs3', hO⟩ := bind_eq_ok hK
        have hs3eq := (Result.ok_injective hs3').symm
        subst hs3eq
        cases Result.ok_injective hO
        exact ⟨_, rfl⟩
      | Ok val =>
        obtain ⟨count1, hc1, hM'⟩ := bind_eq_ok hM
        have hs2eq := (Result.ok_injective hM').symm
        subst hs2eq
        obtain ⟨s3, hs3', hO⟩ := bind_eq_ok hK
        have hs3eq := (Result.ok_injective hs3').symm
        subst hs3eq
        have hJ : loop ck2 ty np first params1 val count1 il1 = ok out := hO
        have hty2 : ty2.val < arenaLen t1.scope.nodes := by
          obtain ⟨n0, hc0⟩ := rtd_cell hr2
          exact arenaCell_some_lt hq2.outer.store.terms.nodesWF hc0
        obtain ⟨G2, hq3, hck2, hlt2, hcert, hclw⟩ := checker_whnf_ok hF hq2.inv hq2.outer hty2 hwh
        have hgad2 : ck2.gadgets = ck1.gadgets := (congrArg check.Checker.gadgets hck2).trans rfl
        have hq13 := (hq1.trans hq2).trans hq3
        have hrec := ih ck2 ty np first params1 val count1 il1 out hJ G2 Δ hq3.inv hq3.outer
          (by rw [hq13.meta]; exact hmeta) hlt2 pqs1 (hp1.grow (hq2.trans hq3).xN (hq2.trans hq3).locals)
          (fun hf => by
            have hpq : pqs1 = pqs := forall₂_varOK_functional hp1.1
              (by rw [hkeep1 (.inl hf)]; exact (hparams.grow hq1.xN hq1.locals).1)
            rw [hpq]
            exact (hnone0 hf).grow (hq1.trans (hq2.trans hq3)).locals fun q hq => by
              obtain ⟨v, hv⟩ := forall₂_mem_right hparams.1 hq
              exact hv.lt_len)
          (fun hf hle => by
            have hc1v' : count1.val = count.val + 1 := by
              have := usize_add_val hc1
              simpa using this
            rw [hpush1 hf (by omega), List.length_append, hlen0 hf (by omega)]
            simp [hc1v'])
          (fun m hm => by obtain ⟨u, hu⟩ := hil1 m hm; exact ⟨u, (hq2.trans hq3).lvl hu⟩)
          (by rw [hgad2]; exact hgI1.mono (hq2.trans hq3).xN (hq2.trans hq3).xL)
        cases out with
        | inr _ => exact hrec
        | inl q =>
          obtain ⟨cnt, tyF, ilF, ckF, pF⟩ := q
          obtain ⟨G3, xs, hq4, hts, hcnt, hlv, hpF, hkeepF, hlenF, hpreF, hgIF, hmonoF, hbfs, hpols, qs', hqs', hpw', hfr',
            hnone', hsc'⟩ := hrec
          have hall := hq13.trans hq4
          have hc1v : count1.val = count.val + 1 := by
            have := usize_add_val hc1
            simpa using this
          have hpre1 : params.val <+: params1.val := by
            by_cases hlt : count.val < np.val
            · cases first with
              | true => rw [hpush1 rfl hlt]; exact List.prefix_append _ _
              | false => rw [hkeep1 (.inl rfl)]
            · rw [hkeep1 (.inr (Nat.le_of_not_lt hlt))]
          have hq1F := (hq2.trans hq3).trans hq4
          obtain ⟨q0, hv0, -⟩ := id hbf1
          have h12 := (hq2.trans hq3).locals
          have h02 := hq13.locals
          have hv0F := hv0.grow hq1F.xN hq1F.locals
          refine ⟨G3, (x, a) :: xs, hall, ?_, ?_, hlv, hpF, fun h => ?_, fun hf hle => ?_, hpre1.trans hpreF,
            hgIF, fun g0 h0 => hmonoF g0 (by rw [hgad2]; exact hmono1 g0 h0), fun k hk => ?_, fun k hk => ?_, q0 :: qs', .cons hv0F hqs', fun k k' hk hk' hnk hkk => ?_, fun k' hk' hnk => ?_,
            fun q hq ty' val' hl => ?_, fun F S hF hL hR hPl hPA hfr hLN hRN => ?_⟩
          · exact .pi (hall.xN _ _ hcell) (hrb.mono hall.xN) (hrx.mono ((hq2.trans hq3).trans hq4).xN)
              (hr2.mono (hq3.trans hq4).xN) (hcert.imp id (·.mono hq4.wx hq4.ghost.locals)) hts
          · rw [hcnt, hc1v]
            simp
            omega
          · rw [hkeepF (h.imp id (fun h' => by omega)), hkeep1 h]
          · by_cases hlt : count.val < np.val
            · rw [hlenF hf (by omega), hpush1 hf hlt]
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.min_def]
              split <;> split <;> omega
            · have hnp : np.val ≤ count.val := Nat.le_of_not_lt hlt
              rw [hkeepF (.inr (by omega)), hkeep1 (.inr hnp)]
              simp only [List.length_cons, Nat.min_def]
              split <;> omega
          · cases k with
            | zero =>
              simpa using hbf1.mono hq1F.wx hq1F.ghost.locals hq1F.xN hq1F.locals hpreF
                (fun g0 h0 => hmonoF g0 (by rw [hgad2]; exact h0))
            | succ k =>
              have h1 := hbfs k (by simpa using hk)
              rw [show count1.val + k = count.val + (k + 1) by omega] at h1
              simpa using h1
          · cases k with
            | zero =>
              simpa using hpol1.mono hq1F.wx hq1F.ghost.locals hq1F.xN hq1F.locals
                (fun g0 h0 => hmonoF g0 (by rw [hgad2]; exact h0))
            | succ k =>
              have h1 := hpols k (by simpa using hk)
              rw [show count1.val + k = count.val + (k + 1) by omega] at h1
              simpa using h1
          · cases k' with
            | zero => omega
            | succ j =>
              have hj : j < qs'.length := by simpa using hk'
              cases k with
              | zero =>
                have hf := hfr' j hj (by omega)
                have hl := hv0.lt_len
                obtain ⟨ad, had⟩ := h12
                have : ck1.en.locals.val.length ≤ ck2.en.locals.val.length := by rw [had]; simp
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                omega
              | succ i =>
                simpa using hpw' i j (by simpa using hk) hj (by omega) (by omega)
          · cases k' with
            | zero =>
              exact hfresh1 (by omega) q0 hv0
            | succ j =>
              have hf := hfr' j (by simpa using hk') (by omega)
              obtain ⟨ad, had⟩ := h02
              have : ck.en.locals.val.length ≤ ck2.en.locals.val.length := by rw [had]; simp
              simp only [List.getElem_cons_succ]
              omega
          · -- the bound locals carry no value
            rcases List.mem_cons.mp hq with rfl | hq
            · rcases hnew1 with ⟨q, added, tyl, hvq, -, -, hlocq, hq1v, -, -⟩ | ⟨hf0, -, hxc⟩
              · obtain rfl := VarOK.functional hvq hv0
                have h1 : ck1.en.locals.val[q.1.val]? = some (tyl, none) := by rw [hlocq, hq1v]; simp
                obtain ⟨add, hadd⟩ := hq1F.locals
                rw [hadd, getElem?_append_of_some h1] at hl
                cases hl
                rfl
              · obtain ⟨qp, hqp, hvp⟩ := forall₂_mem_left_mem hparams.1 (List.mem_of_getElem? hxc)
                obtain rfl := VarOK.functional (hvp.grow hq1.xN hq1.locals) hv0
                obtain ⟨tyq, valq, -, hlq, -⟩ := hvp
                obtain ⟨add, hadd⟩ := hall.locals
                rw [hadd, getElem?_append_of_some hlq] at hl
                cases hl
                exact hnone0 hf0 _ hqp _ _ hlq
            · exact hnone' q hq ty' val' hl
          · -- the bound local is scoped and avoids `S`, and so are the instantiated body and its reduct
            have hpi : ∀ i, FreeIn i (.pi ra rb) → F i.val := by rw [← hrpi]; exact hR.of_raw hrty
            have hpiN : ∀ c, ConstIn c (.pi ra rb) → S c = false := by rw [← hrpi]; exact hRN.of_raw hrty
            have hl01 : ck.en.locals.val.length ≤ ck1.en.locals.val.length := hq1.locals_le
            have hq0lt : q0.1.val < ck1.en.locals.val.length := hv0.lt_len
            have hF1 : ∀ i, (F i ∨ i = q0.1.val) → i < ck1.en.locals.val.length := fun i hi => by
              rcases hi with hi | rfl
              · exact lt_of_lt_of_le (hF i hi) hl01
              · exact hq0lt
            obtain ⟨hq0F, hL1, hLN1, hPA1⟩ : (∀ i, FreeIn i q0.2 → F i.val) ∧
                LocalsScoped ck1.en.t.scope.nodes ck1.en.locals.val (fun i => F i ∨ i = q0.1.val) ∧
                LocalsNamed ck1.en.t.scope.nodes ck1.en.locals.val S (fun i => F i ∨ i = q0.1.val) ∧
                (first = false → ParamsAhead ck1.en.t.scope.nodes ck1.en.locals S (fun i => F i ∨ i = q0.1.val)
                  (params1.val.drop count1.val)) := by
              rcases hnew1 with ⟨q, added, tyl, hvq, hfq, hcq, hlocq, hq1v, htyl, hnpc⟩ | ⟨hf0, hc0, hxc⟩
              · obtain rfl := VarOK.functional hvq hv0
                have hqF : ∀ i, FreeIn i q.2 → F i.val := fun i hi => hpi i (.inl (hfq i hi))
                have hpush := ((hL.grow hq1.xN ⟨added, rfl⟩ hF).push (ty := tyl)
                  (fun i hi => by have := hF i hi; simp; omega) ⟨q.2, htyl, hqF⟩)
                have hpushN := (hLN.grow hq1.xN ⟨added, rfl⟩ hF).push (ty := tyl)
                  ⟨q.2, htyl, fun c hc => hpiN c (.inl (hcq c hc))⟩
                rw [← hlocq, ← hq1v] at hpush hpushN
                refine ⟨hqF, hpush, hpushN, fun hf => ?_⟩
                rw [hkeep1 (.inr (hnpc hf)), List.drop_eq_nil_of_le (by have := hPl hf; have := hnpc hf; omega)]
                trivial
              · have hPA0 := hPA hf0
                rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hxc).1,
                  (List.getElem?_eq_some_iff.mp hxc).2] at hPA0
                obtain ⟨qp, hvqp, hqty, hPArest⟩ := hPA0
                obtain rfl := VarOK.functional (hvqp.grow hq1.xN hq1.locals) hv0
                obtain ⟨tyq, valq, -, hlq, hrq⟩ := hvqp
                obtain ⟨hRty, hNty, hval⟩ := hqty tyq valq hlq
                have hqF : ∀ i, FreeIn i qp.2 → F i.val := fun i hi => (hRty.of_raw hrq i hi).1
                have hqlt : qp.1.val < ck.en.locals.val.length := (List.getElem?_eq_some_iff.mp hlq).1
                have hF0 : ∀ i, (F i ∨ i = qp.1.val) → i < ck.en.locals.val.length := fun i hi => by
                  rcases hi with hi | rfl
                  · exact hF i hi
                  · exact hqlt
                refine ⟨hqF, (hL.add hlq hRty (fun e he => (hval e he).1)).grow hq1.xN hq1.locals hF0,
                  (hLN.add hlq hNty (fun e he => (hval e he).2)).grow hq1.xN hq1.locals hF0, fun _ => ?_⟩
                rw [hkeep1 (.inl hf0), hc1v]
                exact hPArest.grow hq1.xN hq1.locals
            have hrx0 : rx = .free q0.1 := by
              obtain ⟨-, -, hc0, -, -⟩ := hv0
              exact RawTermDenotes.functional hrx (.free hc0)
            have hR2 : RawScoped t1.scope.nodes ty2 (fun i => F i ∨ i = q0.1.val) := ⟨_, hr2, fun i hi => by
              rcases freeIn_substBlock hi with h | ⟨a', ha', h⟩
              · exact .inl (hpi i (.inr h))
              · simp only [List.mem_singleton] at ha'
                subst ha'
                rw [hrx0] at h
                simp only [FreeIn] at h
                exact .inr (by rw [h])⟩
            have hN2 : RawNamed t1.scope.nodes ty2 S := ⟨_, hr2, fun c hc => by
              rcases constIn_substBlock hc with h | ⟨a', ha', h⟩
              · exact hpiN c (.inr h)
              · simp only [List.mem_singleton] at ha'
                subst ha'
                rw [hrx0] at h
                simp [ConstIn] at h⟩
            have hRv := hq3.scoped hclw hlt2 (fun i hi => lt_of_lt_of_le (hF1 i hi) hq2.locals_le)
              (hL1.grow hq2.xN hq2.locals hF1) hR2
            have hfr1 : NamesFresh (engineWorld ck1.en) S := hfr.engine ho.env hq1.env hq1.known hq1.xN
            have hfr2 := hfr1.engine hq1.outer.env hq2.env hq2.known hq2.xN
            have hNv := hq3.named hclw hlt2 hq2.outer hfr2 (fun i hi => lt_of_lt_of_le (hF1 i hi) hq2.locals_le)
              (hL1.grow hq2.xN hq2.locals hF1) (hLN1.grow hq2.xN hq2.locals hF1) hR2 hN2
            have hq23 := hq2.trans hq3
            obtain ⟨hT', hLF, hLNF, hRF, hNF, hTSC⟩ := hsc' _ S
              (fun i hi => lt_of_lt_of_le (hF1 i hi) hq23.locals_le)
              (hL1.grow hq23.xN hq23.locals hF1) hRv (fun hf => by rw [hkeep1 (.inl hf)]; exact hPl hf)
              (fun hf => (hPA1 hf).grow hq23.xN hq23.locals)
              (hfr2.engine hq2.outer.env hq3.env hq3.known hq3.xN) (hLN1.grow hq23.xN hq23.locals hF1) hNv
            refine ⟨⟨hq0F, hT'⟩, by rw [← addQs_cons_eq]; exact hLF, by rw [← addQs_cons_eq]; exact hLNF,
              by rw [← addQs_cons_eq]; exact hRF, hNF, ?_⟩
            have hcellx : arenaCell ckF.en.t.scope.nodes x.val = some (.Free q0.1) := by
              obtain ⟨_, _, hc, -, -⟩ := hv0F
              exact hc
            have hFx : (fun idx => F idx ∨ ∃ xi : U32, arenaCell ckF.en.t.scope.nodes x.val = some (.Free xi) ∧
                idx = xi.val) = (fun i => F i ∨ i = q0.1.val) :=
              funext fun idx => propext ⟨fun h => h.imp id (fun ⟨xi, hc, he⟩ => by
                rw [hcellx] at hc; cases hc; exact he), fun h => h.imp id (fun he => ⟨q0.1, hcellx, he⟩)⟩
            refine .pi (hall.xN _ _ hcell) (hrb.mono hall.xN) (hrx.mono ((hq2.trans hq3).trans hq4).xN)
              (hr2.mono (hq3.trans hq4).xN) ?_ (by rw [hFx]; exact hTSC)
            rcases hcert with h | h
            · exact .inl h
            · refine .inr ⟨h.mono hq4.wx hq4.ghost.locals, fun i hi => ?_, fun c hc => ?_⟩
              · obtain ⟨rawv, hrv, hfv⟩ := hRv
                obtain ⟨v, rfl, hv⟩ := freeIn_of_cTermFrees (fun _ => rfl) hi (hrv.mono hq4.xN)
                rcases hfv v hv with h' | h'
                · exact .inl h'
                · exact .inr ⟨q0.1, hcellx, h'⟩
              · rcases hc with hc | hc
                · obtain ⟨rawe, hre, hne⟩ := hN2
                  exact hne c (constIn_of_cTermNames (fun _ => rfl) hc (hre.mono (hq3.trans hq4).xN))
                · obtain ⟨rawv, hrv, hnv⟩ := hNv
                  exact hnv c (constIn_of_cTermNames (fun _ => rfl) hc (hrv.mono hq4.xN))
  | _ =>
    all_goals
      obtain ⟨i1, hi1, hD⟩ := bind_eq_ok hC
      cases Result.ok_injective hD
      refine ⟨G, [], QuotePost.refl hinv ho, .stop hcell (fun _ _ hc => by cases hc), by simp, ?_, ⟨pqs, hparams⟩,
        fun _ => rfl, fun _ _ => by simp, List.prefix_refl _, hgI, fun _ h => h, fun k hk => absurd hk (by simp), fun k hk => absurd hk (by simp),
        [], .nil,
        fun _ _ _ hk' => absurd hk' (by simp), fun _ hk' => absurd hk' (by simp), fun _ hq => (by cases hq),
        fun F S _ hL hR _ _ _ hLN hRN => ⟨trivial, by rw [addQs_nil]; exact hL, by rw [addQs_nil]; exact hLN,
          by rw [addQs_nil]; exact hR, hRN, .stop hcell (fun _ _ hc => by cases hc)⟩⟩
      cases il with
      | none =>
        simp only [lift, core.option.Option.unwrap_or] at hi1
        cases Result.ok_injective hi1
        exact ⟨_, .zero ho.levels.zeroAt0⟩
      | some _ =>
        simp only [lift, core.option.Option.unwrap_or] at hi1
        cases Result.ok_injective hi1
        exact hil _ rfl

/-- The locals a former's telescope binds are opened in order: binders at or past the parameters are
ordered after every earlier binder, and the parameter binders are the parameters' locals, which are
opened in order. -/
theorem former_pairwise {W : World} {T : LocalTable} {Δ : Ctx} {en : nbe.Engine} {gs : Option inductive.Gadgets}
    {params : alloc.vec.Vec U32}
    {np : Nat} {xs : List (U32 × U32)} {qs pqs : List (U32 × RawTerm)}
    (hqs : List.Forall₂ (VarOK en.t.scope.nodes en.locals) (xs.map (·.1)) qs)
    (hp : OpenedRun en.t.scope.nodes en.locals params.val pqs)
    (hbfs : ∀ k (hk : k < xs.length), BinderFact W T Δ en gs params np k (xs[k]'hk))
    (hpw : ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), np ≤ k' → k < k' →
      (qs[k]'hk).1.val < (qs[k']'hk').1.val) :
    ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' → (qs[k]'hk).1.val < (qs[k']'hk').1.val := by
  intro k k' hk hk' hkk
  by_cases hn : np ≤ k'
  · exact hpw k k' hk hk' hn hkk
  have hlen : qs.length = xs.length := by simpa using hqs.length_eq.symm
  have hpar : ∀ j (hj : j < qs.length), j < np → ∃ (hjp : j < pqs.length), (qs[j]'hj).1 = (pqs[j]'hjp).1 := by
    intro j hj hjn
    have hjx : j < xs.length := hlen ▸ hj
    obtain ⟨q, -, hpk, -⟩ := hbfs j hjx
    have hpj := hpk hjn
    have hjl : j < params.val.length := (List.getElem?_eq_some_iff.mp hpj).1
    have hpl : params.val.length = pqs.length := hp.1.length_eq
    have hjp : j < pqs.length := hpl ▸ hjl
    have hv1 : VarOK en.t.scope.nodes en.locals (xs[j]'hjx).1 (qs[j]'hj) := by
      have := (List.forall₂_iff_get.mp hqs).2 j (by simpa using hjx) hj
      simpa using this
    have hv2 : VarOK en.t.scope.nodes en.locals (params.val[j]'hjl) (pqs[j]'hjp) := by
      have := (List.forall₂_iff_get.mp hp.1).2 j hjl hjp
      simpa using this
    have hpe : params.val[j]'hjl = (xs[j]'hjx).1 := by
      rw [List.getElem?_eq_getElem hjl] at hpj; exact Option.some.inj hpj
    rw [hpe] at hv2
    exact ⟨hjp, VarOK.idx_eq hv1 hv2 (ArenaExtends.refl _)⟩
  obtain ⟨hkp, hq⟩ := hpar k hk (by omega)
  obtain ⟨hkp', hq'⟩ := hpar k' hk' (by omega)
  rw [hq, hq']
  exact List.pairwise_iff_getElem.mp hp.2 k k' hkp hkp' hkk

include hF in
/-- `inductive::type_former_telescope` (`inductive.rs:1407-1451`): the type former reduces to a
reduct whose telescope walk ends at a non-Π reduct after `cnt` peels. -/
theorem former_tele_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty : U32} {np : Usize} {first : Bool}
    {params params' : alloc.vec.Vec U32} {cnt : Usize} {tyF il : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (hty : ty.val < arenaLen ck.en.t.scope.nodes) {pqs : List (U32 × RawTerm)}
    (hparams : OpenedRun ck.en.t.scope.nodes ck.en.locals params.val pqs) (hfst0 : first = true → params.val = [])
    (hnone0 : first = false → ValueFree ck.en.locals pqs)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (h : inductive.type_former_telescope ck ty np first params = ok (.Ok (cnt, tyF, il), ck', params')) :
    ∃ G' w xs, QuotePost rows G Δ ck.en ck'.en G' ∧
      (w = ty ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ ty w) ∧
      TeleSteps (engineWorld ck'.en) G'.locals Δ (arenaCell ck'.en.t.scope.nodes) w xs tyF ∧
      cnt.val = xs.length ∧ (∃ u, LvlEval (arenaCell ck'.en.t.u.levels) il u) ∧
      (∃ pqs', OpenedRun ck'.en.t.scope.nodes ck'.en.locals params'.val pqs' ∧
        (first = true → RawScoped ck.en.t.scope.nodes ty (fun _ => False) → TeleScoped (fun _ => False) pqs') ∧
        (first = true → ValueFree ck'.en.locals pqs')) ∧
      (first = false → params' = params) ∧
      (first = true → params'.val.length = params.val.length + min np.val xs.length) ∧
      params.val <+: params'.val ∧
      GadgetsInv ck'.en.t rows ck'.gadgets ∧ (∀ g, ck.gadgets = some g → ck'.gadgets = some g) ∧
      (∀ k (hk : k < xs.length),
        BinderFact (engineWorld ck'.en) G'.locals Δ ck'.en ck'.gadgets params' np.val k (xs[k]'hk)) ∧
      (∀ k (hk : k < xs.length),
        BinderPolarity (engineWorld ck'.en) G'.locals Δ ck'.en ck'.gadgets first np.val k (xs[k]'hk)) ∧
      ∃ qs, List.Forall₂ (VarOK ck'.en.t.scope.nodes ck'.en.locals) (xs.map (·.1)) qs ∧
        (∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' →
          (qs[k]'hk).1.val < (qs[k']'hk').1.val) ∧
        ValueFree ck'.en.locals qs ∧
        ∀ S, NamesFresh (engineWorld ck.en) S → RawScoped ck.en.t.scope.nodes ty (fun _ => False) →
          RawNamed ck.en.t.scope.nodes ty S → (first = false → params.val.length ≤ np.val) →
          (first = false → ParamsAhead ck.en.t.scope.nodes ck.en.locals S (fun _ => False) params.val) →
          (w = ty ∨ (WhnfCert (engineWorld ck'.en) G'.locals Δ ty w ∧
            (∀ i, ¬ CTermFrees (engineWorld ck'.en).node w i) ∧
            (∀ c, CTermNames (engineWorld ck'.en).node w c → S c = false))) ∧
          TeleStepsClean (engineWorld ck'.en) G'.locals Δ (arenaCell ck'.en.t.scope.nodes) (fun c => S c = false)
            (fun _ => False) w xs tyF ∧
          RawScoped ck'.en.t.scope.nodes tyF (addQs (fun _ => False) qs) ∧ RawNamed ck'.en.t.scope.nodes tyF S ∧
          LocalsScoped ck'.en.t.scope.nodes ck'.en.locals.val (addQs (fun _ => False) qs) ∧
          LocalsNamed ck'.en.t.scope.nodes ck'.en.locals.val S (addQs (fun _ => False) qs) ∧
          (first = true → ParamsAhead ck'.en.t.scope.nodes ck'.en.locals S (fun _ => False) params'.val) := by
  unfold inductive.type_former_telescope at h
  obtain ⟨⟨r0, ck1⟩, hw, hA⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective hA)).1
    cases this
  | Ok w =>
    obtain ⟨G1, hq1, hck1, hlt, hc, hclw⟩ := checker_whnf_ok hF hinv ho hty hw
    have hg1 : ck1.gadgets = ck.gadgets := (congrArg check.Checker.gadgets hck1).trans rfl
    obtain ⟨s, hs, hB⟩ := bind_eq_ok hA
    have hrec := former_tele_loop_ok hF ck1 ty np first params w 0#usize none s hs G1 Δ hq1.inv hq1.outer
      (by rw [hq1.meta]; exact hmeta) hlt pqs (hparams.grow hq1.xN hq1.locals)
      (fun hf => (hnone0 hf).grow hq1.locals fun q hq => by
        obtain ⟨v, hv⟩ := forall₂_mem_right hparams.1 hq
        exact hv.lt_len)
      (fun hf _ => by rw [hfst0 hf]; rfl) (fun _ hm => by cases hm) (by rw [hg1]; exact hgI.mono hq1.xN hq1.xL)
    cases s with
    | inr p =>
      cases Result.ok_injective hB
      obtain ⟨_, he⟩ := hrec
      cases he
    | inl t =>
      obtain ⟨c0, t1, i0, c, p0⟩ := t
      simp only at hB
      obtain ⟨G2, xs, hq2, hts, hcnt, hlv, hpF, hkeep, hlen, hpre, hgIF, hmonoF, hbfs, hpols, qs, hqs, hpw, -, hvfq, hsc⟩ := hrec
      have hB' := Result.ok_injective hB
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hB'
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := hB'
      obtain ⟨pqs', hp'⟩ := hpF
      -- the first family's parameters are the first binders of its type's telescope
      have hpq : first = true → p0.val = (xs.map (·.1)).take np.val ∧ pqs' = qs.take np.val := fun hf => by
        have hlen' : p0.val.length = min np.val xs.length := by
          have := hlen hf (Nat.zero_le _)
          rw [hfst0 hf] at this
          simpa using this
        have hpe : p0.val = (xs.map (·.1)).take np.val := by
          refine List.ext_getElem? fun k => ?_
          by_cases hk : k < min np.val xs.length
          · have hkx : k < xs.length := by omega
            obtain ⟨q, -, hk2, -⟩ := hbfs k hkx
            have hk3 : p0.val[k]? = some (xs[k]'hkx).1 := by simpa using hk2 (by simp; omega)
            rw [hk3]
            simp [show k < np.val by omega, hkx]
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
        exact ⟨hpe, forall₂_varOK_functional hp'.1 (by rw [hpe]; exact forall₂_take' np.val hqs)⟩
      have hscP : first = true → RawScoped ck.en.t.scope.nodes ty (fun _ => False) →
          TeleScoped (fun _ => False) pqs' := fun hf hR => by
        have hRw : RawScoped ck1.en.t.scope.nodes w (fun _ => False) :=
          hq1.scoped hclw hlt (fun _ h => h.elim) (fun _ _ _ _ h => h.elim) hR
        obtain ⟨rw0, hrw0, -⟩ := id hRw
        have hT := (hsc (fun _ => False) (fun _ => false) (fun _ h => h.elim) (fun _ _ _ _ h => h.elim) hRw
          (fun h => by rw [hf] at h; cases h) (fun h => by rw [hf] at h; cases h) (NamesFresh.none hq1.outer.env)
          (fun _ _ _ _ h => h.elim) (RawNamed.none hrw0)).1
        rw [(hpq hf).2]
        exact hT.take np.val
      have hpwQ := former_pairwise hqs hp' (fun k hk => by simpa using hbfs k hk)
          (fun k k' hk hk' hnk hkk => hpw k k' hk hk' (by simpa using hnk) hkk)
      refine ⟨G2, w, xs, hq1.trans hq2, hc.imp id (·.mono hq2.wx hq2.ghost.locals), hts, by rw [hcnt]; simp, hlv,
        ⟨pqs', hp', hscP, fun hf q hq => hvfq q (by rw [(hpq hf).2] at hq; exact List.mem_of_mem_take hq)⟩,
        fun h => hkeep (.inl h), fun h => by simpa using hlen h (Nat.zero_le _), hpre,
        hgIF, fun g0 h0 => hmonoF g0 (by rw [hg1]; exact h0), fun k hk => by simpa using hbfs k hk, fun k hk => by simpa using hpols k hk, qs, hqs,
        hpwQ, hvfq, fun S hfr hRty hNty hPl hPA => ?_⟩
      -- the reduct of a closed former type avoiding `S`, and its clean telescope walk
      have hRw : RawScoped ck1.en.t.scope.nodes w (fun _ => False) :=
        hq1.scoped hclw hlt (fun _ h => h.elim) (fun _ _ _ _ h => h.elim) hRty
      have hNw : RawNamed ck1.en.t.scope.nodes w S :=
        hq1.named hclw hlt ho hfr (fun _ h => h.elim) (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim) hRty hNty
      obtain ⟨-, hLF, hLNF, hRF, hNF, hTSC⟩ := hsc (fun _ => False) S (fun _ h => h.elim)
        (fun _ _ _ _ h => h.elim) hRw hPl (fun hf => by simpa using (hPA hf).grow hq1.xN hq1.locals)
        (hfr.engine ho.env hq1.env hq1.known hq1.xN) (fun _ _ _ _ h => h.elim) hNw
      refine ⟨hc.imp id fun h => ⟨h.mono hq2.wx hq2.ghost.locals, fun i hi => ?_, fun c hc' => ?_⟩, hTSC, hRF, hNF,
        hLF, hLNF, fun hf => ?_⟩
      rotate_left 2
      · have hpair : qs.Pairwise (fun a b => a.1.val < b.1.val) :=
          List.pairwise_iff_getElem.mpr fun i j hi hj hij => hpwQ i j hi hj hij
        obtain ⟨hpe, hpq'⟩ := hpq hf
        have h0 := ParamsAhead.of_locals (S := S) [] (qs := qs.take np.val) (rest := qs.drop np.val)
          (by rw [← hpq']; exact hp'.1)
          (by simp only [List.nil_append, List.take_append_drop]; exact hpair) (by simpa using hLF) (by simpa using hLNF)
        exact ParamsAhead.mono (fun i hi => by simp [addQs] at hi) h0
      · obtain ⟨raw, hr, hf⟩ := hRw
        obtain ⟨v, rfl, hv⟩ := freeIn_of_cTermFrees (fun _ => rfl) hi (hr.mono hq2.xN)
        exact hf v hv
      · obtain ⟨raw, hr, hn⟩ := hNw
        exact hn c (constIn_of_cTermNames (fun _ => rfl) hc' (hr.mono hq2.xN))

/-- What `check_type_formers` certifies for one type former `ty` of arity `n` whose sort is `ul`: the
type infers to a type whose weak head is a sort; its reduct's telescope walk binds `n` locals and ends
at a reduct whose weak head normal form is a sort node of level `ul`. -/
def FormerCert (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (gs : Option inductive.Gadgets)
    (params : alloc.vec.Vec U32) (np : Nat) (ty : U32) (n : Nat) (ul : Lvl) : Prop :=
  ∃ τ u w xs tyF s l, Replays W T Δ (.infer .full CEnv.empty ty τ) ∧ Replays W T Δ (.whnf τ (.sort u)) ∧
    (w = ty ∨ WhnfCert W T Δ ty w) ∧ TeleSteps W T Δ (arenaCell en.t.scope.nodes) w xs tyF ∧ xs.length = n ∧
    (s = tyF ∨ WhnfCert W T Δ tyF s) ∧ arenaCell en.t.scope.nodes s.val = some (.«Sort» l) ∧
    LvlEval (arenaCell en.t.u.levels) l ul ∧
    (∀ k (hk : k < xs.length), BinderFact W T Δ en gs params np k (xs[k]'hk)) ∧
    ∃ qs, List.Forall₂ (VarOK en.t.scope.nodes en.locals) (xs.map (·.1)) qs ∧
      ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' → (qs[k]'hk).1.val < (qs[k']'hk').1.val

theorem FormerCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {params params' : alloc.vec.Vec U32} {np : Nat} {ty : U32} {n : Nat}
    {ul : Lvl} (h : FormerCert W T Δ en gs params np ty n ul) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends en.t.scope.nodes en'.t.scope.nodes) (hl : ArenaExtends en.t.u.levels en'.t.u.levels)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hp : params.val <+: params'.val)
    (hgs : ∀ g, gs = some g → gs' = some g) :
    FormerCert W' T' Δ en' gs' params' np ty n ul := by
  obtain ⟨τ, u, w, xs, tyF, s, l, h1, h2, h3, h4, h5, h6, h7, h8, h9, qs, hqs, hpw⟩ := h
  exact ⟨τ, u, w, xs, tyF, s, l, h1.mono hX hg, h2.mono hX hg, h3.imp id (·.mono hX hg), h4.mono hX hg hn, h5,
    h6.imp id (·.mono hX hg), hn _ _ h7, LvlEval.mono hl h8, fun k hk => (h9 k hk).mono hX hg hn hloc hp hgs,
    qs, hqs.imp fun _ _ hv => hv.grow hn hloc, hpw⟩

/-- Clean type-former certificate mirroring `FormerCert`: pairs the checker's actual
chosen WHNF reducts `(w, s)` and `TeleStepsClean` walk on binder list `xs` with their step-local
free-variable/name cleanliness and binder distinctness (without universally quantifying over
unrelated convertible handles in the arena). -/
def FormerCertClean (W : World) (T : LocalTable) (Δ : Ctx)
    (en : nbe.Engine) (gs : Option inductive.Gadgets) (params : alloc.vec.Vec U32) (K : U32 → Prop)
    (ty : U32) (np : Nat) (xs : List (U32 × U32)) (ul : Lvl) : Prop :=
  ∃ τ u w tyF s l,
    Replays W T Δ (.infer .full CEnv.empty ty τ) ∧
    Replays W T Δ (.whnf τ (.sort u)) ∧
    (w = ty ∨ (WhnfCert W T Δ ty w ∧
      (∀ i, ¬ CTermFrees W.node w i) ∧ (∀ c, CTermNames W.node w c → K c))) ∧
    TeleStepsClean W T Δ (arenaCell en.t.scope.nodes) K (fun _ => False) w xs tyF ∧
    (s = tyF ∨ (WhnfCert W T Δ tyF s ∧
      (∀ c, (CTermNames W.node tyF c ∨ CTermNames W.node s c) → K c))) ∧
    arenaCell en.t.scope.nodes s.val = some (.«Sort» l) ∧
    LvlEval (arenaCell en.t.u.levels) l ul ∧
    (∀ k (hk : k < xs.length), BinderFact W T Δ en gs params np k (xs[k]'hk)) ∧
    (∃ qs, List.Forall₂ (VarOK en.t.scope.nodes en.locals) (xs.map (·.1)) qs ∧
      ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' →
        (qs[k]'hk).1.val < (qs[k']'hk').1.val) ∧
    (∀ (k : Nat) (hk : k < xs.length),
      ∃ xi : U32, arenaCell en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) ∧
        (∀ (j : Nat) (hj : j < k),
          ∀ xj, arenaCell en.t.scope.nodes (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) →
            xj ≠ xi))

/-- Every `FormerCertClean` certificate forgets to a `TypeFormers.FormerCert` certificate. -/
theorem FormerCertClean.toFormerCert {W : World} {T : LocalTable} {Δ : Ctx}
    {en : nbe.Engine} {gs : Option inductive.Gadgets} {params : alloc.vec.Vec U32} {K : U32 → Prop}
    {ty : U32} {np n : Nat} {xs : List (U32 × U32)} {ul : Lvl}
    (hLen : xs.length = n)
    (h : FormerCertClean W T Δ en gs params K ty np xs ul) :
    FormerCert W T Δ en gs params np ty n ul := by
  obtain ⟨τ, u, w, tyF, s, l, hInf, hWh, hW, hTS, hS, hCs, hLv, hBfs, hqs, _⟩ := h
  exact ⟨τ, u, w, xs, tyF, s, l, hInf, hWh, hW.imp id And.left, hTS.toTeleSteps, hLen,
    hS.imp id And.left, hCs, hLv, hBfs, hqs⟩

/-- A clean type-former certificate stays valid as the engine grows over decoding cells. -/
theorem FormerCertClean.mono {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {params params' : alloc.vec.Vec U32} {K : U32 → Prop} {ty : U32} {np : Nat}
    {xs : List (U32 × U32)} {ul : Lvl}
    (h : FormerCertClean (engineWorld en) T Δ en gs params K ty np xs ul)
    (hX : WorldExtends (engineWorld en) (engineWorld en')) (hg : LocalTable.Grows T T')
    (hn : ArenaExtends en.t.scope.nodes en'.t.scope.nodes) (hl : ArenaExtends en.t.u.levels en'.t.u.levels)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hp : params.val <+: params'.val)
    (hgs : ∀ g, gs = some g → gs' = some g) (hok : StoreOK en.t.u.levels en.t.scope) :
    FormerCertClean (engineWorld en') T' Δ en' gs' params' K ty np xs ul := by
  obtain ⟨τ, u, w, tyF, s, l, hInf, hWh, hW, hTS, hS, hCs, hLv, hBfs, ⟨qs, hqs, hpw⟩, hdist⟩ := h
  have hwf := hok.terms.nodesWF
  have hxW : ∀ e n, (engineWorld en).node e = some n → (engineWorld en').node e = some n := fun e n h => hn _ _ h
  have hdec := hok.terms.decodes
  obtain ⟨nw, hcw⟩ := hTS.start_cell
  obtain ⟨rw, hrw⟩ := hdec w (arenaCell_some_lt hwf hcw)
  obtain ⟨nf, hcf, -⟩ := hTS.toTeleSteps.last_cell
  obtain ⟨rf, hrf⟩ := hdec tyF (arenaCell_some_lt hwf hcf)
  obtain ⟨rs, hrs⟩ := hdec s (arenaCell_some_lt hwf hCs)
  refine ⟨τ, u, w, tyF, s, l, hInf.mono hX hg, hWh.mono hX hg,
    hW.imp id fun ⟨hc, hf, hnm⟩ => ⟨hc.mono hX hg, fun i hi => hf i (cTermFrees_back hxW (fun _ => rfl) hi hrw),
      fun c hc' => hnm c (cTermNames_back hxW (fun _ => rfl) hc' hrw)⟩,
    TeleStepsClean.mono hX hg hn (fun _ => rfl) (fun _ => rfl) hwf hdec hTS,
    hS.imp id fun ⟨hc, hnm⟩ => ⟨hc.mono hX hg, fun c hc' => hnm c (hc'.imp
      (fun h => cTermNames_back hxW (fun _ => rfl) h hrf) (fun h => cTermNames_back hxW (fun _ => rfl) h hrs))⟩,
    hn _ _ hCs, LvlEval.mono hl hLv, fun k hk => (hBfs k hk).mono hX hg hn hloc hp hgs,
    ⟨qs, hqs.imp fun _ _ hv => hv.grow hn hloc, hpw⟩, fun k hk => ?_⟩
  obtain ⟨xi, hc, hne⟩ := hdist k hk
  refine ⟨xi, hn _ _ hc, fun j hj xj hcj => ?_⟩
  obtain ⟨xj', hcj', -⟩ := hdist j (Nat.lt_trans hj hk)
  have h' := hn _ _ hcj'
  rw [hcj] at h'
  cases h'
  exact hne j hj xj hcj'

/-- The binders of a clean former certificate are locals of the engine. -/
theorem FormerCertClean.binder_cells {W : World} {T : LocalTable} {Δ : Ctx} {en : nbe.Engine}
    {gs : Option inductive.Gadgets} {params : alloc.vec.Vec U32} {K : U32 → Prop} {ty : U32} {np : Nat}
    {xs : List (U32 × U32)} {ul : Lvl} (h : FormerCertClean W T Δ en gs params K ty np xs ul) :
    ∀ k (hk : k < xs.length), ∃ xi : U32, arenaCell en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) ∧
      xi.val < en.locals.val.length := by
  intro k hk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨qs, hqs, -⟩, -⟩ := h
  have hlen : (xs.map (·.1)).length = qs.length := hqs.length_eq
  have hkq : k < qs.length := by rw [← hlen]; simpa using hk
  obtain ⟨_, _, hc, hl, -⟩ := hqs.get (i := k) (by simpa using hk) hkq
  simp only [List.get_eq_getElem, List.getElem_map] at hc hl
  exact ⟨_, hc, (List.getElem?_eq_some_iff.mp hl).1⟩

/-- Binders whose locals carry no value keep carrying none as the engine grows. -/
theorem binders_valueFree_grow {a b : verified_arena.Arena expr_ast.Node} {L L' : alloc.vec.Vec (U32 × Option U32)}
    {xs : List (U32 × U32)}
    (h : ∀ k (hk : k < xs.length) xi, arenaCell a (xs[k]'hk).1.val = some (.Free xi) →
      ∀ ty val, L.val[xi.val]? = some (ty, val) → val = none)
    (hcells : ∀ k (hk : k < xs.length), ∃ xi : U32, arenaCell a (xs[k]'hk).1.val = some (.Free xi) ∧
      xi.val < L.val.length)
    (hx : ArenaExtends a b) (hl : ∃ added, L'.val = L.val ++ added) :
    ∀ k (hk : k < xs.length) xi, arenaCell b (xs[k]'hk).1.val = some (.Free xi) →
      ∀ ty val, L'.val[xi.val]? = some (ty, val) → val = none := by
  intro k hk xi hc ty val hlk
  obtain ⟨xi', hc', hlt⟩ := hcells k hk
  rw [hx _ _ hc'] at hc
  cases hc
  obtain ⟨added, hadd⟩ := hl
  rw [hadd, List.getElem?_append_left hlt] at hlk
  exact h k hk _ hc' ty val hlk

/-- A ghost local has a closed type, and carries no value when its engine local carries none. -/
theorem _root_.Layered.Nbe.Physical.Inv.ghost_local {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) {lid : Nat} {l : LocalCode} (hl : G.locals Δ.context lid = some l)
    (hnone : ∀ ty val, en.locals.val[l.index]? = some (ty, val) → val = none) : l.ty.Below 0 ∧ l.value = none := by
  obtain ⟨lidU, info, rfl, hslot, -, -, -, -, hhd⟩ := hinv.extra.localsBacked _ _ l hl
  obtain ⟨c, ty, -, hcl, -, -, hhd', hgl⟩ := hinv.localHead lidU info hslot
  rw [hhd] at hhd'
  cases hhd'
  rw [hl] at hgl
  cases hgl
  obtain ⟨tyExpr, hget, -⟩ := hinv.extra.openLocals _ _ hl
  exact ⟨hcl 0, hnone _ _ hget⟩

theorem enumerate_next_cases' {α : Type}
    {iter iter' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α)}
    {o : Option (Usize × α)}
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) iter = ok (o, iter')) :
    (iter.iter.slice.val.length ≤ iter.iter.i ∧ o = none) ∨
    (∃ hlt : iter.iter.i < iter.iter.slice.val.length,
      o = some (iter.count, iter.iter.slice.val[iter.iter.i]'hlt) ∧
      iter'.iter.slice = iter.iter.slice ∧
      iter'.iter.i = iter.iter.i + 1 ∧
      iter'.count.val = iter.count.val + 1) := by
  have hs := enumerate_slice_next_spec h
  by_cases hlt : iter.iter.i < iter.iter.slice.val.length
  · obtain ⟨x, hx, ho, hsl, hi, hc⟩ := hs.1 hlt
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hx
    subst hx
    exact .inr ⟨hlt, ho, hsl, hi, hc⟩
  · have hge : iter.iter.slice.val.length ≤ iter.iter.i := Nat.le_of_not_lt hlt
    exact .inl ⟨hge, hs.2 hge⟩

include hF in
/-- `inductive::check_type_formers` loop (`inductive.rs:1453-1490`): every remaining type former is
certified, all with the sort level of the first family. -/
theorem check_type_formers_loop_ok (np : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)) (ck : check.Checker)
      (params : alloc.vec.Vec U32) (result : U32) (ils : alloc.vec.Vec U32)
      (out : (core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) ×
        check.Checker × alloc.vec.Vec U32),
      inductive.check_type_formers_loop iter ck np params result ils = ok out →
      ∀ (G : Ghost) (Δ : Ctx) (ul : Lvl), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        ck.en.«meta».val = [] →
        (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i, ind.d.ty.val < arenaLen ck.en.t.scope.nodes) →
        ∀ pqs, OpenedRun ck.en.t.scope.nodes ck.en.locals params.val pqs → TeleScoped (fun _ => False) pqs →
        (0 < iter.count.val → ValueFree ck.en.locals pqs) →
        (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i, RawScoped ck.en.t.scope.nodes ind.d.ty (fun _ => False)) →
        (iter.count.val = 0 → params.val = []) → (0 < iter.count.val → params.val.length = np.val) →
        LvlEval (arenaCell ck.en.t.u.levels) result ul → GadgetsInv ck.en.t rows ck.gadgets →
        ∀ res ils', out.1 = .Ok (res, ils') →
          ∃ G' ul', QuotePost rows G Δ ck.en out.2.1.en G' ∧ (0 < iter.count.val → ul' = ul) ∧
            LvlEval (arenaCell out.2.1.en.t.u.levels) res ul' ∧
            (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i,
              FormerCert (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2 np.val
                ind.d.ty (np.val + ind.indices.val) ul') ∧
            (∃ pqs', OpenedRun out.2.1.en.t.scope.nodes out.2.1.en.locals out.2.2.val pqs' ∧
              TeleScoped (fun _ => False) pqs') ∧
            params.val <+: out.2.2.val ∧
            GadgetsInv out.2.1.en.t rows out.2.1.gadgets ∧ (∀ g, ck.gadgets = some g → out.2.1.gadgets = some g) ∧
            ((0 < iter.count.val ∨ iter.iter.slice.val.drop iter.iter.i ≠ []) → out.2.2.val.length = np.val) ∧
            ils'.val.length = ils.val.length + (iter.iter.slice.val.drop iter.iter.i).length ∧
            ∀ S, NamesFresh (engineWorld ck.en) S →
              (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i, RawNamed ck.en.t.scope.nodes ind.d.ty S) →
              (0 < iter.count.val → ParamsAhead ck.en.t.scope.nodes ck.en.locals S (fun _ => False) params.val) →
              ∀ j (hj : iter.iter.i + j < iter.iter.slice.val.length), ∃ xs,
                xs.length = np.val + (iter.iter.slice.val[iter.iter.i + j]'hj).indices.val ∧
                FormerCertClean (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2
                  (fun c => S c = false) (iter.iter.slice.val[iter.iter.i + j]'hj).d.ty np.val xs ul' ∧
                (∀ k (hk : k < xs.length) xi, arenaCell out.2.1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
                  ∀ ty val, out.2.1.en.locals.val[xi.val]? = some (ty, val) → val = none) ∧
                ∀ k (hk : k < xs.length), BinderPolarity (engineWorld out.2.1.en) G'.locals Δ out.2.1.en
                  out.2.1.gadgets (decide (iter.count.val + j = 0)) np.val k (xs[k]'hk) := by
  partial_induct inductive.check_type_formers_loop
  intro loop ih iter ck params result ils out h0 G Δ ul hinv ho hmeta htys pqs hparams hTP hvf0 hcls hp0 hpn hres hgI res ils'
    hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  rcases enumerate_next_cases' hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl, hi1, hc1⟩
  · cases Result.ok_injective hA
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    refine ⟨G, ul, QuotePost.refl hinv ho, fun _ => rfl, hres, fun ind hind => ?_, ⟨pqs, hparams, hTP⟩,
      List.prefix_refl _, hgI, fun _ h => h, fun h => ?_, by rw [List.drop_eq_nil_of_le hge]; rfl,
      fun _ _ _ _ j hj => absurd hj (by omega)⟩
    · rw [List.drop_eq_nil_of_le hge] at hind
      cases hind
    · rcases h with h | h
      · exact hpn h
      · exact absurd (List.drop_eq_nil_of_le hge) h
  · have hrem : iter.iter.slice.val.drop iter.iter.i =
        iter.iter.slice.val[iter.iter.i] :: iter.iter.slice.val.drop (iter.iter.i + 1) :=
      List.drop_eq_getElem_cons hlt
    have hrem1 : iter1.iter.slice.val.drop iter1.iter.i = iter.iter.slice.val.drop (iter.iter.i + 1) := by
      rw [hsl, hi1]
    have hind : iter.iter.slice.val[iter.iter.i] ∈ iter.iter.slice.val.drop iter.iter.i := by
      rw [hrem]; exact List.mem_cons_self
    have htail : ∀ ind ∈ iter1.iter.slice.val.drop iter1.iter.i, ind ∈ iter.iter.slice.val.drop iter.iter.i := by
      intro ind hm; rw [hrem1] at hm; rw [hrem]; exact List.mem_cons_of_mem _ hm
    obtain ⟨⟨r, ck1⟩, hinf, hB⟩ := bind_eq_ok hA
    cases r with
    | Err _ =>
      cases Result.ok_injective hB
      cases hout
    | Ok _ =>
      obtain ⟨G1, hq1, hck1, τ, u, -, hre1, hre2⟩ := infer_sort_post hF hinv ho hinf
      have hg1 : ck1.gadgets = ck.gadgets := (congrArg check.Checker.gadgets hck1).trans rfl
      obtain ⟨⟨r1, ck2, params1⟩, htel, hC⟩ := bind_eq_ok hB
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hC
        cases hout
      | Ok val =>
        obtain ⟨cnt, tyF, il⟩ := val
        obtain ⟨G2, w, xs, hq2, hcw, hts, hcnt, -, ⟨pqs2, hp2, hsc2, hvf2⟩, hkeep2, hlen2, hpre2, hgI2, hmono2, hbfs2, hpols2, qsF, hqsF,
            hpwF, hvfF, hclean2⟩ :=
          former_tele_ok hF
          hq1.inv hq1.outer (by rw [hq1.meta]; exact hmeta) (hq1.lt ho (htys _ hind)) (hparams.grow hq1.xN hq1.locals)
          (fun hf => hp0 (by simp only [decide_eq_true_eq] at hf; rw [hf]; rfl))
          (fun hf => (hvf0 (by
            simp only [decide_eq_false_iff_not] at hf
            exact Nat.pos_of_ne_zero fun h => hf (UScalar.eq_of_val_eq (by simp [h])))).grow hq1.locals fun q hq => by
              obtain ⟨v, hv⟩ := forall₂_mem_right hparams.1 hq
              exact hv.lt_len)
          (by rw [hg1]; exact hgI.mono hq1.xN hq1.xL) htel
        obtain ⟨ils1, hpush, hD⟩ := bind_eq_ok hC
        have hils : ∀ (o : alloc.vec.Vec U32),
            o.val.length = ils1.val.length + (iter1.iter.slice.val.drop iter1.iter.i).length →
            o.val.length = ils.val.length + (iter.iter.slice.val.drop iter.iter.i).length := fun o ho' => by
          rw [ho', hrem1, Layered.Nbe.vec_push hpush, hrem]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        split at hD
        · obtain ⟨_, _, hD'⟩ := bind_eq_ok hD
          cases Result.ok_injective hD'
          cases hout
        · rename_i hcge
          obtain ⟨i1, hsub, hE⟩ := bind_eq_ok hD
          split at hE
          · obtain ⟨_, _, hE'⟩ := bind_eq_ok hE
            cases Result.ok_injective hE'
            cases hout
          · rename_i hidx
            obtain ⟨⟨r2, ck3⟩, hens, hG⟩ := bind_eq_ok hE
            cases r2 with
            | Err _ =>
              cases Result.ok_injective hG
              cases hout
            | Ok l =>
              obtain ⟨n0, hc0, -⟩ := hts.last_cell
              obtain ⟨G3, s, hq3, hck3, hcs, hscert, hslt, hsclw⟩ := ensure_sort_ok hF hq2.inv hq2.outer
                (arenaCell_some_lt hq2.outer.store.terms.nodesWF hc0) hens
              obtain ⟨ul1, hul1⟩ : ∃ ul1, LvlEval (arenaCell ck3.en.t.u.levels) l ul1 := by
                obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hq3.inv.world.levelDefined s l hcs)
                exact ⟨x, engineWorld_level.mp hx⟩
              have hq13 := (hq1.trans hq2).trans hq3
              have hg3 : ck3.gadgets = ck2.gadgets := (congrArg check.Checker.gadgets hck3).trans rfl
              have hgI3 : GadgetsInv ck3.en.t rows ck3.gadgets := by rw [hg3]; exact hgI2.mono hq3.xN hq3.xL
              have hmono3 : ∀ g, ck.gadgets = some g → ck3.gadgets = some g := fun g0 h0 =>
                hg3.trans (hmono2 g0 (hg1.trans h0))
              have hge : np.val ≤ cnt.val := Nat.le_of_not_lt hcge
              have hlen : xs.length = np.val + (iter.iter.slice.val[iter.iter.i]).indices.val := by
                have hi1v := usize_sub_val hsub hge
                simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hidx
                rw [hidx] at hi1v
                omega
              have hcert3 : FormerCert (engineWorld ck3.en) G3.locals Δ ck3.en ck3.gadgets params1 np.val
                  (iter.iter.slice.val[iter.iter.i]).d.ty (np.val + (iter.iter.slice.val[iter.iter.i]).indices.val) ul1 :=
                ⟨τ, u, w, xs, tyF, s, l, hre1.mono (hq2.trans hq3).wx (hq2.trans hq3).ghost.locals,
                  hre2.mono (hq2.trans hq3).wx (hq2.trans hq3).ghost.locals,
                  hcw.imp id (·.mono hq3.wx hq3.ghost.locals), hts.mono hq3.wx hq3.ghost.locals hq3.xN, hlen,
                  hscert, hcs, hul1, fun k hk => (hbfs2 k hk).mono hq3.wx hq3.ghost.locals hq3.xN hq3.locals
                    (List.prefix_refl _) (fun g0 h0 => hg3.trans h0), qsF, hqsF.imp fun _ _ hv => hv.grow hq3.xN hq3.locals, hpwF⟩
              have hfirst : decide (iter.count = 0#usize) = decide (iter.count.val = 0) :=
                decide_eq_decide.mpr ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simp [h])⟩
              have hpos : decide (iter.count = 0#usize) = false → 0 < iter.count.val := fun hf => by
                simp only [decide_eq_false_iff_not] at hf
                exact Nat.pos_of_ne_zero fun h => hf (UScalar.eq_of_val_eq (by simp [h]))
              have hclean3 : ∀ S, NamesFresh (engineWorld ck.en) S →
                  RawNamed ck.en.t.scope.nodes (iter.iter.slice.val[iter.iter.i]).d.ty S →
                  (0 < iter.count.val → ParamsAhead ck.en.t.scope.nodes ck.en.locals S (fun _ => False) params.val) →
                  FormerCertClean (engineWorld ck3.en) G3.locals Δ ck3.en ck3.gadgets params1 (fun c => S c = false)
                    (iter.iter.slice.val[iter.iter.i]).d.ty np.val xs ul1 ∧
                  ParamsAhead ck3.en.t.scope.nodes ck3.en.locals S (fun _ => False) params1.val := by
                intro S hfr hN hPA
                have hfr1 := hfr.engine ho.env hq1.env hq1.known hq1.xN
                obtain ⟨hwc, hTSC, hRF, hNF, hLF, hLNF, hPA2⟩ := hclean2 S hfr1
                  ((hcls _ hind).mono hq1.xN fun _ h => h) (hN.mono hq1.xN)
                  (fun hf => (hpn (hpos hf)).le) (fun hf => (hPA (hpos hf)).grow hq1.xN hq1.locals)
                have hfr2 := hfr1.engine hq1.outer.env hq2.env hq2.known hq2.xN
                have hFlt : ∀ i, addQs (fun _ => False) qsF i → i < ck2.en.locals.val.length := fun i hi => by
                  rcases hi with hi | ⟨q, hq, rfl⟩
                  · exact hi.elim
                  · obtain ⟨v, hv⟩ := forall₂_mem_right hqsF hq
                    exact hv.lt_len
                obtain ⟨rs, hrs, hns⟩ := hq3.named hsclw hslt hq2.outer hfr2 hFlt hLF hLNF hRF hNF
                obtain ⟨rf, hrf, hnf⟩ := hNF.mono hq3.xN
                have hok2 := hq2.outer.store
                have hxW : ∀ e n, (engineWorld ck2.en).node e = some n → (engineWorld ck3.en).node e = some n :=
                  fun e n h => hq3.xN _ _ h
                refine ⟨⟨τ, u, w, tyF, s, l, hre1.mono (hq2.trans hq3).wx (hq2.trans hq3).ghost.locals,
                  hre2.mono (hq2.trans hq3).wx (hq2.trans hq3).ghost.locals, ?_,
                  TeleStepsClean.mono hq3.wx hq3.ghost.locals hq3.xN (fun _ => rfl) (fun _ => rfl) hok2.terms.nodesWF
                    hok2.terms.decodes hTSC,
                  hscert.imp id fun h => ⟨h, fun c hc => hc.elim
                    (fun hc => hnf c (constIn_of_cTermNames (fun _ => rfl) hc hrf))
                    (fun hc => hns c (constIn_of_cTermNames (fun _ => rfl) hc hrs))⟩,
                  hcs, hul1, fun k hk => (hbfs2 k hk).mono hq3.wx hq3.ghost.locals hq3.xN hq3.locals
                    (List.prefix_refl _) (fun g0 h0 => hg3.trans h0),
                  ⟨qsF, hqsF.imp fun _ _ hv => hv.grow hq3.xN hq3.locals, hpwF⟩, fun k hk => ?_⟩, ?_⟩
                · rcases hwc with h | ⟨hc, hf, hnm⟩
                  · exact .inl h
                  · obtain ⟨nw, hcw⟩ := hTSC.start_cell
                    obtain ⟨rw, hrw⟩ := hok2.terms.decodes w (arenaCell_some_lt hok2.terms.nodesWF hcw)
                    exact .inr ⟨hc.mono hq3.wx hq3.ghost.locals, fun i hi => hf i (cTermFrees_back hxW (fun _ => rfl) hi hrw),
                      fun c hc' => hnm c (cTermNames_back hxW (fun _ => rfl) hc' hrw)⟩
                · have hlen' : (xs.map (·.1)).length = qsF.length := hqsF.length_eq
                  have hget : ∀ j (hj : j < xs.length), arenaCell ck3.en.t.scope.nodes (xs[j]'hj).1.val =
                      some (.Free (qsF[j]'(by rw [← hlen']; simpa using hj)).1) := fun j hj => by
                    obtain ⟨_, _, hc, -, -⟩ := hqsF.get (i := j) (by simpa using hj) (by rw [← hlen']; simpa using hj)
                    simpa using hq3.xN _ _ hc
                  refine ⟨_, hget k hk, fun j hj xj hcj => ?_⟩
                  rw [hget j (Nat.lt_trans hj hk)] at hcj
                  cases hcj
                  exact fun h => absurd (hpwF j k _ _ hj) (by rw [h]; exact Nat.lt_irrefl _)
                · by_cases h0 : iter.count.val = 0
                  · have hf : decide (iter.count = 0#usize) = true := by
                      simp only [decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simp [h0])
                    exact (hPA2 hf).grow hq3.xN hq3.locals
                  · have hf : decide (iter.count = 0#usize) = false := by
                      simp only [decide_eq_false_iff_not]
                      intro h; apply h0; rw [h]; rfl
                    rw [hkeep2 hf]
                    exact (((hPA (by omega)).grow hq1.xN hq1.locals).grow hq2.xN hq2.locals).grow hq3.xN hq3.locals
              have hltF : ∀ q ∈ qsF, q.1.val < ck2.en.locals.val.length := fun q hq => by
                obtain ⟨v, hv⟩ := forall₂_mem_right hqsF hq
                exact hv.lt_len
              have hvfF3 : ValueFree ck3.en.locals qsF := hvfF.grow hq3.locals hltF
              have hvf3 : ValueFree ck3.en.locals pqs2 := by
                have hlt2 : ∀ q ∈ pqs2, q.1.val < ck2.en.locals.val.length := fun q hq => by
                  obtain ⟨v, hv⟩ := forall₂_mem_right hp2.1 hq
                  exact hv.lt_len
                by_cases h0 : iter.count.val = 0
                · have hf : decide (iter.count = 0#usize) = true := by
                    simp only [decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simp [h0])
                  exact (hvf2 hf).grow hq3.locals hlt2
                · have hf : decide (iter.count = 0#usize) = false := by
                    simp only [decide_eq_false_iff_not]
                    intro h; apply h0; rw [h]; rfl
                  have hpq : pqs2 = pqs := by
                    rw [hkeep2 hf] at hp2
                    exact forall₂_varOK_functional hp2.1 (hparams.grow (hq1.xN.trans hq2.xN) (hq1.trans hq2).locals).1
                  rw [hpq]
                  exact (hvf0 (by omega)).grow (hq13.locals) fun q hq => by
                    obtain ⟨v, hv⟩ := forall₂_mem_right hparams.1 hq
                    exact hv.lt_len
              have hcount1 : 0 < iter1.count.val := by rw [hc1]; omega
              have hlenP : params1.val.length = np.val := by
                by_cases h0 : iter.count.val = 0
                · have hf : decide (iter.count = 0#usize) = true := by
                    simp only [decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simp [h0])
                  rw [hlen2 hf, hp0 h0]
                  simp only [List.length_nil, Nat.zero_add]
                  omega
                · have hf : decide (iter.count = 0#usize) = false := by
                    simp only [decide_eq_false_iff_not]
                    intro h; apply h0; rw [h]; rfl
                  rw [hkeep2 hf]
                  exact hpn (by omega)
              have hTP2 : TeleScoped (fun _ => False) pqs2 := by
                by_cases h0 : iter.count.val = 0
                · have hf : decide (iter.count = 0#usize) = true := by
                    simp only [decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simp [h0])
                  exact hsc2 hf ((hcls _ hind).mono hq1.xN fun _ h => h)
                · have hf : decide (iter.count = 0#usize) = false := by
                    simp only [decide_eq_false_iff_not]
                    intro h; apply h0; rw [h]; rfl
                  have hpq : pqs2 = pqs := by
                    rw [hkeep2 hf] at hp2
                    exact forall₂_varOK_functional hp2.1 (hparams.grow (hq1.xN.trans hq2.xN) (hq1.trans hq2).locals).1
                  rw [hpq]
                  exact hTP
              split at hG
              · rename_i h0c
                obtain ⟨G4, ul', hq4, hul', hres', hall, hpF, hpreF, hgIF, hmonoF, hlenF, hilsF, hallC⟩ :=
                  ih iter1 ck3 params1 l ils1 out hG G3 Δ ul1 hq3.inv hq3.outer (by rw [hq13.meta]; exact hmeta)
                    (fun ind hm => hq13.lt ho (htys ind (htail ind hm))) pqs2 (hp2.grow hq3.xN hq3.locals) hTP2
                    (fun _ => hvf3)
                    (fun ind hm => (hcls ind (htail ind hm)).mono hq13.xN fun _ h => h)
                    (fun h => absurd h (by omega)) (fun _ => hlenP) hul1 hgI3 res ils' hout
                have hu := hul' hcount1
                subst hu
                refine ⟨G4, ul', hq13.trans hq4, fun hc => ?_, hres', fun ind hm => ?_, hpF, hpre2.trans hpreF,
                  hgIF, fun g0 h0 => hmonoF g0 (hmono3 g0 h0), fun _ => hlenF (.inl hcount1), hils _ hilsF,
                  fun S hfr hNs hPA j hj => ?_⟩
                · rw [h0c] at hc; simp at hc
                · rw [hrem] at hm
                  rcases List.mem_cons.mp hm with rfl | hm
                  · exact hcert3.mono hq4.wx hq4.ghost.locals hq4.xN hq4.xL hq4.locals hpreF hmonoF
                  · exact hall ind (by rw [hrem1]; exact hm)
                · obtain ⟨hcc, hPA3⟩ := hclean3 S hfr (hNs _ hind) hPA
                  cases j with
                  | zero =>
                    simp only [Nat.add_zero]
                    rw [← hfirst]
                    exact ⟨xs, hlen, hcc.mono hq4.wx hq4.ghost.locals hq4.xN hq4.xL hq4.locals hpreF hmonoF hq3.outer.store,
                      binders_valueFree (hqsF.imp fun _ _ hv => (hv.grow hq3.xN hq3.locals).grow hq4.xN hq4.locals)
                        (hvfF3.grow hq4.locals fun q hq => lt_of_lt_of_le (hltF q hq) hq3.locals_le),
                      fun k hk => ((hpols2 k hk).mono hq3.wx hq3.ghost.locals hq3.xN hq3.locals
                        (fun g0 h0 => hg3.trans h0)).mono hq4.wx hq4.ghost.locals hq4.xN hq4.locals hmonoF⟩
                  | succ j =>
                    have hj1 : iter1.iter.i + j < iter1.iter.slice.val.length := by rw [hsl, hi1]; omega
                    obtain ⟨xs', hl', hc', hv', hp'⟩ := hallC S (hfr.engine ho.env hq13.env hq13.known hq13.xN)
                      (fun ind' hm' => (hNs ind' (htail ind' hm')).mono hq13.xN) (fun _ => hPA3) j hj1
                    have hidx : iter1.iter.i + j = iter.iter.i + (j + 1) := by rw [hi1]; omega
                    have he : iter1.iter.slice.val[iter1.iter.i + j]'hj1 =
                        iter.iter.slice.val[iter.iter.i + (j + 1)]'hj := by simp only [hsl, hidx]
                    have hfe : iter1.count.val + j = iter.count.val + (j + 1) := by rw [hc1]; omega
                    rw [he] at hl' hc'
                    rw [hfe] at hp'
                    exact ⟨xs', hl', hc', hv', hp'⟩
              · obtain ⟨b, hle, hH⟩ := bind_eq_ok hG
                cases b with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hH
                  obtain ⟨_, _, hH'⟩ := bind_eq_ok hH
                  cases Result.ok_injective hH'
                  cases hout
                | true =>
                  simp only [↓reduceIte] at hH
                  have hresM := hq13.lvl hres
                  have hu1 : ul1 = ul := by
                    unfold universe.Terms.level_eq term.Universes.level_eq at hle
                    exact verified_universe_equivalent_sound_lvlEval hq3.outer.levels.mem hul1 hresM hle
                  subst hu1
                  obtain ⟨G4, ul', hq4, hul', hres', hall, hpF, hpreF, hgIF, hmonoF, hlenF, hilsF, hallC⟩ :=
                    ih iter1 ck3 params1 result ils1 out hH G3 Δ ul1 hq3.inv hq3.outer (by rw [hq13.meta]; exact hmeta)
                      (fun ind hm => hq13.lt ho (htys ind (htail ind hm))) pqs2 (hp2.grow hq3.xN hq3.locals) hTP2
                    (fun _ => hvf3)
                      (fun ind hm => (hcls ind (htail ind hm)).mono hq13.xN fun _ h => h)
                      (fun h => absurd h (by omega)) (fun _ => hlenP) hresM hgI3 res ils' hout
                  have hu := hul' hcount1
                  subst hu
                  refine ⟨G4, ul', hq13.trans hq4, fun _ => rfl, hres', fun ind hm => ?_, hpF, hpre2.trans hpreF,
                    hgIF, fun g0 h0 => hmonoF g0 (hmono3 g0 h0), fun _ => hlenF (.inl hcount1), hils _ hilsF,
                    fun S hfr hNs hPA j hj => ?_⟩
                  · rw [hrem] at hm
                    rcases List.mem_cons.mp hm with rfl | hm
                    · exact hcert3.mono hq4.wx hq4.ghost.locals hq4.xN hq4.xL hq4.locals hpreF hmonoF
                    · exact hall ind (by rw [hrem1]; exact hm)
                  · obtain ⟨hcc, hPA3⟩ := hclean3 S hfr (hNs _ hind) hPA
                    cases j with
                    | zero =>
                      simp only [Nat.add_zero]
                      rw [← hfirst]
                      exact ⟨xs, hlen, hcc.mono hq4.wx hq4.ghost.locals hq4.xN hq4.xL hq4.locals hpreF hmonoF hq3.outer.store,
                        binders_valueFree (hqsF.imp fun _ _ hv => (hv.grow hq3.xN hq3.locals).grow hq4.xN hq4.locals)
                          (hvfF3.grow hq4.locals fun q hq => lt_of_lt_of_le (hltF q hq) hq3.locals_le),
                        fun k hk => ((hpols2 k hk).mono hq3.wx hq3.ghost.locals hq3.xN hq3.locals
                          (fun g0 h0 => hg3.trans h0)).mono hq4.wx hq4.ghost.locals hq4.xN hq4.locals hmonoF⟩
                    | succ j =>
                      have hj1 : iter1.iter.i + j < iter1.iter.slice.val.length := by rw [hsl, hi1]; omega
                      obtain ⟨xs', hl', hc', hv', hp'⟩ := hallC S (hfr.engine ho.env hq13.env hq13.known hq13.xN)
                        (fun ind' hm' => (hNs ind' (htail ind' hm')).mono hq13.xN) (fun _ => hPA3) j hj1
                      have hidx : iter1.iter.i + j = iter.iter.i + (j + 1) := by rw [hi1]; omega
                      have he : iter1.iter.slice.val[iter1.iter.i + j]'hj1 =
                          iter.iter.slice.val[iter.iter.i + (j + 1)]'hj := by simp only [hsl, hidx]
                      have hfe : iter1.count.val + j = iter.count.val + (j + 1) := by rw [hc1]; omega
                      rw [he] at hl' hc'
                      rw [hfe] at hp'
                      exact ⟨xs', hl', hc', hv', hp'⟩


include hF in
/-- `inductive::check_type_formers` (`inductive.rs:1453-1490`): every type former of the block is
certified, all with the sort level the result denotes. -/
theorem check_type_formers_ok {G : Ghost} {Δ : Ctx} {ck : check.Checker} {inds : Slice inductive.Ind}
    {np : Usize} {params : alloc.vec.Vec U32}
    {out : (core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) ×
      check.Checker × alloc.vec.Vec U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (htys : ∀ ind ∈ inds.val, ind.d.ty.val < arenaLen ck.en.t.scope.nodes)
    (hcls : ∀ ind ∈ inds.val, RawScoped ck.en.t.scope.nodes ind.d.ty (fun _ => False))
    (hparams : params.val = []) (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (h : inductive.check_type_formers ck inds np params = ok out) :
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
  unfold inductive.check_type_formers at h
  obtain ⟨it, hit, hA⟩ := bind_eq_ok h
  obtain ⟨it2, hit2, hB⟩ := bind_eq_ok hA
  simp only [core.slice.Slice.iter] at hit
  cases Result.ok_injective hit
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at hit2
  cases Result.ok_injective hit2
  obtain ⟨G', ul', hq, -, hres, hall, hpF, -, hgIF, hmonoF, hlenF, hilsF, hallC⟩ :=
    check_type_formers_loop_ok hF np _ ck params 0#u32 _ out hB
    G Δ Lvl.zero hinv ho hmeta (fun ind hm => htys ind (by simpa using hm)) [] (by rw [hparams]; exact ⟨.nil, .nil⟩)
    trivial (fun h => by simp at h) (fun ind hm => hcls ind (by simpa using hm)) (fun _ => hparams) (fun h => by simp at h) (.zero ho.levels.zeroAt0) hgI res ils hout
  exact ⟨G', ul', hq, hres, fun ind hm => hall ind (by simpa using hm), hpF, hgIF, hmonoF,
    fun hne => hlenF (.inr (by simpa using hne)), by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using hilsF,
    fun S hfr hN s hs => by
      simpa using hallC S hfr (fun ind' hm' => hN ind' (by simpa using hm')) (fun h => by simp at h) s
        (by simpa using hs)⟩

#print axioms check_type_formers_ok

#print axioms ensure_sort_ok

end Layered.Check
