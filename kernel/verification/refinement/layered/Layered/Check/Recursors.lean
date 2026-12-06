import Layered.Check.Ctors

/-!
# Recursor Declarations (`inductive.rs`: `recursor_declarations`)

The recursors of a block are built in a fresh local context: the block's parameters are opened as
checker locals by `binder_locals`, then the motives, the minor premises and the declarations follow.
Each phase keeps the checker invariant and opens handles that are checker locals with increasing
indices.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

include hF in
/-- `Checker::pi` (`check.rs`): an accepted call reduces `e` to a Π node `w`, which is `e` or a certified
reduct of it. -/
theorem checker_pi_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w a b : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < arenaLen ck.en.t.scope.nodes) (h : check.Checker.pi ck e = ok (.Ok (w, a, b), ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      arenaCell ck'.en.t.scope.nodes w.val = some (.Pi a b) ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) ∧
      ∀ F, (∀ i, F i → i < ck.en.locals.val.length) → LocalsScoped ck.en.t.scope.nodes ck.en.locals.val F →
        RawScoped ck.en.t.scope.nodes e F → RawScoped ck'.en.t.scope.nodes w F := by
  unfold check.Checker.pi at h
  obtain ⟨⟨r0, ck1⟩, hw, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok w0 =>
    obtain ⟨G1, hq, hck, hlt, hc, hcl⟩ := checker_whnf_ok hF hinv ho he hw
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
    | Pi a0 b0 =>
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h'
      exact ⟨G1, hq, hck, hcell, hc, fun F hF hL hR => hq.scoped hcl hlt hF hL hR⟩
    | _ =>
      all_goals
        unwind h
        all_goals cases (Prod.mk.inj (Result.ok_injective h)).1

/-- `Checker::is_whnf` accepts a Π node. -/
theorem is_whnf_pi {ck : check.Checker} {e a b : U32} (hw : InMemoryArenaWF ck.en.t.scope.nodes)
    (hc : arenaCell ck.en.t.scope.nodes e.val = some (.Pi a b)) : check.Checker.is_whnf ck e = ok true := by
  have hi : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ck.en.t.scope.nodes (UScalar.cast .Usize e) =
      ok (.Pi a b) := arena_index_of_cell hw (by rw [cast_usize_val]; exact hc)
  unfold check.Checker.is_whnf term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  simp only [lift, bind_ok, hi]

/-- `Checker::whnf` keeps a Π node: `Checker::reduce` returns a term `is_whnf` accepts unchanged. -/
theorem checker_whnf_pi {ck ck' : check.Checker} {e w a b : U32} (hw : InMemoryArenaWF ck.en.t.scope.nodes)
    (hc : arenaCell ck.en.t.scope.nodes e.val = some (.Pi a b))
    (h : check.Checker.whnf ck e = ok (.Ok w, ck')) : w = e := by
  simp only [check.Checker.whnf, check.Checker.reduce, is_whnf_pi hw hc, bind_ok, ↓reduceIte] at h
  obtain ⟨⟨r1, ck2⟩, -, h⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    have h' := (Prod.mk.inj (Result.ok_injective h)).1
    simp only [core.result.Result.Ok.injEq] at h'
    exact h'.symm

/-- `Checker::pi` keeps a Π node. -/
theorem checker_pi_literal {ck ck' : check.Checker} {e w a b a' b' : U32}
    (hw : InMemoryArenaWF ck.en.t.scope.nodes) (hc : arenaCell ck.en.t.scope.nodes e.val = some (.Pi a' b'))
    (h : check.Checker.pi ck e = ok (.Ok (w, a, b), ck')) : w = e := by
  unfold check.Checker.pi at h
  obtain ⟨⟨r, ck1⟩, hwh, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    rw [← checker_whnf_pi hw hc hwh]
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    cases n with
    | Pi a0 b0 =>
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      exact h'.1.1.symm
    | _ =>
      all_goals
        unwind h
        all_goals cases (Prod.mk.inj (Result.ok_injective h)).1

/-- A Π peel step reduces `e` to the Π node `w`: `e` itself when it is a Π node, otherwise a certified
reduct. -/
def PiStep (W : World) (T : LocalTable) (Δ : Ctx) (nodes : Nat → Option expr_ast.Node) (e w : U32) : Prop :=
  w = e ∨ (WhnfCert W T Δ e w ∧ ∃ n, nodes e.val = some n ∧ ∀ a b, n ≠ .Pi a b)

theorem PiStep.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {a b : verified_arena.Arena expr_ast.Node}
    {e w : U32} (h : PiStep W T Δ (arenaCell a) e w) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends a b) : PiStep W' T' Δ (arenaCell b) e w :=
  h.imp id fun h => ⟨h.1.mono hX hg, h.2.imp fun _ hn' => ⟨hn _ _ hn'.1, hn'.2⟩⟩

/-- A checker step reducing `e` to `w`, `e` itself on a Π node, is a `PiStep` once `e`'s node is known. -/
theorem PiStep.of_cert {W : World} {T : LocalTable} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node} {e w : U32}
    (hcell : ∃ n, nodes e.val = some n) (hwc : w = e ∨ WhnfCert W T Δ e w)
    (hlit : ∀ a b, nodes e.val = some (.Pi a b) → w = e) : PiStep W T Δ nodes e w := by
  obtain ⟨n, hn⟩ := hcell
  by_cases hP : ∃ a b, n = .Pi a b
  · obtain ⟨a, b, rfl⟩ := hP
    exact .inl (hlit a b hn)
  · exact hwc.imp id fun hc => ⟨hc, n, hn, fun a b h => hP ⟨a, b, h⟩⟩

/-- How a walk peels Π binders, opening a local for each: each step reduces the current term to a Π
node (`PiStep`), opens the local `q` at the domain stripped of the annotations of the gadgets `gs` the checker
holds, and instantiates the body at it. -/
inductive PiPeel (W : World) (T : LocalTable) (Δ : Ctx) (nodes : Nat → Option expr_ast.Node)
    (gs : Option inductive.Gadgets) : U32 → List (U32 × RawTerm) → U32 → Prop
  | nil {e : U32} : PiPeel W T Δ nodes gs e [] e
  | cons {e w a b e1 e' : U32} {ra rb : RawTerm} {q : U32 × RawTerm} {ps : List (U32 × RawTerm)} :
      PiStep W T Δ nodes e w → nodes w.val = some (.Pi a b) → RawTermDenotes nodes a ra →
      (∃ g, gs = some g ∧ Unannotates g.unary.val g.binary.val ra q.2) → RawTermDenotes nodes b rb →
      RawTermDenotes nodes e1 (rb.substOne (.free q.1) 0) → PiPeel W T Δ nodes gs e1 ps e' →
      PiPeel W T Δ nodes gs e (q :: ps) e'

theorem PiPeel.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {a b : verified_arena.Arena expr_ast.Node}
    {gs gs' : Option inductive.Gadgets} {e e' : U32} {ps : List (U32 × RawTerm)}
    (h : PiPeel W T Δ (arenaCell a) gs e ps e')
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T') (hn : ArenaExtends a b)
    (hgs : ∀ g, gs = some g → gs' = some g) :
    PiPeel W' T' Δ (arenaCell b) gs' e ps e' := by
  induction h with
  | nil => exact .nil
  | cons hw hc hra hun hrb he1 _ ih =>
    obtain ⟨g, hg0, hU⟩ := hun
    exact .cons (hw.mono hX hg hn) (hn _ _ hc) (hra.mono hn) ⟨g, hgs g hg0, hU⟩ (hrb.mono hn) (he1.mono hn) ih

/-- How a walk instantiates Π binders at given locals: each step reduces the current term to a Π node
(`PiStep`) and instantiates the body at the local `q`. -/
inductive InstPis (W : World) (T : LocalTable) (Δ : Ctx) (nodes : Nat → Option expr_ast.Node) :
    U32 → List (U32 × RawTerm) → U32 → Prop
  | nil {e : U32} : InstPis W T Δ nodes e [] e
  | cons {e w a b e1 e' : U32} {rb : RawTerm} {q : U32 × RawTerm} {ps : List (U32 × RawTerm)} :
      PiStep W T Δ nodes e w → nodes w.val = some (.Pi a b) → RawTermDenotes nodes b rb →
      RawTermDenotes nodes e1 (rb.substOne (.free q.1) 0) → InstPis W T Δ nodes e1 ps e' →
      InstPis W T Δ nodes e (q :: ps) e'

theorem InstPis.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {a b : verified_arena.Arena expr_ast.Node}
    {e e' : U32} {ps : List (U32 × RawTerm)} (h : InstPis W T Δ (arenaCell a) e ps e')
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T') (hn : ArenaExtends a b) :
    InstPis W' T' Δ (arenaCell b) e ps e' := by
  induction h with
  | nil => exact .nil
  | cons hw hc hrb he1 _ ih =>
    exact .cons (hw.mono hX hg hn) (hn _ _ hc) (hrb.mono hn) (he1.mono hn) ih

include hF in
/-- `inductive::binder_locals` loop (`inductive.rs:1461-1469`): an accepted walk opens one checked
local per peeled Π binder, at the binder's domain stripped of gadget annotations, and instantiates the
body at it. The new handles are fresh locals with increasing indices. -/
theorem binder_locals_loop_ok :
    ∀ (iter : core.ops.range.Range Usize) (c : check.Checker) (ty : U32) (locals : alloc.vec.Vec U32)
      (out : (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.binder_locals_loop iter c ty locals = ok out →
      ∀ vs ck', out = (.Ok vs, ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      ty.val < arenaLen c.en.t.scope.nodes → GadgetsInv c.en.t rows c.gadgets →
      ∀ qs, OpenedRun c.en.t.scope.nodes c.en.locals locals.val qs →
      ∃ G' qs', QuotePost rows G Δ c.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
        GadgetsInv ck'.en.t rows ck'.gadgets ∧ (∀ g, c.gadgets = some g → ck'.gadgets = some g) ∧
        OpenedRun ck'.en.t.scope.nodes ck'.en.locals vs.val (qs ++ qs') ∧
        (∀ q ∈ qs', c.en.locals.val.length ≤ q.1.val) ∧
        (∃ e', PiPeel (engineWorld ck'.en) G'.locals Δ (arenaCell ck'.en.t.scope.nodes) ck'.gadgets ty qs' e' ∧
          ∀ F, (∀ i, F i → i < c.en.locals.val.length) → LocalsScoped c.en.t.scope.nodes c.en.locals.val F →
            RawScoped c.en.t.scope.nodes ty F → TeleScoped F qs' ∧
              RawScoped ck'.en.t.scope.nodes e' (addQs F qs') ∧
              LocalsScoped ck'.en.t.scope.nodes ck'.en.locals.val (addQs F qs')) ∧
        qs'.length = iter.«end».val - iter.start.val := by
  partial_induct inductive.binder_locals_loop
  intro loop ih iter c ty locals out h vs ck' hout G Δ hinv ho hmeta hty hgI qs hopen
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  have hrange := range_next_cases hnext
  cases o with
  | none =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rcases hrange with ⟨hge, -, -⟩ | ⟨-, hso, -⟩
    · exact ⟨G, [], QuotePost.refl hinv ho, hmeta, hgI, fun _ h => h, by simpa using hopen,
        fun _ hq => (by cases hq),
        ⟨ty, .nil, fun F _ hL hR => ⟨trivial, by rw [addQs_nil]; exact hR, by rw [addQs_nil]; exact hL⟩⟩,
        (by simp; omega)⟩
    · cases hso
  | some _ =>
    obtain ⟨hlt, hs1, he1⟩ : iter.start.val < iter.«end».val ∧ iter1.start.val = iter.start.val + 1 ∧
        iter1.«end» = iter.«end» := by
      rcases hrange with ⟨-, hso, -⟩ | ⟨hlt, -, hs1, he1⟩
      · cases hso
      · exact ⟨hlt, hs1, he1⟩
    obtain ⟨⟨r, ck⟩, hpi, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨binder, a, b⟩ := val
      obtain ⟨G1, hq1, hck, hcell, hwc, hsc1⟩ := checker_pi_ok hF hinv ho hty hpi
      have hstep : PiStep (engineWorld ck.en) G1.locals Δ (arenaCell c.en.t.scope.nodes) ty binder :=
        PiStep.of_cert (arenaCell_of_lt ho.store.terms.nodesWF hty) hwc
          fun _ _ hc => checker_pi_literal ho.store.terms.nodesWF hc hpi
      have hm1 : ck.en.«meta».val = [] := by rw [hq1.meta]; exact hmeta
      obtain ⟨rbd, hrbd⟩ := hq1.outer.decodes (arenaCell_some_lt hq1.outer.store.terms.nodesWF hcell)
      obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hrbd
      obtain ⟨⟨a1, ckU⟩, hun, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hgI1 : GadgetsInv ck.en.t rows ck.gadgets := hgI.of_eq (by rw [hck]) hq1.xN hq1.xL
      obtain ⟨g, rfl, hsome, hgg, hunr⟩ := unannotated_gadgets hq1.outer.env.table hq1.outer.store.terms.nodesWF
        hq1.outer.levels.mem hgI1 hun
      obtain ⟨ra1, hra1, hUn⟩ := hunr ra hra
      obtain ⟨⟨r1, ck2⟩, hcl, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r1 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val1 =>
        obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, hg2, G2, hq2, hm2, -⟩ :=
          checked_local_ok hF (ck := { ck with gadgets := some g }) hq1.inv hq1.outer hm1 hcl
        have hq2' : QuotePost rows G1 Δ ck.en ck2.en G2 := hq2
        have hloc2' : ck2.en.locals.val = ck.en.locals.val ++ [(a1, none)] := hloc2
        have hxlen' : x.val = ck.en.locals.val.length := hxlen
        have hg2' : ck2.gadgets = some g := hg2
        obtain ⟨locals1, hpush, h⟩ := bind_eq_ok h
        obtain ⟨⟨ty1, t⟩, hsub, h⟩ := bind_eq_ok h
        try simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨hq3, hr3⟩ := subst_post hF hq2'.inv hq2'.outer hm2 (by rw [hloc2']; simp)
          (hrb.mono hx2) (.free hcellx) hsub
        have hq13 := (hq1.trans hq2').trans hq3
        have hlocx : ck2.en.locals.val[x.val]? = some (a1, none) := by rw [hloc2', hxlen']; simp
        have hvx : VarOK ck2.en.t.scope.nodes ck2.en.locals val1 (x, ra1) :=
          ⟨a1, none, hcellx, hlocx, hra1.mono hx2⟩
        have hcl0 : c.en.locals.val.length ≤ ck.en.locals.val.length := by
          obtain ⟨ad, had⟩ := hq1.locals
          rw [had]; simp
        have hrun1 : OpenedRun t.scope.nodes ck2.en.locals locals1.val (qs ++ [(x, ra1)]) := by
          rw [Layered.Nbe.vec_push hpush]
          refine ((hopen.grow (hq1.xN.trans hq2'.xN) (hq1.trans hq2').locals).push hvx ?_).grow hq3.xN
            ⟨[], by simp⟩
          intro p hp
          obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hp
          have := hv.lt_len
          rw [hxlen']
          omega
        obtain ⟨n1, hn1⟩ := rtd_cell hr3
        have hq23 := hq2'.trans hq3
        obtain ⟨G', qs', hqR, hmR, hgR, hstabR, hrunR, hfresh, ⟨e', hpeel, hscR⟩, hlenR⟩ :=
          ih _ _ _ _ _ h vs ck' rfl G2 Δ hq3.inv hq3.outer hm2 (arenaCell_some_lt hq3.outer.store.terms.nodesWF hn1)
            (hgg.of_eq hg2' hq23.xN hq23.xL) _ hrun1
        have hqK := hq23.trans hqR
        have hgK : ck'.gadgets = some g := hstabR g hg2'
        refine ⟨G', (x, ra1) :: qs', hq13.trans hqR, hmR, hgR, fun g0 hg0 => ?_, by simpa using hrunR,
          fun q hq => ?_,
          ⟨e', .cons (hstep.mono hqK.wx hqK.ghost.locals (hq1.xN.trans hqK.xN)) (hqK.xN _ _ hcell)
            (hra.mono hqK.xN) ⟨g, hgK, hUn⟩ (hrb.mono hqK.xN) (hr3.mono hqR.xN) hpeel, fun F hF hL hR => ?_⟩, ?_⟩
        rotate_left 2
        · -- the opened domain mentions the allowed locals, the instantiated body also the new local
          have hpi := (hsc1 F hF hL hR).of_raw hrbd
          have hra1F : ∀ i, FreeIn i ra1 → F i.val := fun i hi => hpi i (.inl (freeIn_unannotates hUn hi))
          have hFx : ∀ i, F i → i < ck.en.locals.val.length := fun i hi => lt_of_lt_of_le (hF i hi) hcl0
          have hF2 : ∀ i, (F i ∨ i = x.val) → i < ck2.en.locals.val.length := fun i hi => by
            rw [hloc2']
            rcases hi with hi | rfl
            · have := hFx i hi; simp; omega
            · rw [hxlen']; simp
          have hL2 : LocalsScoped ck2.en.t.scope.nodes ck2.en.locals.val (fun i => F i ∨ i = x.val) := by
            have hpush := (hL.grow hq1.xN hq1.locals hF).push hFx ⟨ra1, hra1, hra1F⟩
            rw [← hxlen', ← hloc2'] at hpush
            exact hpush.grow hx2 ⟨[], by simp⟩ (fun i hi => hF2 i hi)
          have hR3 : RawScoped t.scope.nodes ty1 (fun i => F i ∨ i = x.val) := ⟨_, hr3, fun i hi => by
            rcases freeIn_substBlock hi with h | ⟨a, ha, h⟩
            · exact .inl (hpi i (.inr h))
            · simp only [List.mem_singleton] at ha
              subst ha
              simp only [FreeIn] at h
              exact .inr (by rw [h])⟩
          obtain ⟨hT, hRe, hLe⟩ := hscR _ hF2 (hL2.grow hq3.xN hq3.locals hF2) hR3
          refine ⟨⟨hra1F, hT⟩, hRe.mono (ArenaExtends.refl _) fun i hi => addQs_cons hi, ?_⟩
          rw [← addQs_cons_eq]
          exact hLe
        · rw [List.length_cons, hlenR, hs1, he1]
          omega
        · rw [hsome g0 (by rw [hck]; exact hg0)] at hgK
          exact hgK
        rcases List.mem_cons.mp hq with rfl | hq
        · change c.en.locals.val.length ≤ x.val
          omega
        · have := hfresh q hq
          change ck2.en.locals.val.length ≤ q.1.val at this
          rw [hloc2'] at this
          simp at this
          omega

/-! ### Term writes as checker steps -/

include hF in
/-- A write that replaces only the engine's term scope, as a checker step. -/
theorem scope_write_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en) (hmeta : en.«meta».val = [])
    (hsc : ScopeOnly en.t t') (hok' : StoreOK t'.u.levels t'.scope)
    (hx : ArenaExtends en.t.scope.nodes t'.scope.nodes) :
    QuotePost rows G Δ en { en with t := t' } G := by
  have hu : t'.u = en.t.u := by rw [show t' = { en.t with scope := t'.scope } from hsc]
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step hF ho (lv := en.locals) (lb := en.local_binders) (xs := [])
    (by simp) hok' (by rw [hu]; exact ho.levels) (ho.inst.scope_grow hsc hx) hx
    (by rw [hu]; exact ArenaExtends.refl _)
    (fun k y hk => by
      change en.«meta».val[k]? = some y at hk
      rw [hmeta] at hk
      simp at hk)
  exact ⟨hinv', ho', .refl _, .refl _ _, hx, by rw [hu]; exact ArenaExtends.refl _, rfl, rfl, rfl,
    ⟨[], by simp⟩, rfl, hX, rfl⟩

theorem apps_nil {t t' : term.Terms} {f i : U32} {args : Slice U32} (hargs : args.val = [])
    (h : term.Terms.apps t f args = ok (i, t')) : t' = t ∧ i = f := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  unfold term.Terms.apps_loop at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, -⟩ := slice_next_rest hnext
  simp only [sliceRest, List.drop_zero, hargs, List.head?_nil] at ho
  subst ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

include hF in
/-- `Terms::apps` on the engine's terms as a checker step: applying to arguments needs the checker's
locals only when there are arguments. -/
theorem apps_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {f i : U32} {args : Slice U32} {t' : term.Terms}
    {rf : RawTerm} {ras : List RawTerm}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en) (hmeta : en.«meta».val = [])
    (_hloc : args.val ≠ [] → en.locals.val ≠ [])
    (hf : RawTermDenotes (arenaCell en.t.scope.nodes) f rf)
    (hargs : List.Forall₂ (RawTermDenotes (arenaCell en.t.scope.nodes)) args.val ras)
    (h : term.Terms.apps en.t f args = ok (i, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i (ras.foldl .app rf) := by
  obtain ⟨hok', hx, -, hr⟩ := apps_store_ok ho.store hf hargs h
  exact ⟨scope_write_post hF hinv ho hmeta (apps_scope h) hok' hx, hr⟩

include hF in
/-- `Terms::constant` on the engine's terms as a checker step. -/
theorem constant_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n i : U32} {us : Slice U32} {t' : term.Terms}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (h : term.Terms.constant en.t n us = ok (i, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i (.const n us.val) := by
  unfold term.Terms.constant at h
  obtain ⟨ua, hua, h⟩ := bind_eq_ok h
  obtain ⟨hinv', ho', hX, hxN, hxL, -, hr⟩ :=
    hinv.node_step hF ho (n := .Const n ua) (r := .const n (UniverseArgs.toList ua)) rfl h
  rw [universe_args_toList hua] at hr
  exact ⟨QuotePost.of_terms hinv' ho' hxN hxL hX, hr⟩

/-! ### Instantiating parameters and opening indices -/

include hF in
/-- `inductive::instantiate_pis` loop (`inductive.rs`): an accepted walk reduces to a Π node and
instantiates its body at the next parameter handle, a checker local. -/
theorem instantiate_pis_loop_ok :
    ∀ (iter : core.slice.iter.Iter U32) (c : check.Checker) (ty : U32)
      (out : (core.result.Result U32 (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.instantiate_pis_loop iter c ty = ok out →
      ∀ ty' ck', out = (.Ok ty', ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      ty.val < arenaLen c.en.t.scope.nodes →
      ∀ ps, List.Forall₂ (VarOK c.en.t.scope.nodes c.en.locals) (sliceRest iter) ps →
      ∃ G', QuotePost rows G Δ c.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧ ck'.gadgets = c.gadgets ∧
        ty'.val < arenaLen ck'.en.t.scope.nodes ∧
        InstPis (engineWorld ck'.en) G'.locals Δ (arenaCell ck'.en.t.scope.nodes) ty ps ty' ∧
        ∀ F, (∀ i, F i → i < c.en.locals.val.length) → LocalsScoped c.en.t.scope.nodes c.en.locals.val F →
          RawScoped c.en.t.scope.nodes ty F → (∀ q ∈ ps, F q.1.val) → RawScoped ck'.en.t.scope.nodes ty' F := by
  partial_induct inductive.instantiate_pis_loop
  intro loop ih iter c ty out h ty' ck' hout G Δ hinv ho hmeta hty ps hps
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil] at hps
    cases hps
    exact ⟨G, QuotePost.refl hinv ho, hmeta, rfl, hty, .nil, fun _ _ _ hR _ => hR⟩
  | some p =>
    have hcons : sliceRest iter = p :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons y ys => rw [hr] at ho1 hrest; simp at ho1 hrest; rw [ho1, hrest]
    rw [hcons] at hps
    obtain ⟨q, ps', hq, hps', rfl⟩ : ∃ q ps', VarOK c.en.t.scope.nodes c.en.locals p q ∧
        List.Forall₂ (VarOK c.en.t.scope.nodes c.en.locals) (sliceRest iter1) ps' ∧ ps = q :: ps' := by
      cases hps with
      | cons hq hps' => exact ⟨_, _, hq, hps', rfl⟩
    obtain ⟨⟨r, ck⟩, hpi, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨binder, a, b⟩ := val
      obtain ⟨G1, hq1, hck, hcell, hwc, hsc1⟩ := checker_pi_ok hF hinv ho hty hpi
      have hm1 : ck.en.«meta».val = [] := by rw [hq1.meta]; exact hmeta
      obtain ⟨rbd, hrbd⟩ := hq1.outer.decodes (arenaCell_some_lt hq1.outer.store.terms.nodesWF hcell)
      obtain ⟨ra, rb, rfl, -, hrb⟩ := raw_inv hcell hrbd
      obtain ⟨⟨ty1, t⟩, hsub, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hvq := hq.grow hq1.xN hq1.locals
      have hlt := hvq.lt_len
      obtain ⟨_, _, hcp, _, _⟩ := hvq
      obtain ⟨hq2, hr2⟩ := subst_post hF hq1.inv hq1.outer hm1
        (fun hnil => by rw [hnil] at hlt; simp at hlt) hrb (.free hcp) hsub
      obtain ⟨n2, hn2⟩ := rtd_cell hr2
      obtain ⟨G', hqR, hmR, hgR, htyR, hinst, hscR⟩ := ih _ _ _ _ h ty' ck' rfl G1 Δ hq2.inv hq2.outer hm1
        (arenaCell_some_lt hq2.outer.store.terms.nodesWF hn2) ps'
        (hps'.imp (fun _ _ hv => hv.grow ((hq1.trans hq2).xN) (hq1.trans hq2).locals))
      have hqK := hq2.trans hqR
      have hq12 := hq1.trans hq2
      have hstep : PiStep (engineWorld ck.en) G1.locals Δ (arenaCell c.en.t.scope.nodes) ty binder :=
        PiStep.of_cert (arenaCell_of_lt ho.store.terms.nodesWF hty) hwc
          fun _ _ hc => checker_pi_literal ho.store.terms.nodesWF hc hpi
      refine ⟨G', hq12.trans hqR, hmR, by rw [hgR]; change ck.gadgets = c.gadgets; rw [hck], htyR,
        .cons (hstep.mono hqK.wx hqK.ghost.locals (hq1.xN.trans hqK.xN)) (hqK.xN _ _ hcell) (hrb.mono hqK.xN)
          (hr2.mono hqR.xN) hinst, fun F hF hL hR hps => ?_⟩
      -- the instantiated body mentions the allowed locals and the parameter
      have hpi := (hsc1 F hF hL hR).of_raw hrbd
      refine hscR F (fun i hi => lt_of_lt_of_le (hF i hi) hq12.locals_le) (hL.grow hq12.xN hq12.locals hF)
        ⟨_, hr2, fun i hi => ?_⟩
        (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      rcases freeIn_substBlock hi with h | ⟨a, ha, h⟩
      · exact hpi i (.inr h)
      · simp only [List.mem_singleton] at ha
        subst ha
        simp only [FreeIn] at h
        rw [← h]
        exact hps _ List.mem_cons_self

include hF in
/-- `inductive::index_locals` loop (`inductive.rs`): an accepted walk opens one checked local per Π
binder of the reduct, fresh and in order, and stops at a reduct that is not a Π node. -/
theorem index_locals_loop_ok :
    ∀ (c : check.Checker) (ty : U32) (indices : alloc.vec.Vec U32) (e : env.Environment)
      (c1 : synthetic.Context)
      (out : (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.index_locals_loop c ty indices e c1 = ok out →
      ∀ vs ck', out = (.Ok vs, ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      ty.val < arenaLen c.en.t.scope.nodes → GadgetsInv c.en.t rows c.gadgets →
      ∀ qs, OpenedRun c.en.t.scope.nodes c.en.locals indices.val qs →
      ∃ G' qs', QuotePost rows G Δ c.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
        GadgetsInv ck'.en.t rows ck'.gadgets ∧ (∀ g, c.gadgets = some g → ck'.gadgets = some g) ∧
        OpenedRun ck'.en.t.scope.nodes ck'.en.locals vs.val (qs ++ qs') ∧
        (∀ q ∈ qs', c.en.locals.val.length ≤ q.1.val) ∧
        (∀ F, (∀ i, F i → i < c.en.locals.val.length) → LocalsScoped c.en.t.scope.nodes c.en.locals.val F →
          RawScoped c.en.t.scope.nodes ty F → TeleScoped F qs' ∧
            LocalsScoped ck'.en.t.scope.nodes ck'.en.locals.val (addQs F qs')) ∧
        ∃ eF, PiPeel (engineWorld ck'.en) G'.locals Δ (arenaCell ck'.en.t.scope.nodes) ck'.gadgets ty qs' eF ∧
          ∃ wF nF, (wF = eF ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ eF wF) ∧
            arenaCell ck'.en.t.scope.nodes wF.val = some nF ∧ ∀ a b, nF ≠ .Pi a b := by
  partial_induct inductive.index_locals_loop
  intro loop ih c ty indices e c1 out h vs ck' hout G Δ hinv ho hmeta hty hgI qs hopen
  subst hout
  obtain ⟨⟨r, ck⟩, hw, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    cases Result.ok_injective hs
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok w =>
    obtain ⟨G1, hq1, hck, hwlt, hwc, hclw⟩ := checker_whnf_ok hF hinv ho hty hw
    have hgI1 : GadgetsInv ck.en.t rows ck.gadgets := hgI.of_eq (by rw [hck]) hq1.xN hq1.xL
    have hsc1 := fun F hF hL hR => hq1.scoped (e := ty) hclw hwlt (F := F) hF hL hR
    have hm1 : ck.en.«meta».val = [] := by rw [hq1.meta]; exact hmeta
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    obtain ⟨i, hi, hs⟩ := bind_eq_ok hs
    obtain ⟨n, hn, hs⟩ := bind_eq_ok hs
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
    cases Result.ok_injective hs1
    simp only [lift] at hi
    cases Result.ok_injective hi
    have hcell := arena_index_cell hq1.outer.store.terms.nodesWF hn
    rw [cast_usize_val] at hcell
    cases n with
    | Pi a b =>
      have hstep : PiStep (engineWorld ck.en) G1.locals Δ (arenaCell c.en.t.scope.nodes) ty w :=
        PiStep.of_cert (arenaCell_of_lt ho.store.terms.nodesWF hty) hwc
          fun _ _ hc => checker_whnf_pi ho.store.terms.nodesWF hc hw
      obtain ⟨rbd, hrbd⟩ := hq1.outer.decodes (arenaCell_some_lt hq1.outer.store.terms.nodesWF hcell)
      obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hrbd
      obtain ⟨⟨a1, ckU⟩, hun, hs⟩ := bind_eq_ok hs
      try simp only [Aeneas.Std.uncurry_apply_pair] at hs
      obtain ⟨g, rfl, hsome, hgg, hunr⟩ := unannotated_gadgets hq1.outer.env.table hq1.outer.store.terms.nodesWF
        hq1.outer.levels.mem hgI1 hun
      obtain ⟨ra1, hra1, hUn⟩ := hunr ra hra
      obtain ⟨⟨r1, ck2⟩, hcl, hs⟩ := bind_eq_ok hs
      try simp only [Aeneas.Std.uncurry_apply_pair] at hs
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val1 =>
        obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, hg2, G2, hq2, hm2, -⟩ :=
          checked_local_ok hF (ck := { ck with gadgets := some g }) hq1.inv hq1.outer hm1 hcl
        have hq2' : QuotePost rows G1 Δ ck.en ck2.en G2 := hq2
        have hg2' : ck2.gadgets = some g := hg2
        have hloc2' : ck2.en.locals.val = ck.en.locals.val ++ [(a1, none)] := hloc2
        have hxlen' : x.val = ck.en.locals.val.length := hxlen
        obtain ⟨indices1, hpush, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨ty1, t⟩, hsub, hs⟩ := bind_eq_ok hs
        try simp only [Aeneas.Std.uncurry_apply_pair] at hs
        cases Result.ok_injective hs
        obtain ⟨hq3, hr3⟩ := subst_post hF hq2'.inv hq2'.outer hm2 (by rw [hloc2']; simp)
          (hrb.mono hx2) (.free hcellx) hsub
        have hq13 := (hq1.trans hq2').trans hq3
        have hlocx : ck2.en.locals.val[x.val]? = some (a1, none) := by rw [hloc2', hxlen']; simp
        have hvx : VarOK ck2.en.t.scope.nodes ck2.en.locals val1 (x, ra1) :=
          ⟨a1, none, hcellx, hlocx, hra1.mono hx2⟩
        have hcl0 : c.en.locals.val.length ≤ ck.en.locals.val.length := by
          obtain ⟨ad, had⟩ := hq1.locals
          rw [had]; simp
        have hrun1 : OpenedRun t.scope.nodes ck2.en.locals indices1.val (qs ++ [(x, ra1)]) := by
          rw [Layered.Nbe.vec_push hpush]
          refine ((hopen.grow (hq1.xN.trans hq2'.xN) (hq1.trans hq2').locals).push hvx ?_).grow hq3.xN
            ⟨[], by simp⟩
          intro p hp
          obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hp
          have := hv.lt_len
          rw [hxlen']
          omega
        obtain ⟨n1, hn1⟩ := rtd_cell hr3
        have hq23 := hq2'.trans hq3
        obtain ⟨G', qs', hqR, hmR, hgR, hstabR, hrunR, hfresh, hscR, eF, hpeel, hfin⟩ :=
          ih _ _ _ _ _ _ h vs ck' rfl G2 Δ hq3.inv hq3.outer hm2
            (arenaCell_some_lt hq3.outer.store.terms.nodesWF hn1) (hgg.of_eq hg2' hq23.xN hq23.xL) _ hrun1
        have hqK := hq23.trans hqR
        have hgK : ck'.gadgets = some g := hstabR g hg2'
        refine ⟨G', (x, ra1) :: qs', hq13.trans hqR, hmR, hgR, fun g0 hg0 => ?_, by simpa using hrunR,
          fun q hq => ?_, fun F hF hL hR => ?_, eF,
          .cons (hstep.mono hqK.wx hqK.ghost.locals (hq1.xN.trans hqK.xN)) (hqK.xN _ _ hcell) (hra.mono hqK.xN)
            ⟨g, hgK, hUn⟩ (hrb.mono hqK.xN) (hr3.mono hqR.xN) hpeel, hfin⟩
        · rw [hsome g0 (by rw [hck]; exact hg0)] at hgK
          exact hgK
        rotate_left
        · -- the opened index mentions the allowed locals, the instantiated body also the new local
          have hpi := (hsc1 F hF hL hR).of_raw hrbd
          have hra1F : ∀ i, FreeIn i ra1 → F i.val := fun i hi => hpi i (.inl (freeIn_unannotates hUn hi))
          have hFx : ∀ i, F i → i < ck.en.locals.val.length := fun i hi => lt_of_lt_of_le (hF i hi) hcl0
          have hF2 : ∀ i, (F i ∨ i = x.val) → i < ck2.en.locals.val.length := fun i hi => by
            rw [hloc2']
            rcases hi with hi | rfl
            · have := hFx i hi; simp; omega
            · rw [hxlen']; simp
          have hL2 : LocalsScoped ck2.en.t.scope.nodes ck2.en.locals.val (fun i => F i ∨ i = x.val) := by
            have hpush := (hL.grow hq1.xN hq1.locals hF).push hFx ⟨ra1, hra1, hra1F⟩
            rw [← hxlen', ← hloc2'] at hpush
            exact hpush.grow hx2 ⟨[], by simp⟩ (fun i hi => hF2 i hi)
          have hR3 : RawScoped t.scope.nodes ty1 (fun i => F i ∨ i = x.val) := ⟨_, hr3, fun i hi => by
            rcases freeIn_substBlock hi with h | ⟨a, ha, h⟩
            · exact .inl (hpi i (.inr h))
            · simp only [List.mem_singleton] at ha
              subst ha
              simp only [FreeIn] at h
              exact .inr (by rw [h])⟩
          obtain ⟨hT, hLe⟩ := hscR _ hF2 (hL2.grow hq3.xN hq3.locals hF2) hR3
          refine ⟨⟨hra1F, hT⟩, ?_⟩
          rw [← addQs_cons_eq]
          exact hLe
        rcases List.mem_cons.mp hq with rfl | hq
        · change c.en.locals.val.length ≤ x.val
          omega
        · have := hfresh q hq
          change ck2.en.locals.val.length ≤ q.1.val at this
          rw [hloc2'] at this
          simp at this
          omega
    | _ =>
      all_goals
        cases Result.ok_injective hs
        have h' := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨G1, [], hq1, hm1, hgI1, fun g hg => by rw [hck]; exact hg,
          by simpa using hopen.grow hq1.xN hq1.locals, fun _ hq => (by cases hq),
          fun F hF hL _ => ⟨trivial, by rw [addQs_nil]; exact hL.grow hq1.xN hq1.locals hF⟩, ty, .nil,
          w, _, hwc, hcell, fun _ _ hc => by cases hc⟩

/-! ### Motives -/

/-- The major premise's type: the family applied to the parameters and the indices. -/
def majorRaw (n : U32) (us : List U32) (pqs qsI : List (U32 × RawTerm)) : RawTerm :=
  (qsI.map fun q => RawTerm.free q.1).foldl .app ((pqs.map fun q => RawTerm.free q.1).foldl .app (.const n us))

/-- The motive's type: the Π over the indices and the major premise into the elimination sort. -/
def motiveRaw (qsI : List (U32 × RawTerm)) (xM : U32) (rM : RawTerm) (elim : U32) : RawTerm :=
  bindRaw false qsI (bindRaw false [(xM, rM)] (.sort elim))

include hF in
/-- `inductive::motive_info` (`inductive.rs:1492-1517`): an accepted call opens, after the block's
parameters, the indices of a family as fresh locals, then its major premise at the family applied to
the parameters and indices, then the motive at the Π type of the major premise and indices into the
elimination sort. -/
theorem motive_info_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {i : inductive.Ind}
    {params levels : Slice U32} {elim : U32} {info : inductive.Info}
    (h : inductive.motive_info ck i params levels elim = ok (.Ok info, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (hty : i.d.ty.val < arenaLen ck.en.t.scope.nodes) {pqs : List (U32 × RawTerm)}
    (hps : List.Forall₂ (VarOK ck.en.t.scope.nodes ck.en.locals) params.val pqs)
    (hL : LocalsScoped ck.en.t.scope.nodes ck.en.locals.val (addQs (fun _ => False) pqs))
    (hcl : RawScoped ck.en.t.scope.nodes i.d.ty (fun _ => False)) (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ (G' : Ghost) (tyI eI : U32) (qsI : List (U32 × RawTerm)) (xM xMo : U32),
      QuotePost rows G Δ ck.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
      GadgetsInv ck'.en.t rows ck'.gadgets ∧ (∀ g, ck.gadgets = some g → ck'.gadgets = some g) ∧
      info.indices.val.length = i.indices.val ∧
      InstPis (engineWorld ck'.en) G'.locals Δ (arenaCell ck'.en.t.scope.nodes) i.d.ty pqs tyI ∧
      PiPeel (engineWorld ck'.en) G'.locals Δ (arenaCell ck'.en.t.scope.nodes) ck'.gadgets tyI qsI eI ∧
      (∃ wF nF, (wF = eI ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ eI wF) ∧
        arenaCell ck'.en.t.scope.nodes wF.val = some nF ∧ ∀ a b, nF ≠ .Pi a b) ∧
      OpenedRun ck'.en.t.scope.nodes ck'.en.locals (info.indices.val ++ [info.major, info.motive])
        (qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
          (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)]) ∧
      (∀ q ∈ qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
          (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)],
        ck.en.locals.val.length ≤ q.1.val) ∧
      TeleScoped (addQs (fun _ => False) pqs) qsI := by
  have hPlt : ∀ j, addQs (fun _ => False) pqs j → j < ck.en.locals.val.length := fun j hj => by
    obtain ⟨q, hq, rfl⟩ := hj.resolve_left id
    obtain ⟨v, hv⟩ := forall₂_mem_right hps hq
    exact hv.lt_len
  unfold inductive.motive_info at h
  obtain ⟨⟨r, ck1⟩, hip, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
  unfold inductive.instantiate_pis SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hip
  obtain ⟨iter, hiter, hip⟩ := bind_eq_ok hip
  cases Result.ok_injective hiter
  obtain ⟨G1, hq1, hm1, hg1, hval, hinst, hscP⟩ := instantiate_pis_loop_ok hF _ _ _ _ hip _ _ rfl G Δ hinv ho hmeta hty pqs
    (by simp only [sliceRest, List.drop_zero]; exact hps)
  obtain ⟨⟨r1, ck2⟩, hil, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val1 =>
  unfold inductive.index_locals at hil
  obtain ⟨G2, qsI, hq2, hm2, hgI2, hstab2, hrunI, hfreshI, hscI, eI, hpeelI, hfinI⟩ :=
    index_locals_loop_ok hF _ _ _ _ _ _ hil _ _ rfl G1 Δ hq1.inv hq1.outer hm1 hval (hgI.of_eq hg1 hq1.xN hq1.xL) []
      ⟨.nil, .nil⟩
  simp only [List.nil_append] at hrunI
  have hTI : TeleScoped (addQs (fun _ => False) pqs) qsI :=
    (hscI _ (fun j hj => lt_of_lt_of_le (hPlt j hj) hq1.locals_le) (hL.grow hq1.xN hq1.locals hPlt)
      (hscP _ hPlt hL (hcl.mono (ArenaExtends.refl _) fun _ h => h.elim)
        fun q hq => .inr ⟨q, hq, rfl⟩)).1
  try simp only at h
  split at h
  · unwind h
    all_goals cases (Prod.mk.inj (Result.ok_injective h)).1
  rename_i hidx
  have hlenI : val1.val.length = i.indices.val := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hidx
    rw [← hidx]
    simp [alloc.vec.Vec.len]
  obtain ⟨⟨cf, t⟩, hcf, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨it, t1⟩, hit, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨it1, t2⟩, hit1, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r2, ck3⟩, hcl3, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val2 =>
  have hq12 := hq1.trans hq2
  have hpsK : List.Forall₂ (VarOK ck2.en.t.scope.nodes ck2.en.locals) params.val pqs :=
    hps.imp (fun _ _ hv => hv.grow hq12.xN hq12.locals)
  obtain ⟨hqC, hrC⟩ := constant_post hF hq2.inv hq2.outer hcf
  have hpsC : List.Forall₂ (VarOK t.scope.nodes ck2.en.locals) params.val pqs :=
    hpsK.imp (fun _ _ hv => hv.grow hqC.xN ⟨[], by simp⟩)
  have hnonP : params.val ≠ [] → ck2.en.locals.val ≠ [] := fun hne hnil => by
    obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨q, hq⟩ := forall₂_mem_left hpsK (by rw [hp]; exact List.mem_cons_self)
    have := hq.lt_len
    rw [hnil] at this
    simp at this
  obtain ⟨hqA1, hrA1⟩ := apps_post hF (en := { ck2.en with t := t }) hqC.inv hqC.outer (by rw [hqC.meta]; exact hm2)
    hnonP hrC (varOK_args hpsC) hit
  have hrunI1 : OpenedRun t1.scope.nodes ck2.en.locals val1.val qsI :=
    hrunI.grow (hqC.xN.trans hqA1.xN) ⟨[], by simp⟩
  have hnonI : (alloc.vec.Vec.deref val1).val ≠ [] → ck2.en.locals.val ≠ [] := fun hne hnil => by
    have hne' : val1.val ≠ [] := by simpa [alloc.vec.Vec.deref] using hne
    obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne'
    obtain ⟨q, hq⟩ := forall₂_mem_left hrunI1.1 (by rw [hp]; exact List.mem_cons_self)
    have := hq.lt_len
    rw [hnil] at this
    simp at this
  obtain ⟨hqA2, hrA2⟩ := apps_post hF (en := { ck2.en with t := t1 }) hqA1.inv hqA1.outer
    (by rw [hqA1.meta, hqC.meta]; exact hm2) hnonI hrA1
    (ras := qsI.map fun q => RawTerm.free q.1)
    (by rw [show (alloc.vec.Vec.deref val1).val = val1.val by simp [alloc.vec.Vec.deref]]; exact varOK_args hrunI1.1)
    hit1
  obtain ⟨xM, hxM, hlocM, -, hxM3, -, hcellM, -, -, -, hg3, G3, hq3, hm3, -⟩ :=
    checked_local_ok hF (ck := { ck2 with en := { ck2.en with t := t2 } }) hqA2.inv hqA2.outer
      (by rw [hqA2.meta, hqA1.meta, hqC.meta]; exact hm2) hcl3
  have hrM : RawTermDenotes (arenaCell t2.scope.nodes) it1 (majorRaw i.d.name levels.val pqs qsI) := hrA2
  have hq3' : QuotePost rows G2 Δ { ck2.en with t := t2 } ck3.en G3 := hq3
  have hlocM' : ck3.en.locals.val = ck2.en.locals.val ++ [(it1, none)] := hlocM
  have hxM' : xM.val = ck2.en.locals.val.length := hxM
  obtain ⟨⟨sort, t3⟩, hsort, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hiN, hoN, hXN, hxNN, hxLN, -, hrS⟩ :=
    hq3'.inv.node_step hF hq3'.outer (n := .«Sort» elim) (r := .sort elim) rfl hsort
  have hqN := QuotePost.of_terms hiN hoN hxNN hxLN hXN
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have hs1v : s1.val = [val2] := by
    simp only [lift] at hs1
    cases Result.ok_injective hs1
    rfl
  obtain ⟨⟨mt, ck4⟩, hb1, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  have hlocM_ne : ck3.en.locals.val ≠ [] := by rw [hlocM']; simp
  have hlocxM : ck3.en.locals.val[xM.val]? = some (it1, none) := by rw [hlocM', hxM']; simp
  obtain ⟨hqB1, hmB1, hrB1⟩ := checker_bind_post hF (ck := { ck3 with en := { ck3.en with t := t3 } }) hqN.inv
    hqN.outer (by rw [hqN.meta]; exact hm3) hlocM_ne
    (xs := [(xM, majorRaw i.d.name levels.val pqs qsI)]) (by
      rw [hs1v]
      exact .cons ⟨it1, none, hxNN _ _ hcellM, hlocxM, (hrM.mono hxM3).mono hxNN⟩ .nil)
    (by rw [hs1v]; simp) hrS hb1
  obtain ⟨⟨mt1, ck5⟩, hb2, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  have hq3B := (hq3'.trans hqN).trans hqB1
  have hrunI4 : OpenedRun ck4.en.t.scope.nodes ck4.en.locals val1.val qsI :=
    hrunI1.grow ((hqA2.xN.trans hxM3).trans (hqN.xN.trans hqB1.xN)) (by
      obtain ⟨ad, had⟩ := hq3B.locals
      exact ⟨ad, had⟩)
  have hIlt : ∀ q ∈ qsI, q.1.val < xM.val := fun q hq => by
    obtain ⟨v, hv⟩ := forall₂_mem_right hrunI.1 hq
    rw [hxM']; exact hv.lt_len
  have hsmallI : (alloc.vec.Vec.deref val1).val.length < 2 ^ 32 := by
    rw [show (alloc.vec.Vec.deref val1).val = val1.val by simp [alloc.vec.Vec.deref], hrunI.1.length_eq]
    have hpw : (qsI.map fun q : U32 × RawTerm => q.1.val).Pairwise (· < ·) := List.pairwise_map.mpr hrunI.2
    have hb := pairwise_lt_length_le hpw (fun n hn => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      exact hIlt q hq)
    simp only [List.length_map] at hb
    have : xM.val < 2 ^ 32 := by scalar_tac
    omega
  obtain ⟨hqB2, hmB2, hrB2⟩ := checker_bind_post hF hqB1.inv hqB1.outer hmB1
    (by obtain ⟨ad, had⟩ := ((hqN.trans hqB1)).locals; rw [had]; simp [hlocM_ne])
    (by rw [show (alloc.vec.Vec.deref val1).val = val1.val by simp [alloc.vec.Vec.deref]]; exact hrunI4.1)
    hsmallI hrB1 hb2
  have hrMo : RawTermDenotes (arenaCell ck5.en.t.scope.nodes) mt1
      (motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim) := hrB2
  obtain ⟨⟨r3, ck6⟩, hcl6, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val3 =>
  obtain ⟨xMo, hxMo, hlocMo, -, hxMo6, -, hcellMo, -, -, -, hg6, G6, hq6, hm6, -⟩ :=
    checked_local_ok hF hqB2.inv hqB2.outer hmB2 hcl6
  have hgF : ck6.gadgets = ck2.gadgets := by
    obtain ⟨_, hck4, -⟩ := checker_bind_scope hb1
    obtain ⟨_, hck5, -⟩ := checker_bind_scope hb2
    rw [hg6, hck5, hck4]
    exact hg3
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  have hq06 := (((((((hq1.trans hq2).trans hqC).trans hqA1).trans hqA2).trans hq3B).trans hqB2).trans hq6)
  have hl35 : ck3.en.locals.val.length ≤ ck5.en.locals.val.length := by
    obtain ⟨ad, had⟩ := hqB1.trans hqB2 |>.locals
    have hlq := hqN.locals
    obtain ⟨ad0, had0⟩ := hlq
    rw [had, had0]; simp
  have hrunM : OpenedRun ck5.en.t.scope.nodes ck5.en.locals (val1.val ++ [val2]) (qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI)]) :=
    (hrunI4.grow hqB2.xN hqB2.locals).push
      (⟨it1, none, (hxNN.trans (hqB1.xN.trans hqB2.xN)) _ _ hcellM, by
        obtain ⟨ad, had⟩ := (hqN.trans hqB1).trans hqB2 |>.locals
        rw [had, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hlocxM).1]; exact hlocxM,
        (hrM.mono hxM3).mono (hxNN.trans (hqB1.xN.trans hqB2.xN))⟩) hIlt
  have hlocMo' : ck6.en.locals.val[xMo.val]? = some (mt1, none) := by rw [hlocMo, hxMo]; simp
  have hq26 := (((((hqC.trans hqA1).trans hqA2).trans hq3B).trans hqB2).trans hq6)
  have hq16 := hq2.trans hq26
  obtain ⟨wF, nF, hwF, hcF, hnF⟩ := hfinI
  refine ⟨G6, val, eI, qsI, xM, xMo, hq06, hm6, hgI2.of_eq hgF hq26.xN hq26.xL,
    fun g hg => by rw [hgF]; exact hstab2 g (by rw [hg1]; exact hg), by rw [← hlenI],
    hinst.mono hq16.wx hq16.ghost.locals hq16.xN,
    hpeelI.mono hq26.wx hq26.ghost.locals hq26.xN (fun g hg => by rw [hgF]; exact hg),
    ⟨wF, nF, hwF.imp id (·.mono hq26.wx hq26.ghost.locals), hq26.xN _ _ hcF, hnF⟩, ?_, ?_, hTI⟩
  · have hrun6 := (hrunM.grow hxMo6 ⟨[(mt1, none)], hlocMo⟩).push (v := val3) (q := (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim))
      ⟨mt1, none, hcellMo, hlocMo', hrMo.mono hxMo6⟩ (fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · have := hIlt p hp
          rw [hxMo]
          rw [hlocM'] at hl35
          simp at hl35
          omega
        · simp only [List.mem_singleton] at hp
          subst hp
          change xM.val < xMo.val
          rw [hxMo, hxM']
          rw [hlocM'] at hl35
          simp at hl35
          omega)
    simpa using hrun6
  · intro q hq
    have hcl1 : ck.en.locals.val.length ≤ ck1.en.locals.val.length := by
      obtain ⟨ad, had⟩ := hq1.locals; rw [had]; simp
    have hcl2 : ck1.en.locals.val.length ≤ ck2.en.locals.val.length := by
      obtain ⟨ad, had⟩ := hq2.locals; rw [had]; simp
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with hq | rfl | rfl
    · have := hfreshI q hq; omega
    · change ck.en.locals.val.length ≤ xM.val; omega
    · change ck.en.locals.val.length ≤ xMo.val
      rw [hxMo]
      rw [hlocM'] at hl35
      simp at hl35
      omega

/-- What `motive_info` certifies about the family `i` and its motive info, read in the engine `en`,
world `W` and locals table `T`; its handles are fresh beyond `n0` locals. -/
def MotiveCert (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (gs : Option inductive.Gadgets) (n0 : Nat)
    (pqs : List (U32 × RawTerm)) (levels : Slice U32) (elim : U32) (i : inductive.Ind) (info : inductive.Info) :
    Prop :=
  ∃ (tyI eI : U32) (qsI : List (U32 × RawTerm)) (xM xMo : U32),
    info.indices.val.length = i.indices.val ∧
    InstPis W T Δ (arenaCell en.t.scope.nodes) i.d.ty pqs tyI ∧
    PiPeel W T Δ (arenaCell en.t.scope.nodes) gs tyI qsI eI ∧
    (∃ wF nF, (wF = eI ∨ WhnfCert W T Δ eI wF) ∧
      arenaCell en.t.scope.nodes wF.val = some nF ∧ ∀ a b, nF ≠ .Pi a b) ∧
    OpenedRun en.t.scope.nodes en.locals (info.indices.val ++ [info.major, info.motive])
      (qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
        (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)]) ∧
    (∀ q ∈ qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
        (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)], n0 ≤ q.1.val) ∧
    TeleScoped (addQs (fun _ => False) pqs) qsI

theorem MotiveCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {n0 : Nat}
    {pqs : List (U32 × RawTerm)} {levels : Slice U32} {elim : U32} {i : inductive.Ind} {info : inductive.Info}
    (h : MotiveCert W T Δ en gs n0 pqs levels elim i info) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends en.t.scope.nodes en'.t.scope.nodes)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hgs : ∀ g, gs = some g → gs' = some g) :
    MotiveCert W' T' Δ en' gs' n0 pqs levels elim i info := by
  obtain ⟨tyI, eI, qsI, xM, xMo, h1, h2, h3, ⟨wF, nF, hw, hc, hnp⟩, h5, h6, h7⟩ := h
  exact ⟨tyI, eI, qsI, xM, xMo, h1, h2.mono hX hg hn, h3.mono hX hg hn hgs,
    ⟨wF, nF, hw.imp id (·.mono hX hg), hn _ _ hc, hnp⟩, h5.grow hn hloc, h6, h7⟩

/-- The handles a motive info opens, in order. -/
def infoHandles (info : inductive.Info) : List U32 := info.indices.val ++ [info.major, info.motive]

theorem OpenedRun.append {nodes : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs ws : List U32} {qs rs : List (U32 × RawTerm)} (h1 : OpenedRun nodes locals vs qs)
    (h2 : OpenedRun nodes locals ws rs) (hlt : ∀ q ∈ qs, ∀ r ∈ rs, q.1.val < r.1.val) :
    OpenedRun nodes locals (vs ++ ws) (qs ++ rs) :=
  ⟨forall₂_append' h1.1 h2.1, List.pairwise_append.mpr ⟨h1.2, h2.2, hlt⟩⟩

include hF in
/-- `inductive::motive_infos` loop (`inductive.rs:1526-1530`): each family of the block gets its motive
info in turn; all their handles are fresh locals in order. -/
theorem motive_infos_loop_ok (params levels : Slice U32) (elim : U32) :
    ∀ (iter : core.slice.iter.Iter inductive.Ind) (ck : check.Checker) (infos : alloc.vec.Vec inductive.Info)
      (out : (core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic)) ×
        check.Checker),
      inductive.motive_infos_loop params levels iter ck elim infos = ok out →
      ∀ infos' ck', out = (.Ok infos', ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en → ck.en.«meta».val = [] →
      (∀ i ∈ sliceRest iter, i.d.ty.val < arenaLen ck.en.t.scope.nodes) →
      ∀ pqs, List.Forall₂ (VarOK ck.en.t.scope.nodes ck.en.locals) params.val pqs →
      ∀ qs, OpenedRun ck.en.t.scope.nodes ck.en.locals (infos.val.flatMap infoHandles) qs →
      (∀ q ∈ pqs, q.1.val < ck.en.locals.val.length) →
      LocalsScoped ck.en.t.scope.nodes ck.en.locals.val (addQs (fun _ => False) pqs) →
      (∀ i ∈ sliceRest iter, RawScoped ck.en.t.scope.nodes i.d.ty (fun _ => False)) →
      GadgetsInv ck.en.t rows ck.gadgets →
      ∃ G' rest qs', QuotePost rows G Δ ck.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
        GadgetsInv ck'.en.t rows ck'.gadgets ∧ (∀ g, ck.gadgets = some g → ck'.gadgets = some g) ∧
        infos'.val = infos.val ++ rest ∧
        List.Forall₂ (fun i info => ∃ n0, ck.en.locals.val.length ≤ n0 ∧
          MotiveCert (engineWorld ck'.en) G'.locals Δ ck'.en ck'.gadgets n0 pqs levels elim i info)
          (sliceRest iter) rest ∧
        OpenedRun ck'.en.t.scope.nodes ck'.en.locals (infos'.val.flatMap infoHandles) (qs ++ qs') ∧
        ∀ q ∈ qs', ck.en.locals.val.length ≤ q.1.val := by
  partial_induct inductive.motive_infos_loop
  intro loop ih iter ck infos out h infos' ck' hout G Δ hinv ho hmeta htys pqs hps qs hopen hpl hL hcls hgI
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨G, [], [], QuotePost.refl hinv ho, hmeta, hgI, fun _ h => h, by simp, .nil, by simpa using hopen,
      fun _ hq => by cases hq⟩
  | some i =>
    have hcons : sliceRest iter = i :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons y ys => rw [hr] at ho1 hrest; simp at ho1 hrest; rw [ho1, hrest]
    obtain ⟨⟨r, ck1⟩, hmi, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok info =>
      obtain ⟨G1, tyI, eI, qsI, xM, xMo, hq1, hm1, hgI1, hstab1, h1, h2, h3, h4, h5, h6, h7⟩ :=
        motive_info_ok hF hmi hinv ho hmeta (htys i (by rw [hcons]; exact List.mem_cons_self)) hps hL
          (hcls i (by rw [hcons]; exact List.mem_cons_self)) hgI
      obtain ⟨infos1, hpush, h⟩ := bind_eq_ok h
      have hiv := Layered.Nbe.vec_push hpush
      have hl1 : ck.en.locals.val.length ≤ ck1.en.locals.val.length := by
        obtain ⟨ad, had⟩ := hq1.locals; rw [had]; simp
      have hopen1 : OpenedRun ck1.en.t.scope.nodes ck1.en.locals (infos1.val.flatMap infoHandles)
          (qs ++ (qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
            (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)])) := by
        rw [hiv, List.flatMap_append]
        refine (hopen.grow hq1.xN hq1.locals).append (by simpa [infoHandles] using h5) (fun q hq r hr => ?_)
        obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hq
        have := hv.lt_len
        have := h6 r hr
        omega
      obtain ⟨G', rest, qs', hqR, hmR, hgIR, hstabR, hinfR, hforR, hopenR, hfreshR⟩ :=
        ih _ _ _ _ h infos' ck' rfl G1 Δ hq1.inv hq1.outer hm1
          (fun j hj => hq1.lt ho (htys j (by rw [hcons]; exact List.mem_cons_of_mem _ hj)))
          pqs (hps.imp (fun _ _ hv => hv.grow hq1.xN hq1.locals)) _ hopen1
          (fun q hq => by
            obtain ⟨v, hv⟩ := forall₂_mem_right hps hq
            have := hv.lt_len
            omega)
          (hL.grow hq1.xN hq1.locals fun j hj => by
            obtain ⟨q, hq, rfl⟩ := hj.resolve_left id
            exact hpl q hq)
          (fun j hj => (hcls j (by rw [hcons]; exact List.mem_cons_of_mem _ hj)).mono hq1.xN fun _ h => h) hgI1
      refine ⟨G', info :: rest, (qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
          (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)]) ++ qs', hq1.trans hqR, hmR,
        hgIR, fun g hg => hstabR g (hstab1 g hg),
        by rw [hinfR, hiv]; simp, ?_, by simpa using hopenR, fun q hq => ?_⟩
      · rw [hcons]
        refine .cons ⟨ck.en.locals.val.length, le_refl _,
          MotiveCert.mono (⟨tyI, eI, qsI, xM, xMo, h1, h2, h3, h4, h5, h6, h7⟩ : MotiveCert (engineWorld ck1.en)
            G1.locals Δ ck1.en ck1.gadgets ck.en.locals.val.length pqs levels elim i info) hqR.wx hqR.ghost.locals
            hqR.xN hqR.locals hstabR⟩
          (hforR.imp fun _ _ ⟨n0, hn0, hc⟩ => ⟨n0, Nat.le_trans hl1 hn0, hc⟩)
      · rcases List.mem_append.mp hq with hq | hq
        · exact h6 q hq
        · have := hfreshR q hq; omega

/-! ### Constructor fields -/

/-- `rb` peels `m` Π binders to reach `rbF`. -/
inductive PeelRaw : RawTerm → Nat → RawTerm → Prop
  | zero {r : RawTerm} : PeelRaw r 0 r
  | succ {ra rb rbF : RawTerm} {m : Nat} : PeelRaw rb m rbF → PeelRaw (.pi ra rb) (m + 1) rbF

include hF in
/-- `Checker::telescope` instantiating a constructor type at the block's parameters
(`inductive.rs:ctor_fields`): the walk takes the next parameter for each Π binder while parameters
remain, and ends with the body after the peeled binders, instantiated at the parameters it took. -/
theorem tele_params_loop_ok (params : Slice U32) :
    ∀ (self : check.Checker) (next : inductive.ctor_fields.closure) (values : alloc.vec.Vec U32) (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = ok out → next = params →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld self.en) G Δ self.en → OuterOK rows self.en →
        self.en.«meta».val = [] →
      ∀ rb, RawTermDenotes (arenaCell self.en.t.scope.nodes) body rb →
      ∀ pqs, List.Forall₂ (VarOK self.en.t.scope.nodes self.en.locals) params.val pqs →
      ∀ m, m ≤ params.val.length → values.val = params.val.take m →
      ∃ G' n rbF, QuotePost rows G Δ self.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧ ck'.gadgets = self.gadgets ∧
        m ≤ n ∧ n ≤ params.val.length ∧ vs.val = params.val.take n ∧ PeelRaw rb (n - m) rbF ∧
        RawTermDenotes (arenaCell ck'.en.t.scope.nodes) rest
          (rbF.substBlock ((pqs.take n).map fun q => RawTerm.free q.1) 0) := by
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
    unfold inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hcm
    obtain ⟨o3, ho3c, hcm⟩ := bind_eq_ok hcm
    have hcm' := Result.ok_injective hcm
    try simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    obtain ⟨og, hog1, ho3c⟩ := bind_eq_ok ho3c
    obtain ⟨o, ho2, ho3c⟩ := bind_eq_ok ho3c
    have ho3e := (Result.ok_injective ho3c).symm
    subst ho3e
    simp only [Prod.mk.injEq] at hcm'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcm'
    have hog : og = params.val[m]? := by
      rw [core_slice_get_eq hog1]; simp [alloc.vec.Vec.len, hlen]
    have ho1' : o = og := by
      unfold core.option.OptionShared0T.copied at ho2
      cases og <;> simp_all
    rw [ho1'] at h
    clear ho1'
    have hm0 : self.en.«meta».val = [] := hmeta
    have hrbS : RawTermDenotes (arenaCell t.scope.nodes) body (.pi ra rb1) := hrb.mono hqS.xN
    cases ho3 : og with
    | none =>
      rw [ho3] at h
      simp only at h
      obtain ⟨⟨rest0, t1⟩, hsm2, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
      obtain ⟨hqS2, hrS2⟩ := subst_many_post hF hqS.inv hqS.outer (by rw [hqS.meta]; exact hmeta) hloc hrbS
        (hargs.imp fun _ _ h => h.mono hqS.xN) hsm2
      exact ⟨G, m, .pi ra rb1, hqS.trans hqS2, by rw [hqS2.meta, hqS.meta]; exact hmeta, rfl, le_refl _, hm,
        hvals, by simpa using PeelRaw.zero, hrS2⟩
    | some v =>
      rw [ho3] at h
      simp only at h
      obtain ⟨values1, hv1, h⟩ := bind_eq_ok h
      have hv1v := Layered.Nbe.vec_push hv1
      rw [ho3] at hog
      obtain ⟨hlt, hpv⟩ := List.getElem?_eq_some_iff.mp hog.symm
      obtain ⟨G', n', rbF, hqR, hmR, hgR, hle, hn', hvs, hpeel, hrR⟩ :=
        ih _ _ _ _ _ h rfl vs rest ck' rfl G Δ hqS.inv hqS.outer (by rw [hqS.meta]; exact hmeta) rb1
          (hrb1.mono hqS.xN) pqs (hps.imp fun _ _ hv => hv.grow hqS.xN hqS.locals) (m + 1) (by omega)
          (by rw [hv1v, hvals, List.take_add_one, List.getElem?_eq_getElem hlt, hpv]; rfl)
      refine ⟨G', n', rbF, hqS.trans hqR, hmR, hgR, by omega, hn', hvs, ?_, hrR⟩
      have hsub : n' - m = (n' - (m + 1)) + 1 := by omega
      rw [hsub]
      exact .succ hpeel
  | _ =>
    all_goals
      obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
      obtain ⟨hqS, hrS⟩ := subst_many_post hF hinv ho hmeta hloc hrb hargs hsm
      exact ⟨G, m, rb, hqS, hmeta, rfl, le_refl _, hm, hvals, by simpa using PeelRaw.zero, hrS⟩

/-- How a constructor's field telescope peels its Π binders from `rb`: each field local's type strips
the annotations of the gadgets `gs` the checker holds off the binder's domain instantiated at the fields
opened before it. -/
inductive FieldPeel (gs : Option inductive.Gadgets) :
    RawTerm → List (U32 × RawTerm) → List (U32 × RawTerm) → RawTerm → Prop
  | nil {r : RawTerm} {pre : List (U32 × RawTerm)} : FieldPeel gs r pre [] r
  | cons {ra rb rbF : RawTerm} {pre qs : List (U32 × RawTerm)} {q : U32 × RawTerm} :
      (∃ g, gs = some g ∧
        Unannotates g.unary.val g.binary.val (ra.substBlock (pre.map fun q => RawTerm.free q.1) 0) q.2) →
      FieldPeel gs rb (pre ++ [q]) qs rbF → FieldPeel gs (.pi ra rb) pre (q :: qs) rbF

theorem FieldPeel.gadgets_mono {gs gs' : Option inductive.Gadgets} {r rbF : RawTerm}
    {pre qs : List (U32 × RawTerm)} (h : FieldPeel gs r pre qs rbF) (hgs : ∀ g, gs = some g → gs' = some g) :
    FieldPeel gs' r pre qs rbF := by
  induction h with
  | nil => exact .nil
  | cons hun _ ih =>
    obtain ⟨g, hg, hU⟩ := hun
    exact .cons ⟨g, hgs g hg, hU⟩ ih

include hF in
/-- `Checker::telescope` opening a constructor's fields (`inductive.rs:ctor_fields`): each Π binder's
domain, instantiated at the fields so far and stripped of gadget annotations, becomes a fresh checked
local; the walk ends at the first body that is not a Π node, instantiated at all the fields. -/
theorem tele_fields_loop_ok :
    ∀ (self : check.Checker) (next : inductive.ctor_fields.closure_1) (values : alloc.vec.Vec U32) (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = ok out →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld self.en) G Δ self.en → OuterOK rows self.en →
        self.en.«meta».val = [] →
      ∀ rb, RawTermDenotes (arenaCell self.en.t.scope.nodes) body rb →
      ∀ qs, OpenedRun self.en.t.scope.nodes self.en.locals values.val qs →
      ∃ G' qs' rbF, QuotePost rows G Δ self.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
        (GadgetsInv self.en.t rows self.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
        (∀ g, self.gadgets = some g → ck'.gadgets = some g) ∧
        OpenedRun ck'.en.t.scope.nodes ck'.en.locals vs.val (qs ++ qs') ∧
        (∀ q ∈ qs', self.en.locals.val.length ≤ q.1.val) ∧ FieldPeel ck'.gadgets rb qs qs' rbF ∧ (∀ a b, rbF ≠ .pi a b) ∧
        RawTermDenotes (arenaCell ck'.en.t.scope.nodes) rest
          (rbF.substBlock ((qs ++ qs').map fun q => RawTerm.free q.1) 0) := by
  partial_induct check.Checker.telescope_loop
  intro loop ih self next values body out h vs rest ck' hout G Δ hinv ho hmeta rb hrb qs hopen
  subst hout
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs4
  cases Result.ok_injective hs4
  simp only [lift] at hi2
  cases Result.ok_injective hi2
  have hcell := arena_index_cell ho.store.terms.nodesWF hn
  rw [cast_usize_val] at hcell
  have hdv : (alloc.vec.Vec.deref values).val = values.val := by simp [alloc.vec.Vec.deref]
  have hargs : List.Forall₂ (RawTermDenotes (arenaCell self.en.t.scope.nodes)) (alloc.vec.Vec.deref values).val
      (qs.map fun q => RawTerm.free q.1) := by
    rw [hdv]; exact varOK_args hopen.1
  have hloc : (alloc.vec.Vec.deref values).val ≠ [] → self.en.locals.val ≠ [] := by
    intro hne hnil
    rw [hdv] at hne
    have hl : 0 < qs.length := by
      rw [← hopen.1.length_eq]
      exact Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
    obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 (List.getElem_mem hl)
    have := hv.lt_len
    rw [hnil] at this
    simp at this
  cases n with
  | Pi a b =>
    obtain ⟨ra, rb1, rfl, hra, hrb1⟩ := raw_inv hcell hrb
    obtain ⟨⟨d, t⟩, hsm, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hqS, hrd⟩ := subst_many_post hF hinv ho hmeta hloc hra hargs hsm
    obtain ⟨⟨⟨r, self1⟩, next1⟩, hcm, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    unfold inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hcm
    obtain ⟨o3, ho3c, hcm⟩ := bind_eq_ok hcm
    have hcm' := Result.ok_injective hcm
    try simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    obtain ⟨⟨a1, ckU⟩, hun, ho3c⟩ := bind_eq_ok ho3c
    try simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    obtain ⟨g, rfl, hsome, hnone, hunr⟩ := unannotated_ok hqS.outer.store.terms.nodesWF hun
    have hgg : GadgetsInv self.en.t rows self.gadgets → GadgetsInv t rows (some g) := fun hgI =>
      gadgets_after (ck := { self with en := { self.en with t := t } }) hqS.outer.env.table
        hqS.outer.store.terms.nodesWF hqS.outer.levels.mem (hgI.mono hqS.xN hqS.xL) hsome hnone
    obtain ⟨⟨r1, ck2⟩, hcl, ho3c⟩ := bind_eq_ok ho3c
    try simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    cases r1 with
    | Err _ =>
      have ho3e := (Result.ok_injective ho3c).symm
      subst ho3e
      simp only [Prod.mk.injEq] at hcm'
      obtain ⟨⟨hc1, hc2⟩, -⟩ := hcm'
      subst hc1 hc2
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      have ho3e := (Result.ok_injective ho3c).symm
      subst ho3e
      simp only [Prod.mk.injEq] at hcm'
      obtain ⟨⟨hc1, hc2⟩, -⟩ := hcm'
      subst hc1 hc2
      obtain ⟨ra1, hra1, hUn⟩ := hunr _ hrd
      obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, hg2, G2, hq2, hm2, -⟩ :=
        checked_local_ok hF (ck := { ({ self with en := { self.en with t := t } } : check.Checker) with
          gadgets := some g }) hqS.inv hqS.outer (by rw [hqS.meta]; exact hmeta) hcl
      have hloc2' : ck2.en.locals.val = self.en.locals.val ++ [(a1, none)] := hloc2
      have hxlen' : x.val = self.en.locals.val.length := hxlen
      have hq2' : QuotePost rows G Δ { self.en with t := t } ck2.en G2 := hq2
      simp only at h
      obtain ⟨values1, hv1, h⟩ := bind_eq_ok h
      have hv1v := Layered.Nbe.vec_push hv1
      have hlocx : ck2.en.locals.val[x.val]? = some (a1, none) := by rw [hloc2', hxlen']; simp
      have hvx : VarOK ck2.en.t.scope.nodes ck2.en.locals val (x, ra1) :=
        ⟨a1, none, hcellx, hlocx, hra1.mono hx2⟩
      have hq02 := hqS.trans hq2'
      have hrun1 : OpenedRun ck2.en.t.scope.nodes ck2.en.locals values1.val (qs ++ [(x, ra1)]) := by
        rw [hv1v]
        refine (hopen.grow hq02.xN hq02.locals).push hvx ?_
        intro p hp
        obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hp
        have := hv.lt_len
        rw [hxlen']
        omega
      obtain ⟨G', qs', rbF, hqR, hmR, hgR, hstabR, hrunR, hfreshR, hpeelR, hnpR, hrR⟩ :=
        ih _ _ _ _ _ h vs rest ck' rfl G2 Δ hq2'.inv hq2'.outer hm2 rb1 (hrb1.mono hq02.xN) _ hrun1
      have hl02 : self.en.locals.val.length ≤ ck2.en.locals.val.length := by rw [hloc2']; simp
      refine ⟨G', (x, ra1) :: qs', rbF, hq02.trans hqR, hmR, fun hgI => hgR ((hgg hgI).of_eq hg2 hq2'.xN hq2'.xL),
        fun g0 hg0 => by rw [← hsome g0 hg0]; exact hstabR g hg2, by simpa using hrunR, fun q hq => ?_,
        .cons ⟨g, hstabR g hg2, hUn⟩ (by simpa using hpeelR), hnpR, by simpa using hrR⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · change self.en.locals.val.length ≤ x.val; omega
      · have := hfreshR q hq; omega
  | _ =>
    all_goals
      obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
      obtain ⟨hqS, hrS⟩ := subst_many_post hF hinv ho hmeta hloc hrb hargs hsm
      have hnpB : ∀ a b, rb ≠ .pi a b := by
        intro a b hab
        subst hab
        cases hrb with | pi hc _ _ => rw [hcell] at hc; cases hc
      exact ⟨G, [], rb, hqS, hmeta, fun hgI => hgI.mono hqS.xN hqS.xL, fun _ h => h,
        by simpa using hopen.grow hqS.xN hqS.locals, fun _ hq => (by cases hq),
        .nil, hnpB, by simpa using hrS⟩

include hF in
/-- `Checker::telescope` reopening a recursive field's type in `minor_premise` once the opened
handles are used up: each further Π binder opens a fresh checked local at its unannotated domain. -/
theorem rec_tail_loop_ok (opened : alloc.vec.Vec U32) :
    ∀ (self : check.Checker) (next : inductive.minor_premise.closure) (values : alloc.vec.Vec U32) (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = ok out → next = opened →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld self.en) G Δ self.en → OuterOK rows self.en →
        self.en.«meta».val = [] →
      ∀ rb, RawTermDenotes (arenaCell self.en.t.scope.nodes) body rb →
      ∀ qs, List.Forall₂ (VarOK self.en.t.scope.nodes self.en.locals) values.val qs →
        opened.val.length ≤ values.val.length →
      ∃ G' ws qs' rbF, QuotePost rows G Δ self.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
        (GadgetsInv self.en.t rows self.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
        (∀ g, self.gadgets = some g → ck'.gadgets = some g) ∧
        vs.val = values.val ++ ws ∧ OpenedRun ck'.en.t.scope.nodes ck'.en.locals ws qs' ∧
        (∀ q ∈ qs', self.en.locals.val.length ≤ q.1.val) ∧ FieldPeel ck'.gadgets rb qs qs' rbF ∧ (∀ a b, rbF ≠ .pi a b) ∧
        RawTermDenotes (arenaCell ck'.en.t.scope.nodes) rest
          (rbF.substBlock ((qs ++ qs').map fun q => RawTerm.free q.1) 0) := by
  partial_induct check.Checker.telescope_loop
  intro loop ih self next values body out h hnext vs rest ck' hout G Δ hinv ho hmeta rb hrb qs hvq hge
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
  have hdv : (alloc.vec.Vec.deref values).val = values.val := by simp [alloc.vec.Vec.deref]
  have hargs : List.Forall₂ (RawTermDenotes (arenaCell self.en.t.scope.nodes)) (alloc.vec.Vec.deref values).val
      (qs.map fun q => RawTerm.free q.1) := by
    rw [hdv]; exact varOK_args hvq
  have hloc : (alloc.vec.Vec.deref values).val ≠ [] → self.en.locals.val ≠ [] := by
    intro hne hnil
    rw [hdv] at hne
    obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨q, hq⟩ := forall₂_mem_left hvq (by rw [hp]; exact List.mem_cons_self)
    have := hq.lt_len
    rw [hnil] at this
    simp at this
  cases n with
  | Pi a b =>
    obtain ⟨ra, rb1, rfl, hra, hrb1⟩ := raw_inv hcell hrb
    obtain ⟨⟨d, t⟩, hsm, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hqS, hrd⟩ := subst_many_post hF hinv ho hmeta hloc hra hargs hsm
    obtain ⟨⟨⟨r, self1⟩, next1⟩, hcm, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    unfold inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hcm
    obtain ⟨o3, ho3c, hcm⟩ := bind_eq_ok hcm
    have hcm' := Result.ok_injective hcm
    try simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    split at ho3c
    · rename_i hlt
      simp only [alloc.vec.Vec.len] at hlt
      scalar_tac
    obtain ⟨⟨a1, ckU⟩, hun, ho3c⟩ := bind_eq_ok ho3c
    try simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    obtain ⟨g, rfl, hsome, hnone, hunr⟩ := unannotated_ok hqS.outer.store.terms.nodesWF hun
    have hgg : GadgetsInv self.en.t rows self.gadgets → GadgetsInv t rows (some g) := fun hgI =>
      gadgets_after (ck := { self with en := { self.en with t := t } }) hqS.outer.env.table
        hqS.outer.store.terms.nodesWF hqS.outer.levels.mem (hgI.mono hqS.xN hqS.xL) hsome hnone
    obtain ⟨⟨r1, ck2⟩, hcl, ho3c⟩ := bind_eq_ok ho3c
    try simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    cases r1 with
    | Err _ =>
      have ho3e := (Result.ok_injective ho3c).symm
      subst ho3e
      simp only [Prod.mk.injEq] at hcm'
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcm'
      subst hc1 hc2 hc3
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      have ho3e := (Result.ok_injective ho3c).symm
      subst ho3e
      simp only [Prod.mk.injEq] at hcm'
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcm'
      subst hc1 hc2 hc3
      obtain ⟨ra1, hra1, hUn⟩ := hunr _ hrd
      obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, hg2, G2, hq2, hm2, -⟩ :=
        checked_local_ok hF (ck := { ({ self with en := { self.en with t := t } } : check.Checker) with
          gadgets := some g }) hqS.inv hqS.outer (by rw [hqS.meta]; exact hmeta) hcl
      have hloc2' : ck2.en.locals.val = self.en.locals.val ++ [(a1, none)] := hloc2
      have hxlen' : x.val = self.en.locals.val.length := hxlen
      have hq2' : QuotePost rows G Δ { self.en with t := t } ck2.en G2 := hq2
      simp only at h
      obtain ⟨values1, hv1, h⟩ := bind_eq_ok h
      have hv1v := Layered.Nbe.vec_push hv1
      have hlocx : ck2.en.locals.val[x.val]? = some (a1, none) := by rw [hloc2', hxlen']; simp
      have hvx : VarOK ck2.en.t.scope.nodes ck2.en.locals val (x, ra1) :=
        ⟨a1, none, hcellx, hlocx, hra1.mono hx2⟩
      have hq02 := hqS.trans hq2'
      have hvq1 : List.Forall₂ (VarOK ck2.en.t.scope.nodes ck2.en.locals) values1.val (qs ++ [(x, ra1)]) := by
        rw [hv1v]
        exact forall₂_append' (hvq.imp fun _ _ hv => hv.grow hq02.xN hq02.locals) (.cons hvx .nil)
      obtain ⟨G', ws, qs', rbF, hqR, hmR, hgR, hstabR, hvsR, hrunR, hfreshR, hpeelR, hnpR, hrR⟩ :=
        ih _ _ _ _ _ h rfl vs rest ck' rfl G2 Δ hq2'.inv hq2'.outer hm2 rb1 (hrb1.mono hq02.xN) _ hvq1 (by rw [hv1v]; simp; omega)
      have hl2 : ck2.en.locals.val.length = x.val + 1 := by rw [hloc2', hxlen']; simp
      have hvxR : VarOK ck'.en.t.scope.nodes ck'.en.locals val (x, ra1) := hvx.grow hqR.xN hqR.locals
      refine ⟨G', val :: ws, (x, ra1) :: qs', rbF, hq02.trans hqR, hmR,
        fun hgI => hgR ((hgg hgI).of_eq hg2 hq2'.xN hq2'.xL),
        fun g0 hg0 => by rw [← hsome g0 hg0]; exact hstabR g hg2, by rw [hvsR, hv1v]; simp,
        ⟨.cons hvxR hrunR.1, List.Pairwise.cons (fun q hq => ?_) hrunR.2⟩, fun q hq => ?_,
        .cons ⟨g, hstabR g hg2, hUn⟩ (by simpa using hpeelR), hnpR, by simpa using hrR⟩
      · have := hfreshR q hq; change x.val < q.1.val; omega
      · rcases List.mem_cons.mp hq with rfl | hq
        · change self.en.locals.val.length ≤ x.val; omega
        · have := hfreshR q hq; omega
  | _ =>
    all_goals
      obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
      obtain ⟨hqS, hrS⟩ := subst_many_post hF hinv ho hmeta hloc hrb hargs hsm
      have hnpB : ∀ a b, rb ≠ .pi a b := by
        intro a b hab
        subst hab
        cases hrb with | pi hc _ _ => rw [hcell] at hc; cases hc
      exact ⟨G, [], [], rb, hqS, hmeta, fun hgI => hgI.mono hqS.xN hqS.xL, fun _ h => h, by simp, ⟨.nil, .nil⟩, fun _ hq => (by cases hq), .nil,
        hnpB, by simpa using hrS⟩

include hF in
/-- `Checker::telescope` reopening a recursive field's type in `minor_premise`
(`inductive.rs:1563-1570`): the leading Π binders take the opened handles (the parameters and earlier
fields), and the binders after them open fresh checked locals at their unannotated domains. -/
theorem rec_field_tele_loop_ok (opened : alloc.vec.Vec U32) :
    ∀ (k : Nat) (self : check.Checker) (next : inductive.minor_premise.closure) (values : alloc.vec.Vec U32) (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = ok out → next = opened →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld self.en) G Δ self.en → OuterOK rows self.en →
        self.en.«meta».val = [] →
      ∀ rb, RawTermDenotes (arenaCell self.en.t.scope.nodes) body rb →
      ∀ oqs, List.Forall₂ (VarOK self.en.t.scope.nodes self.en.locals) opened.val oqs →
      ∀ m, m ≤ opened.val.length → values.val = opened.val.take m → opened.val.length - m = k →
      ∃ G' n ws qs' rbM rbF, QuotePost rows G Δ self.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
        (GadgetsInv self.en.t rows self.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
        (∀ g, self.gadgets = some g → ck'.gadgets = some g) ∧
        m ≤ n ∧ n ≤ opened.val.length ∧ (n < opened.val.length → ws = []) ∧
        vs.val = opened.val.take n ++ ws ∧ OpenedRun ck'.en.t.scope.nodes ck'.en.locals ws qs' ∧
        (∀ q ∈ qs', self.en.locals.val.length ≤ q.1.val) ∧ PeelRaw rb (n - m) rbM ∧
        FieldPeel ck'.gadgets rbM (oqs.take n) qs' rbF ∧ (∀ a b, rbF ≠ .pi a b) ∧
        RawTermDenotes (arenaCell ck'.en.t.scope.nodes) rest
          (rbF.substBlock ((oqs.take n ++ qs').map fun q => RawTerm.free q.1) 0) := by
  intro k
  induction k with
  | zero =>
    intro self next values body out h hnext vs rest ck' hout G Δ hinv ho hmeta rb hrb oqs hos m hm hvals hk
    have hlen : values.val.length = m := by rw [hvals]; simp; omega
    have hmo : ¬ m < opened.val.length := by omega
    have hmeq : m = opened.val.length := by omega
    have hvq : List.Forall₂ (VarOK self.en.t.scope.nodes self.en.locals) values.val (oqs.take m) := by
      rw [hvals]; exact forall₂_take' m hos
    obtain ⟨G', ws, qs', rbF, hqR, hmR, hgR, hstabR, hvsR, hrunR, hfreshR, hpeelR, hnpR, hrR⟩ :=
      rec_tail_loop_ok hF opened self next values body out h hnext
        vs rest ck' hout G Δ hinv ho hmeta rb hrb _ hvq (by omega)
    exact ⟨G', m, ws, qs', rb, rbF, hqR, hmR, hgR, hstabR, le_refl _, hm, fun h => absurd h hmo, by rw [hvsR, hvals],
      hrunR, hfreshR, by simpa using PeelRaw.zero, hpeelR, hnpR, hrR⟩
  | succ k ih =>
    intro self next values body out h hnext vs rest ck' hout G Δ hinv ho hmeta rb hrb oqs hos m hm hvals hk
    have hlen : values.val.length = m := by rw [hvals]; simp; omega
    have hmo : m < opened.val.length := by omega
    unfold check.Checker.telescope_loop at h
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
    have hdv : (alloc.vec.Vec.deref values).val = opened.val.take m := by
      rw [← hvals]; simp [alloc.vec.Vec.deref]
    have hargs : List.Forall₂ (RawTermDenotes (arenaCell self.en.t.scope.nodes)) (alloc.vec.Vec.deref values).val
        ((oqs.take m).map fun q => RawTerm.free q.1) := by
      rw [hdv]; exact varOK_args (forall₂_take' m hos)
    have hloc : (alloc.vec.Vec.deref values).val ≠ [] → self.en.locals.val ≠ [] := by
      intro hne hnil
      rw [hdv] at hne
      obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨q, hq⟩ := forall₂_mem_left hos (List.mem_of_mem_take (by rw [hp]; exact List.mem_cons_self))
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
      unfold inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hcm
      obtain ⟨o3, ho3c, hcm⟩ := bind_eq_ok hcm
      have hcm' := Result.ok_injective hcm
      try simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
      split at ho3c
      swap
      · rename_i hge
        simp only [alloc.vec.Vec.len] at hge
        scalar_tac
      obtain ⟨v, hv, ho3c⟩ := bind_eq_ok ho3c
      have hv' := Layered.Nbe.Physical.vec_index_usize_eq hv
      have ho3e := (Result.ok_injective ho3c).symm
      subst ho3e
      simp only [Prod.mk.injEq] at hcm'
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcm'
      subst hc1 hc2 hc3
      simp only at h
      obtain ⟨values1, hv1, h⟩ := bind_eq_ok h
      have hv1v := Layered.Nbe.vec_push hv1
      have hvi : opened.val[m]? = some v := by
        have : (alloc.vec.Vec.len values).val = m := by simp [alloc.vec.Vec.len, hlen]
        rw [this] at hv'; exact hv'
      obtain ⟨hlt, hpv⟩ := List.getElem?_eq_some_iff.mp hvi
      obtain ⟨G', n', ws, qs', rbM, rbF, hqR, hmR, hgR, hstabR, hle, hn', hws, hvs, hrunR, hfreshR, hpeel, hfp, hnp,
          hrR⟩ :=
        ih _ _ _ _ _ h rfl vs rest ck' rfl G Δ hqS.inv hqS.outer (by rw [hqS.meta]; exact hmeta) rb1
          (hrb1.mono hqS.xN) oqs (hos.imp fun _ _ hv => hv.grow hqS.xN hqS.locals) (m + 1) (by omega)
          (by rw [hv1v, hvals, List.take_add_one, List.getElem?_eq_getElem hlt, hpv]; rfl) (by omega)
      have hlS : self.en.locals.val.length ≤ ({ self.en with t := t } : nbe.Engine).locals.val.length :=
        le_refl _
      refine ⟨G', n', ws, qs', rbM, rbF, hqS.trans hqR, hmR, fun hgI => hgR (hgI.mono hqS.xN hqS.xL), hstabR, by omega, hn', hws, hvs, hrunR,
        fun q hq => le_trans hlS (hfreshR q hq), ?_, hfp, hnp, hrR⟩
      have hsub : n' - m = (n' - (m + 1)) + 1 := by omega
      rw [hsub]
      exact .succ hpeel
    | _ =>
      all_goals
        obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
        try simp only [Aeneas.Std.uncurry_apply_pair] at h
        have h' := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
        obtain ⟨hqS, hrS⟩ := subst_many_post hF hinv ho hmeta hloc hrb hargs hsm
        have hnpB : ∀ a b, rb ≠ .pi a b := by
          intro a b hab
          subst hab
          cases hrb with | pi hc _ _ => rw [hcell] at hc; cases hc
        exact ⟨G, m, [], [], rb, rb, hqS, hmeta, fun hgI => hgI.mono hqS.xN hqS.xL, fun _ h => h, le_refl _, hm, fun _ => rfl, by simp [hvals], ⟨.nil, .nil⟩,
          fun _ hq => (by cases hq), by simpa using PeelRaw.zero, .nil, hnpB, by simpa using hrS⟩

include hF in
/-- `inductive.rs:ctor_fields`: the constructor type peels one Π binder per block parameter,
instantiated at the parameters; the remaining Π binders open fresh checked field locals, and the
returned type is the final body instantiated at the parameters and the fields. -/
theorem ctor_fields_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {c : inductive.Ctor}
    {params : Slice U32} {fields : alloc.vec.Vec U32} {ret : U32}
    (h : inductive.ctor_fields ck c params = ok (.Ok (fields, ret), ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    {rc : RawTerm} (hrc : RawTermDenotes (arenaCell ck.en.t.scope.nodes) c.d.ty rc)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope.nodes ck.en.locals) params.val pqs) :
    ∃ G' rbP qs rbF, QuotePost rows G Δ ck.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
      (GadgetsInv ck.en.t rows ck.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
      (∀ g, ck.gadgets = some g → ck'.gadgets = some g) ∧
      PeelRaw rc params.val.length rbP ∧
      (∃ h, RawTermDenotes (arenaCell ck'.en.t.scope.nodes) h (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0)) ∧
      OpenedRun ck'.en.t.scope.nodes ck'.en.locals fields.val qs ∧
      (∀ q ∈ qs, ck.en.locals.val.length ≤ q.1.val) ∧
      FieldPeel ck'.gadgets (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0) [] qs rbF ∧ (∀ a b, rbF ≠ .pi a b) ∧
      RawTermDenotes (arenaCell ck'.en.t.scope.nodes) ret (rbF.substBlock (qs.map fun q => RawTerm.free q.1) 0) := by
  unfold inductive.ctor_fields check.Checker.telescope at h
  obtain ⟨⟨r, ck1⟩, h1, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    obtain ⟨ps, ty⟩ := val
    change (if ps.len < params.len then _ else _) = _ at h
    split at h
    · obtain ⟨e, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    · rename_i hge
      obtain ⟨G1, n, rbP, hq1, hm1, hg1, -, hn, hvs, hpeel, hr1⟩ :=
        tele_params_loop_ok hF params _ _ _ _ _ h1 rfl ps ty ck1 rfl G Δ hinv ho hmeta rc hrc pqs hps 0
          (Nat.zero_le _) (by simp [alloc.vec.Vec.new])
      have hlen : ps.val.length = n := by
        rw [hvs, List.length_take]; omega
      have hge' : params.val.length ≤ ps.val.length := by
        simp only [alloc.vec.Vec.len, Slice.len] at hge; scalar_tac
      have hnl : n = params.val.length := by omega
      subst hnl
      have hpl : pqs.length = params.val.length := hps.length_eq.symm
      rw [List.take_of_length_le (by omega)] at hr1
      obtain ⟨G', qs, rbF, hq2, hm2, hgR, hstabR, hrun, hfr, hfp, hnp, hr2⟩ :=
        tele_fields_loop_ok hF _ _ _ _ _ h fields ret ck' rfl G1 Δ hq1.inv hq1.outer hm1 _ hr1 []
          ⟨.nil, .nil⟩
      refine ⟨G', rbP, qs, rbF, hq1.trans hq2, hm2, fun hgI => hgR (hgI.of_eq hg1 hq1.xN hq1.xL), fun g hg => hstabR g (by rw [hg1]; exact hg),
        by simpa using hpeel, ⟨_, hr1.mono hq2.xN⟩, by simpa using hrun, fun q hq => ?_,
        hfp, hnp, by simpa using hr2⟩
      have := hfr q hq
      have := hq1.locals
      obtain ⟨added, hadd⟩ := this
      have : ck.en.locals.val.length ≤ ck1.en.locals.val.length := by rw [hadd]; simp
      omega

#print axioms checker_pi_ok
#print axioms binder_locals_loop_ok
#print axioms scope_write_post
#print axioms apps_post
#print axioms constant_post
#print axioms instantiate_pis_loop_ok
#print axioms index_locals_loop_ok
#print axioms motive_info_ok
#print axioms motive_infos_loop_ok
#print axioms tele_params_loop_ok
#print axioms tele_fields_loop_ok
#print axioms ctor_fields_ok
#print axioms rec_tail_loop_ok
#print axioms rec_field_tele_loop_ok

end Layered.Check
