import Layered.Check.ExposeHead

/-!
# Stripping Gadget Annotations (`inductive::unannotated`)

`unannotated` peels leading applications of the block's gadget constants off a field domain: a unary
gadget `u a` becomes `a` and a binary gadget `b x y` becomes `x`. It reads the term store and
changes only the checker's gadget cache.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- `raw'` is `raw` with leading gadget annotations stripped. -/
inductive Unannotates (unary binary : List (Option U32)) : RawTerm → RawTerm → Prop
  | refl {r : RawTerm} : Unannotates unary binary r r
  | unary {n : U32} {us : List U32} {a r' : RawTerm} : some n ∈ unary →
      Unannotates unary binary a r' → Unannotates unary binary (.app (.const n us) a) r'
  | binary {n : U32} {us : List U32} {x y r' : RawTerm} : some n ∈ binary →
      Unannotates unary binary x r' → Unannotates unary binary (.app (.app (.const n us) x) y) r'

theorem contains_option_u32 {s : Slice (Option U32)} {x : Option U32}
    (h : core.slice.Slice.contains
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32) s x = ok true) :
    x ∈ s.val := by
  unfold core.slice.Slice.contains at h
  generalize s.val = l at h
  induction l with
  | nil =>
    have h' : (ok false : Result Bool) = ok true := h
    cases Result.ok_injective h'
  | cons y l ih =>
    simp only [List.anyM] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      have hxy : x = y := by
        cases x <;> cases y <;>
          simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU32]
      exact hxy ▸ List.mem_cons_self
    | false => exact List.mem_cons_of_mem _ (ih h)

/-- `inductive::unannotated` loop (`inductive.rs:403-425`). -/
theorem unannotated_loop_ok :
    ∀ (t : term.Terms) (e : env.Environment) (c : synthetic.Context) (s : nbe.Store)
      (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec (Std.U32 × (Option Std.U32)))
      (v2 : alloc.vec.Vec (Std.U32 × Std.U32)) (t1 : table.Table nbe.V) (t2 : table.Table nbe.V)
      (v3 : alloc.vec.Vec (Option nbe.V)) (i : Std.U32) (b : Bool) (k : nbe.Known) (o : Option Bool)
      (b1 : Bool) (i1 : Std.U32) (i2 : Std.U32) (i3 : Std.U32) (b2 : limits.Budget)
      (a : nbe.reduction.Admission) (b3 : Bool) (i4 : Std.U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
      (o1 : Option Std.U32) (b4 : Bool) (g : inductive.Gadgets) (ty : Std.U32) (gadgets : inductive.Gadgets)
      (e1 : Std.U32) (r : U32),
      inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4 v4 o1 b4 g ty
        gadgets e1 = ok r →
      InMemoryArenaWF t.scope.nodes → ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) e1 raw →
        ∃ raw', RawTermDenotes (arenaCell t.scope.nodes) r raw' ∧
          Unannotates gadgets.unary.val gadgets.binary.val raw raw' := by
  partial_induct inductive.unannotated_loop
  intro loop ih t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4 v4 o1 b4 g ty gadgets e1 r h
    hw raw hr
  have hstop : r = e1 → ∃ raw', RawTermDenotes (arenaCell t.scope.nodes) r raw' ∧
      Unannotates gadgets.unary.val gadgets.binary.val raw raw' := fun hre => ⟨raw, hre ▸ hr, .refl⟩
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  simp only [lift, bind_ok] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  have hcell := arena_index_cell hw hn
  rw [cast_usize_val] at hcell
  have hraw := raw_inv hcell hr
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  split at hs2
  · -- `App f a1`
    rename_i f a1
    simp only [RawOfNode] at hraw
    obtain ⟨rf, ra, rfl, hf, ha⟩ := hraw
    obtain ⟨n1, hn1, hs2⟩ := bind_eq_ok hs2
    have hcf := arena_index_cell hw hn1
    rw [cast_usize_val] at hcf
    have hrf := raw_inv hcf hf
    obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
    split at hs3
    · -- `Const n2 _`
      rename_i n2 us
      simp only [RawOfNode] at hrf
      subst hrf
      obtain ⟨bb, hbb, hs3⟩ := bind_eq_ok hs3
      cases bb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs3
        cases Result.ok_injective hs3
        simp only [bind_ok] at hs2
        cases Result.ok_injective hs2
        simp only at h
        cases Result.ok_injective h
        exact hstop rfl
      | true =>
        simp only [↓reduceIte] at hs3
        cases Result.ok_injective hs3
        have hmem := contains_option_u32 hbb
        rw [Array.val_to_slice] at hmem
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at hs2
        cases Result.ok_injective hs2
        simp only at h
        obtain ⟨raw', hr', hu⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hw _ ha
        exact ⟨raw', hr', .unary hmem hu⟩
    · -- `App g1 b5`
      rename_i g1 b5
      simp only [RawOfNode] at hrf
      obtain ⟨rg, rb, rfl, hg, hb⟩ := hrf
      obtain ⟨n2, hn2, hs3⟩ := bind_eq_ok hs3
      have hcg := arena_index_cell hw hn2
      rw [cast_usize_val] at hcg
      have hrg := raw_inv hcg hg
      obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
      split at hs4
      · rename_i n3 us
        simp only [RawOfNode] at hrg
        subst hrg
        obtain ⟨bb, hbb, hs4⟩ := bind_eq_ok hs4
        cases bb with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs4
          cases Result.ok_injective hs4
          simp only at hs3
          cases Result.ok_injective hs3
          simp only [bind_ok] at hs2
          cases Result.ok_injective hs2
          simp only at h
          cases Result.ok_injective h
          exact hstop rfl
        | true =>
          simp only [↓reduceIte] at hs4
          cases Result.ok_injective hs4
          have hmem := contains_option_u32 hbb
          rw [Array.val_to_slice] at hmem
          simp only at hs3
          cases Result.ok_injective hs3
          simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at hs2
          cases Result.ok_injective hs2
          simp only at h
          obtain ⟨raw', hr', hu⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hw _ hb
          exact ⟨raw', hr', .binary hmem hu⟩
      · cases Result.ok_injective hs4
        simp only at hs3
        cases Result.ok_injective hs3
        simp only [bind_ok] at hs2
        cases Result.ok_injective hs2
        simp only at h
        cases Result.ok_injective h
        exact hstop rfl
    · cases Result.ok_injective hs3
      simp only [bind_ok] at hs2
      cases Result.ok_injective hs2
      simp only at h
      cases Result.ok_injective h
      exact hstop rfl
  · cases Result.ok_injective hs2
    simp only at h
    cases Result.ok_injective h
    exact hstop rfl

/-- `inductive::unannotated` (`inductive.rs:403-425`): the result strips gadget annotations off the
domain, and only the checker's gadget cache changes. -/
theorem unannotated_ok {ck ck' : check.Checker} {ty e : U32} (hw : InMemoryArenaWF ck.en.t.scope.nodes)
    (h : inductive.unannotated ck ty = ok (e, ck')) :
    ∃ g : inductive.Gadgets, ck' = { ck with gadgets := some g } ∧ (∀ g0, ck.gadgets = some g0 → g = g0) ∧
      (ck.gadgets = none → inductive.Gadgets.find ck.en.t ck.en.env ck.en.context = ok g) ∧
      ∀ raw, RawTermDenotes (arenaCell ck.en.t.scope.nodes) ty raw →
        ∃ raw', RawTermDenotes (arenaCell ck.en.t.scope.nodes) e raw' ∧
          Unannotates g.unary.val g.binary.val raw raw' := by
  unfold inductive.unannotated at h
  obtain ⟨⟨g, gadgets⟩, hg, h⟩ := bind_eq_ok h
  have hgg : gadgets = g ∧ (∀ g0, ck.gadgets = some g0 → g = g0) ∧
      (ck.gadgets = none → inductive.Gadgets.find ck.en.t ck.en.env ck.en.context = ok g) := by
    split at hg
    · rename_i hn
      obtain ⟨g1, hf, hg⟩ := bind_eq_ok hg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
      exact ⟨rfl, fun g0 h0 => (by rw [hn] at h0; cases h0), fun _ => hf⟩
    · rename_i g1 hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
      exact ⟨rfl, fun g0 h0 => (by rw [hs] at h0; exact Option.some.inj h0), fun h0 => (by rw [hs] at h0; cases h0)⟩
  obtain ⟨hgg, hsome, hnone⟩ := hgg
  subst hgg
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨gadgets, rfl, hsome, hnone, fun raw hraw => unannotated_loop_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ hr hw raw hraw⟩

#print axioms unannotated_ok

/-- A gadget `n` with Lean's canonical definition over the rows `rows` and the terms `t`: a safe
definition with one universe parameter `p` whose value is `fun (α : Sort p) => α` or, for a binary
gadget, `fun (α : Sort p) _ => α`. -/
def GadgetOK (t : term.Terms) (rows : U32 → Option env.Decl) (binary : Bool) (n : U32) : Prop :=
  ∃ (d : env.Decl) (value : U32) (hints : env.Hints) (sort body l p : U32),
    rows n = some d ∧ d.kind = .Definition value hints ∧ d.unsafe_ = false ∧ d.«partial» = false ∧
    d.params.val = [p] ∧ arenaCell t.scope.nodes value.val = some (.Lam sort body) ∧
    arenaCell t.scope.nodes sort.val = some (.«Sort» l) ∧ arenaCell t.u.levels l.val = some (.Param p) ∧
    (binary = false → arenaCell t.scope.nodes body.val = some (.Bound 0#u32)) ∧
    (binary = true → ∃ a b, arenaCell t.scope.nodes body.val = some (.Lam a b) ∧
      arenaCell t.scope.nodes b.val = some (.Bound 1#u32))

/-- The gadgets of `Gadgets::find` all have Lean's canonical definitions. -/
def GadgetsOK (t : term.Terms) (rows : U32 → Option env.Decl) (g : inductive.Gadgets) : Prop :=
  (∀ n, some n ∈ g.unary.val → GadgetOK t rows false n) ∧ (∀ n, some n ∈ g.binary.val → GadgetOK t rows true n)

theorem GadgetOK.mono {t t' : term.Terms} {rows rows' : U32 → Option env.Decl} {binary : Bool} {n : U32}
    (h : GadgetOK t rows binary n) (hn : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hl : ArenaExtends t.u.levels t'.u.levels) (hsub : ∀ m d, rows m = some d → rows' m = some d) :
    GadgetOK t' rows' binary n := by
  obtain ⟨d, value, hints, sort, body, l, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨d, value, hints, sort, body, l, p, hsub _ _ h1, h2, h3, h4, h5, hn _ _ h6, hn _ _ h7, hl _ _ h8,
    fun hb => hn _ _ (h9 hb), fun hb => (h10 hb).imp fun _ ⟨b, hb1, hb2⟩ => ⟨b, hn _ _ hb1, hn _ _ hb2⟩⟩

/-- One lookup of `Gadgets::find` (`inductive.rs:363-391`): a found gadget has its canonical definition. -/
theorem gadget_find_call_ok {e : env.Environment} {ctx : synthetic.Context} {t : term.Terms}
    {rows : U32 → Option env.Decl} {nm : Str} {binary : Bool} {n : U32} (hrows : EnvRows e rows)
    (hwn : InMemoryArenaWF t.scope.nodes) (hwl : InMemoryArenaWF t.u.levels)
    (h : inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call (e, ctx, t)
      (nm, binary) = ok (some n)) : GadgetOK t rows binary n := by
  unfold inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call at h
  obtain ⟨o, -, h1⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h1
  | some val =>
  simp only [env.Environment.impl.decls, bind_ok] at h1
  obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
  have hm := hrows.map val
  unfold lookupDeclInMap at hm
  rw [show alloc.sync.Arc.deref e.decls = e.decls from rfl, hm] at ho1
  cases Result.ok_injective ho1
  cases hr : rows val with
  | none => rw [hr] at h2; cases Result.ok_injective h2
  | some d =>
  rw [hr] at h2
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h2
  cases hk : d.kind with
  | Definition value hints =>
    rw [hk] at h2
    simp only at h2
    cases hu : d.unsafe_
    · cases hp : d.«partial»
      · simp only [hu, hp, Bool.false_eq_true, ↓reduceIte] at h2
        split at h2
        · cases Result.ok_injective h2
        rename_i hlen
        have hlen1 : d.params.val.length = 1 := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen
          have := congrArg UScalar.val hlen
          simpa using this
        obtain ⟨p, hpv⟩ := List.length_eq_one_iff.mp hlen1
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h2
        simp only [bind_ok] at h2
        obtain ⟨nv, hnv, h3⟩ := bind_eq_ok h2
        have hcv := arena_index_cell hwn hnv
        rw [cast_usize_val] at hcv
        cases nv with
        | Lam sort body =>
          simp only at h3
          obtain ⟨ns, hns, h4⟩ := bind_eq_ok h3
          have hcs := arena_index_cell hwn hns
          rw [cast_usize_val] at hcs
          cases ns with
          | «Sort» l =>
            simp only at h4
            obtain ⟨u, hu', h5⟩ := bind_eq_ok h4
            have hcl := arena_index_cell hwl hu'
            rw [cast_usize_val] at hcl
            obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
            have hbp : b = true → u = .Param p := by
              intro hbt
              subst hbt
              cases u with
              | Param p' =>
                simp only at hb
                obtain ⟨i4, hi4, hb'⟩ := bind_eq_ok hb
                have h0 := Layered.Nbe.vec_index hi4
                rw [hpv] at h0
                have this : ([p] : List U32)[0]? = some i4 := h0
                simp only [List.getElem?_cons_zero, Option.some.injEq] at this
                split at hb'
                · rename_i hpp; rw [hpp, this]
                · cases Result.ok_injective hb'
              | _ => cases Result.ok_injective hb
            cases b with
            | false => cases Result.ok_injective h6
            | true =>
              have hup := hbp rfl
              subst hup
              simp only [↓reduceIte] at h6
              obtain ⟨s1, hs1, h7⟩ := bind_eq_ok h6
              -- the body's final bound variable
              have hfin : ∀ body1 : U32, s1 = .inl body1 → val = n ∧
                  arenaCell t.scope.nodes body1.val = some (.Bound (core.convert.num.FromU32Bool.from binary)) := by
                intro body1 hs1e
                subst hs1e
                simp only at h7
                obtain ⟨n2, hn2, h8⟩ := bind_eq_ok h7
                have hc2 := arena_index_cell hwn hn2
                rw [cast_usize_val] at hc2
                cases n2 with
                | Bound i5 =>
                  simp only at h8
                  by_cases hi5 : i5 = core.convert.num.FromU32Bool.from binary
                  · simp only [hi5, ↓reduceIte, core.bool.Bool.then_some] at h8
                    exact ⟨Option.some.inj (Result.ok_injective h8), by rw [hc2, hi5]⟩
                  · simp [hi5, core.bool.Bool.then_some] at h8
                | _ => all_goals (simp [core.bool.Bool.then_some] at h8)
              cases binary with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                have hs1e := (Result.ok_injective hs1).symm
                obtain ⟨rfl, hb0⟩ := hfin body hs1e
                exact ⟨d, value, hints, sort, body, l, p, hr, hk, hu, hp, hpv, hcv, hcs, hcl,
                  fun _ => by rw [hb0]; rfl, (fun h => by cases h)⟩
              | true =>
                simp only [↓reduceIte] at hs1
                obtain ⟨nb, hnb, hs2⟩ := bind_eq_ok hs1
                have hcb := arena_index_cell hwn hnb
                rw [cast_usize_val] at hcb
                cases nb with
                | Lam a1 b1 =>
                  have hs1e := (Result.ok_injective hs2).symm
                  obtain ⟨rfl, hb1⟩ := hfin b1 hs1e
                  exact ⟨d, value, hints, sort, body, l, p, hr, hk, hu, hp, hpv, hcv, hcs, hcl,
                    (fun h => by cases h), fun _ => ⟨a1, b1, hcb, by rw [hb1]; rfl⟩⟩
                | _ =>
                  all_goals
                    have hs1e := (Result.ok_injective hs2).symm
                    subst hs1e
                    cases Result.ok_injective h7
          | _ => cases Result.ok_injective h4
        | _ => cases Result.ok_injective h3
      · simp [hu, hp] at h2
    · simp [hu] at h2
  | _ => rw [hk] at h2; simp at h2

#print axioms gadget_find_call_ok

/-- `Gadgets::find` (`inductive.rs:363-395`) finds only gadgets with Lean's canonical definitions. -/
theorem gadgets_find_ok {e : env.Environment} {ctx : synthetic.Context} {t : term.Terms}
    {rows : U32 → Option env.Decl} {g : inductive.Gadgets} (hrows : EnvRows e rows)
    (hwn : InMemoryArenaWF t.scope.nodes) (hwl : InMemoryArenaWF t.u.levels)
    (h : inductive.Gadgets.find t e ctx = ok g) : GadgetsOK t rows g := by
  unfold inductive.Gadgets.find at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
  obtain ⟨o2, ho2, h3⟩ := bind_eq_ok h2
  obtain ⟨o3, ho3, h4⟩ := bind_eq_ok h3
  cases Result.ok_injective h4
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hm : some n = o ∨ some n = o1 := by simpa [Array.make] using hn
    rcases hm with hm | hm
    · rw [← hm] at ho; exact gadget_find_call_ok hrows hwn hwl ho
    · rw [← hm] at ho1; exact gadget_find_call_ok hrows hwn hwl ho1
  · have hm : some n = o2 ∨ some n = o3 := by simpa [Array.make] using hn
    rcases hm with hm | hm
    · rw [← hm] at ho2; exact gadget_find_call_ok hrows hwn hwl ho2
    · rw [← hm] at ho3; exact gadget_find_call_ok hrows hwn hwl ho3

#print axioms gadgets_find_ok

/-- The gadgets a checker caches have Lean's canonical definitions over the rows `rows` and the terms `t`. -/
def GadgetsInv (t : term.Terms) (rows : U32 → Option env.Decl) (gs : Option inductive.Gadgets) : Prop :=
  ∀ g, gs = some g → GadgetsOK t rows g

theorem GadgetsInv.mono {t t' : term.Terms} {rows : U32 → Option env.Decl} {gs : Option inductive.Gadgets}
    (h : GadgetsInv t rows gs) (hn : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hl : ArenaExtends t.u.levels t'.u.levels) : GadgetsInv t' rows gs := fun g hg =>
  let ⟨hu, hb⟩ := h g hg
  ⟨fun n hm => (hu n hm).mono hn hl (fun _ _ h => h), fun n hm => (hb n hm).mono hn hl (fun _ _ h => h)⟩

theorem GadgetsOK.mono {t t' : term.Terms} {rows : U32 → Option env.Decl} {g : inductive.Gadgets}
    (h : GadgetsOK t rows g) (hn : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hl : ArenaExtends t.u.levels t'.u.levels) : GadgetsOK t' rows g :=
  ⟨fun n hm => (h.1 n hm).mono hn hl (fun _ _ h => h), fun n hm => (h.2 n hm).mono hn hl (fun _ _ h => h)⟩

theorem GadgetsInv.of_eq {t t' : term.Terms} {rows : U32 → Option env.Decl} {gs gs' : Option inductive.Gadgets}
    (h : GadgetsInv t rows gs) (hgs : gs' = gs) (hn : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hl : ArenaExtends t.u.levels t'.u.levels) : GadgetsInv t' rows gs' := by
  subst hgs; exact h.mono hn hl

/-- The gadget set `inductive::unannotated` uses is canonical: the cached one, or the one `Gadgets::find`
returns over the checker's rows. -/
theorem gadgets_after {ck : check.Checker} {g : inductive.Gadgets} {rows : U32 → Option env.Decl}
    (hrows : EnvRows ck.en.env rows) (hwn : InMemoryArenaWF ck.en.t.scope.nodes)
    (hwl : InMemoryArenaWF ck.en.t.u.levels) (hg : GadgetsInv ck.en.t rows ck.gadgets)
    (hsome : ∀ g0, ck.gadgets = some g0 → g = g0)
    (hnone : ck.gadgets = none → inductive.Gadgets.find ck.en.t ck.en.env ck.en.context = ok g) :
    GadgetsInv ck.en.t rows (some g) := fun g' hg' => by
  cases Option.some.inj hg'
  cases hgs : ck.gadgets with
  | none => exact gadgets_find_ok hrows hwn hwl (hnone hgs)
  | some g0 => rw [hsome g0 hgs]; exact hg g0 hgs

/-- `inductive::unannotated` keeps the cached gadgets canonical: a cached gadget set is kept, and a
missing one is found by `Gadgets::find` over the checker's rows. -/
theorem unannotated_gadgets {ck ck' : check.Checker} {ty e : U32} {rows : U32 → Option env.Decl}
    (hrows : EnvRows ck.en.env rows) (hwn : InMemoryArenaWF ck.en.t.scope.nodes)
    (hwl : InMemoryArenaWF ck.en.t.u.levels) (hg : GadgetsInv ck.en.t rows ck.gadgets)
    (h : inductive.unannotated ck ty = ok (e, ck')) :
    ∃ g, ck' = { ck with gadgets := some g } ∧ (∀ g0, ck.gadgets = some g0 → g = g0) ∧
      GadgetsInv ck.en.t rows (some g) ∧
      ∀ raw, RawTermDenotes (arenaCell ck.en.t.scope.nodes) ty raw →
        ∃ raw', RawTermDenotes (arenaCell ck.en.t.scope.nodes) e raw' ∧
          Unannotates g.unary.val g.binary.val raw raw' := by
  obtain ⟨g, rfl, hsome, hnone, hun⟩ := unannotated_ok hwn h
  exact ⟨g, rfl, hsome, gadgets_after hrows hwn hwl hg hsome hnone, hun⟩

#print axioms unannotated_gadgets

end Layered.Check
