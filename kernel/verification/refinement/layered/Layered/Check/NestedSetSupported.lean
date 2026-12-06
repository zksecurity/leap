import Layered.Check.GenerateNested
import Layered.Check.InductiveEndToEnd
import Metalean.SetSemantics.Consistency.RelativeSoundness

/-!
# Bridging Rust Nested Inductive Admission to `NestedSupported₀` and `Entry.SetSupported`

Derives `Metalean`'s generalized nested-inductive set-model support certificate
(`Inductive.NestedSupported₀ E₀ I` and `Entry.SetSupported E₀ (.inductive I)`) from Rust's
nested inductive admission certificates:

1. **Level-equality bridge (`level_eval_eq_of_terms_level_eq`, `levelRel_of_eval_eq`,
   `levelOk_of_eval_eq`):** turns `universe.Terms.level_eq` into pointwise `Level.eval` equality,
   discharging both `NestedStateValid₀.levelRel` (`I.level ≤ imax I.level L_st`) and
   `NestedStateValid₀.levelOk` (`I.LevelOK L_st`) unconditionally — even when `I.level` can vanish.
2. **Rust `Nested::check_container_levels` certificate extraction (`check_container_levels_cert`):**
   extracts from `inductive.Nested.check_container_levels` (`inductive.rs:2600-2627`) the exact
   container `Const`, inductive row, substituted universe level, `LevelArenaWF tMid.u.levels`, and
   `universe.Terms.level_eq` acceptance for every `(aux, occurrence) ∈ nst.mapping.val`.
3. **Two-world `FamAx` → `NestedSupported₀` & `Entry.SetSupported` (`nestedStateValid₀_of_famAx`,
   `nestedSupported₀_of_positive_states`, `nested_block_admit_and_setSupported`):** composes
   `check_container_levels_cert`, `level_eval_eq_of_terms_level_eq`, `nestedStateValid₀_of_famAx`,
   and `nestedSupported₀_of_positive_states` for positive-level (`Level.one ≤ I.level`) nested
   blocks, deriving `InductiveBlockWF E₀ I`, `EnvWF (E₀.snoc (.inductive I))`,
   `I.NestedSupported₀ E₀`, `Entry.SetSupported E₀ (.inductive I)`, and set-theoretic model
   extension (`Env.Model.{0} (E₀.snoc (.inductive I))`) + consistency without assuming
   `NestedSupported₀`. (Vanishing-level blocks additionally require `Metalean`'s zero-level graph
   certificate alongside `nestedStateValid₀_of_famAx`.)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### 1. Level-Equality & `NestedStateValid₀` Level Bridges -/

/-- `universe.Terms.level_eq t l₁ l₂ = ok true` certifies pointwise semantic equality of the
denoted `Metalean.Level`s under every level valuation. -/
theorem level_eval_eq_of_terms_level_eq {t : term.Terms} {l₁ l₂ : U32} {ul₁ ul₂ : Lvl}
    {ps : List U32} (hnd : ps.Nodup) {lv₁ lv₂ : Level ps.length}
    (hlw : LevelArenaWF t.u.levels)
    (hEv₁ : LvlEval (arenaCell t.u.levels) l₁ ul₁)
    (hEv₂ : LvlEval (arenaCell t.u.levels) l₂ ul₂)
    (hDen₁ : LvlDenotes ps ul₁ lv₁)
    (hDen₂ : LvlDenotes ps ul₂ lv₂)
    (hEq : universe.Terms.level_eq t l₁ l₂ = Result.ok true) :
    ∀ ν : Param ps.length → Nat, lv₁.eval ν = lv₂.eval ν := by
  unfold universe.Terms.level_eq term.Universes.level_eq at hEq
  have hu : ul₁ = ul₂ := verified_universe_equivalent_sound_lvlEval hlw.mem hEv₁ hEv₂ hEq
  subst hu
  intro ν
  let φ : U32 → Nat := fun u =>
    if hmem : u ∈ ps then ν ⟨ps.idxOf u, List.idxOf_lt_length_of_mem hmem⟩ else 0
  have hφ : ∀ i : Param ps.length, φ ps[i.val] = ν i := by
    intro i
    have hmem : ps[i.val] ∈ ps := List.getElem_mem i.isLt
    simp only [φ, hmem, ↓reduceDIte]
    congr 1
    exact Fin.ext (List.Nodup.idxOf_getElem hnd i.val i.isLt)
  exact (hDen₁ ν φ hφ).symm.trans (hDen₂ ν φ hφ)

/-- Pointwise container-level equality `L_st.eval ν = I.level.eval ν` (as checked by
`Nested::check_container_levels`) unconditionally discharges `NestedStateValid₀.levelRel`
(`I.level ≤ imax I.level L_st`), even when `I.level` can vanish at `0`. -/
theorem levelRel_of_eval_eq {ℓ : Nat} {lI lSt : Level ℓ}
    (h : ∀ ν : Param ℓ → Nat, lSt.eval ν = lI.eval ν) :
    lI ≤ Level.imax lI lSt := by
  intro ν
  rw [Level.eval_imax, h ν]
  simp only [Nat.imax]
  split
  · rename_i hz; omega
  · exact Nat.le_max_left _ _

/-- Pointwise container-level equality `L_st.eval ν = I.level.eval ν` unconditionally discharges
`I.LevelOK lSt` (`imax lSt I.level ≤ I.level`), even when `I.level` can vanish at `0`. -/
theorem levelOk_of_eval_eq {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} {lSt : Level ι.nlevels}
    (h : ∀ ν : Param ι.nlevels → Nat, lSt.eval ν = I.level.eval ν) :
    I.LevelOK lSt := by
  intro ν
  rw [Level.eval_imax, h ν]
  simp only [Nat.imax]
  split
  · exact Nat.zero_le _
  · exact Nat.max_le.mpr ⟨le_rfl, le_rfl⟩

/-! ### 2. Extracting `level_eq` Certificates from Rust `Nested::check_container_levels` -/

/-- Exact container-level check certificate witnessed by `Nested::check_container_levels`
(`inductive.rs:2600-2627`) for one `(aux, occurrence)` entry of `nst.mapping`. -/
def ContainerLevelCert (inp inp' : parse.Input) (res : U32) (p : U32 × U32) : Prop :=
  ∃ (head container : U32) (us : expr_ast.universe_args.UniverseArgs)
    (val : env.Decl) (np ni : Usize) (ctors : alloc.vec.Vec U32) (rc rf : Bool) (ns : Usize)
    (al : alloc.vec.Vec U32) (result1 index level : U32) (tPre tMid : term.Terms),
    tPre.scope = inp.t.scope ∧
    ArenaExtends inp.t.u.levels tPre.u.levels ∧
    ArenaExtends tPre.u.levels tMid.u.levels ∧
    ArenaExtends tMid.u.levels inp'.t.u.levels ∧
    LevelArenaWF tMid.u.levels ∧
    inductive.Nested.check_container_levels_loop0_loop0 { inp with t := tPre } p.2 = Result.ok head ∧
    arenaCell inp.t.scope.nodes head.val = some (.Const container us) ∧
    env.Environment.get inp.env container = Result.ok (.Ok val) ∧
    val.kind = .Inductive np ni ctors rc rf ns al result1 index ∧
    (∃ (params : alloc.vec.Vec U32) (s2 : Slice U32),
      alloc.vec.CloneVec.clone core.clone.CloneU32 val.params = Result.ok params ∧
      expr_ast.universe_args.UniverseArgs.as_slice us = Result.ok s2 ∧
      term.Terms.subst_level tPre result1 (alloc.vec.Vec.deref params) s2 = Result.ok (level, tMid)) ∧
    universe.Terms.level_eq tMid level res = Result.ok true

private theorem check_container_levels_loop_cert (ils : Slice U32) (nst : inductive.Nested) (res : U32) :
    ∀ (iter : core.slice.iter.Iter (U32 × U32)) (inp inp' : parse.Input),
      inductive.Nested.check_container_levels_loop0 ils iter nst inp res = Result.ok (.Ok (), inp') →
      StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      inp' = { inp with t := inp'.t } ∧
      inp'.t.scope = inp.t.scope ∧
      TermsGrow inp.t inp'.t ∧
      ∀ p ∈ sliceRest iter, ContainerLevelCert inp inp' res p := by
  partial_induct inductive.Nested.check_container_levels_loop0
  intro loop ih iter inp inp' h hok hlw hinst
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases hlist : sliceRest iter with
  | nil =>
    rw [hlist] at ho
    subst ho
    simp only at h
    cases Result.ok_injective h
    refine ⟨rfl, rfl, TermsGrow.refl _, fun _ hp => by cases hp⟩
  | cons p ps =>
    rw [hlist] at ho hrest
    subst ho
    obtain ⟨aux, occ⟩ := p
    simp only at h
    obtain ⟨head, hhead, h⟩ := bind_eq_ok h
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hst
    cases Result.ok_injective hst
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    simp only [lift] at hi
    cases Result.ok_injective hi
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨n2, hn2, h⟩ := bind_eq_ok h
    rw [node_clone] at hn2
    cases Result.ok_injective hn2
    cases n1 with
    | Const container us =>
      have hcell : arenaCell inp.t.scope.nodes head.val = some (.Const container us) := by
        have hc := arena_index_cell hok.terms.nodesWF hn1
        simpa [cast_usize_val] using hc
      have hlev : ∀ tt : term.Terms, tt.scope = inp.t.scope → StoreOK tt.u.levels tt.scope →
          ∀ x ∈ UniverseArgs.toList us, x.val < arenaLen tt.u.levels := fun tt hsc hok' x hx => by
        rw [hsc] at hok'
        exact hok'.terms.levelsIn _ _ hcell x hx
      simp only at h
      obtain ⟨r, hr, h⟩ := bind_eq_ok h
      cases r with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val =>
        simp only at h
        cases hvk : val.kind with
        | Inductive np ni ctors rc rf ns al result1 index =>
          rw [hvk] at h
          obtain ⟨params, hpar, h⟩ := bind_eq_ok h
          obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
          have hs2v := universe_args_slice hs2
          obtain ⟨⟨level, t0⟩, hsl, h⟩ := bind_eq_ok h
          obtain ⟨ht0, hg0⟩ := subst_level_grow hsl fun hok' x hx =>
            hlev inp.t rfl hok' x (by rw [← hs2v]; exact hx)
          obtain ⟨hok0, hlw0, hinst0, _, hxL0⟩ := hg0 hok hlw hinst
          obtain ⟨b, hb, h⟩ := bind_eq_ok h
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            cases (Prod.mk.inj (Result.ok_injective h)).1
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨i1, _, h⟩ := bind_eq_ok h
            obtain ⟨⟨o1, it2⟩, _, h⟩ := bind_eq_ok h
            try simp only [Aeneas.Std.uncurry_apply_pair] at h
            obtain ⟨r1, _, h⟩ := bind_eq_ok h
            cases r1 with
            | Err _ =>
              simp only at h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases (Prod.mk.inj (Result.ok_injective h)).1
            | Ok val1 =>
              simp only at h
              obtain ⟨⟨index1, t1⟩, hsl1, h⟩ := bind_eq_ok h
              obtain ⟨ht1, hg1⟩ := subst_level_grow hsl1 fun hok' x hx =>
                hlev t0 (by rw [ht0]) hok' x (by rw [← hs2v]; exact hx)
              obtain ⟨hok1, hlw1, hinst1, _, hxL1⟩ := hg1 hok0 hlw0 hinst0
              obtain ⟨i2, _, h⟩ := bind_eq_ok h
              obtain ⟨b1, _, h⟩ := bind_eq_ok h
              cases b1 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := bind_eq_ok h
                cases (Prod.mk.inj (Result.ok_injective h)).1
              | true =>
                simp only [↓reduceIte] at h
                obtain ⟨heqR, hscR, hgR, hcertsR⟩ := ih iter1 { inp with t := t1 } inp' h hok1 hlw1 hinst1
                obtain ⟨_, _, _, _, hxLR⟩ := hgR hok1 hlw1 hinst1
                have hsc1 : t1.scope = inp.t.scope := by rw [ht1, ht0]
                refine ⟨by rw [heqR], hscR.trans hsc1, (hg0.trans hg1).trans hgR, fun q hq => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact ⟨head, container, us, val, np, ni, ctors, rc, rf, ns, al, result1, index,
                    level, inp.t, t0, rfl, ArenaExtends.refl _, hxL0, hxL1.trans hxLR, hlw0, hhead,
                    hcell, hr, hvk, ⟨params, s2, hpar, hs2, hsl⟩, hb⟩
                · obtain ⟨head', c', us', v', np', ni', ct', rc', rf', ns', al', r1', ix', lv',
                    tPre', tMid', hscP, hxLP, hxPM, hxLM, hlwM, hhd', hcl', hr', hvk', hsub', hleq'⟩ :=
                    hcertsR q (by rw [hrest]; exact hq')
                  exact ⟨head', c', us', v', np', ni', ct', rc', rf', ns', al', r1', ix', lv',
                    tPre', tMid', hscP.trans hsc1, (hxL0.trans hxL1).trans hxLP, hxPM, hxLM, hlwM,
                    hhd', by rw [← hsc1]; exact hcl', hr', hvk', hsub', hleq'⟩
        | _ =>
          rw [hvk] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).1
    | _ =>
      simp only at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1

/-- **Rust `Nested::check_container_levels` certificate extraction:** when
`inductive.Nested.check_container_levels nst inp res ils = ok (.Ok (), inp')`, `inp.t` grows
monotonically and every `(aux, occ) ∈ nst.mapping.val` has a verified `ContainerLevelCert`
witnessing `universe.Terms.level_eq tMid level res = ok true`. -/
theorem check_container_levels_cert {nst : inductive.Nested} {inp inp' : parse.Input}
    {res : U32} {ils : Slice U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t)
    (h : inductive.Nested.check_container_levels nst inp res ils = Result.ok (.Ok (), inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t.scope = inp.t.scope ∧
    TermsGrow inp.t inp'.t ∧
    ∀ p ∈ nst.mapping.val, ContainerLevelCert inp inp' res p := by
  unfold inductive.Nested.check_container_levels at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  have hrest : sliceRest iter = nst.mapping.val := by
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter
    cases Result.ok_injective hiter
    simp [sliceRest]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := check_container_levels_loop_cert ils nst res iter inp inp' h hok hlw hinst
  exact ⟨h1, h2, h3, fun p hp => h4 p (hrest ▸ hp)⟩

/-! ### 3. Two-World `FamAx` → `NestedSupported₀` and `Entry.SetSupported` -/

/-- Builds `NestedStateValid₀ S st` from World-2 `famAxEnv` state-parameter typing, pointwise
container-level equality (`check_container_levels`), and World-1 `famMapExtended` (`T_ext`)
ordinary field conversion and positive-child smallness certificates. -/
theorem nestedStateValid₀_of_famAx {ζ₀ : Sigs} {ι : IndSig}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s : Fin ι.nsorts, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    {kf : Nat} (T_ext : FamTarget E₀ I kf)
    {nStates : Nat} (S : Fin nStates → NestedState E₀ I) (st : NestedState E₀ I)
    (hlevelEq : ∀ ν : Param ι.nlevels → Nat,
      ((E₀.get st.head).block.level{st.levels}).eval ν = I.level.eval ν)
    (hParams : ∀ q : Fin st.sig.nparams,
      let Γ_p := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
      let targetTy := ((E₀.snoc (.inductive I)).get (.there st.head)).block.paramType
        st.levels st.params q
      ∃ (pFam tyFam : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ι.nlevels ι.nparams),
        (substFamAx E₀ I pFam = st.params q ∨
          DefeqNoRec E₀ I Γ_p (substFamAx E₀ I pFam) (st.params q) (substFamAx E₀ I tyFam)) ∧
        (substFamAx E₀ I tyFam = targetTy ∨
          TypeEqNoRec E₀ I Γ_p (substFamAx E₀ I tyFam) targetTy) ∧
        Defeq (famAxEnv E₀ I.params I.indices I.level)
          (I.params.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) pFam pFam tyFam)
    (hCtors : ∀ c : Fin (st.sig.nctors st.sort),
      let M_ext := T_ext.toFamMap
      ∃ isChild : Fin (st.sig.ctors st.sort c).nfields → Bool,
        (∀ (f : Fin (st.sig.ctors st.sort c).nfields), isChild f = false →
          let Γ_f := st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt)
          let lhs := st.substParams (((E₀.get st.head).block.ctors st.sort c).ordinary f).type
          ∃ (ty₀ : Expr ζ₀ ι.nlevels (ι.nparams + f.val))
            (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels 0 (ι.nparams + f.val))
            (lhsFam rhsFam : Expr (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels (ι.nparams + f.val)),
            ty₀.avoidsVar (childAvoidMask (ι := ι) isChild f.val 0 (Nat.le_of_lt f.isLt)) ∧
            CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_f ∧
            (substFamAxM M_ext lhsFam = lhs ∨ TypeEqNoRec E₀ I Γ_f lhs (substFamAxM M_ext lhsFam)) ∧
            (substFamAxM M_ext rhsFam = ty₀.map (.step .refl) ∨
              TypeEqNoRec E₀ I Γ_f (substFamAxM M_ext rhsFam) (ty₀.map (.step .refl))) ∧
            TypeEq T_ext.env Γ_fam lhsFam rhsFam) ∧
        (∀ (f : Fin (st.sig.ctors st.sort c).nfields), isChild f = true →
          let Γ_f := st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt)
          let lhs := st.substParams (((E₀.get st.head).block.ctors st.sort c).ordinary f).type
          ∃ (arity : Nat)
            (tele : Metalean.Ctx ζ₀ ι.nlevels (ι.nparams + f.val) (ι.nparams + f.val + arity))
            (target : Sum (Fin ι.nsorts) (Fin nStates))
            (indices : Fin (NestedTarget.nindices S target) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + arity)),
            TeleAvoidsChild (ι := ι) isChild f.val (Nat.le_of_lt f.isLt) tele ∧
            (∃ (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels 0 (ι.nparams + f.val))
              (lhsFam rhsFam : Expr (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels (ι.nparams + f.val)),
              let rhs := Metalean.Ctx.pi (NestedTarget.sortExpr S f.val arity target indices) (tele.map (.step .refl))
              CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_f ∧
              (substFamAxM M_ext lhsFam = lhs ∨ TypeEqNoRec E₀ I Γ_f lhs (substFamAxM M_ext lhsFam)) ∧
              (substFamAxM M_ext rhsFam = rhs ∨ TypeEqNoRec E₀ I Γ_f (substFamAxM M_ext rhsFam) rhs) ∧
              TypeEq T_ext.env Γ_fam lhsFam rhsFam) ∧
            (NestedTarget.isLive S target →
              ∃ (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels 0 (ι.nparams + f.val))
                (teleFam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels
                  (ι.nparams + f.val) (ι.nparams + f.val + arity)),
                CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_f ∧
                substFamAxCtxM M_ext teleFam = tele.map (.step .refl) ∧
                TeleWF T_ext.env I.LevelOK Γ_fam teleFam)) ∧
        (∀ i : Fin (st.sig.nindices st.sort),
          ∃ ti₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields),
            st.substParams (((E₀.get st.head).block.ctors st.sort c).targetIndices i) = ti₀.map (.step .refl)) ∧
        (∀ (r : Fin (st.sig.ctors st.sort c).nrecFields) (j : Fin ((st.sig.ctors st.sort c).recursiveArity r)),
          ∃ b₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields + j.val),
            st.substParams₂ ((((E₀.get st.head).block.ctors st.sort c).recursive r).tele.proj j) = b₀.map (.step .refl) ∧
            b₀.avoidsVar (childAvoidMask (ι := ι) isChild (st.sig.ctors st.sort c).nfields j.val le_rfl)) ∧
        (∀ (r : Fin (st.sig.ctors st.sort c).nrecFields)
          (i : Fin (st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r))),
          ∃ r₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields + (st.sig.ctors st.sort c).recursiveArity r),
            st.substParams₂ (((((E₀.get st.head).block.ctors st.sort c).recursive r).indices i).instSelf st.head) =
              r₀.map (.step .refl)) ∧
        (∀ r : Fin (st.sig.ctors st.sort c).nrecFields, ∃ k' : Fin nStates, NestedRecTargetMatches S st c r k')) :
    Nonempty (NestedStateValid₀ (E₀ := E₀) (I := I) S st) := by
  classical
  have hParams' : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (st.params q) (st.params q)
      (((E₀.snoc (.inductive I)).get (.there st.head)).block.paramType st.levels st.params q) := by
    intro q
    obtain ⟨pFam, tyFam, hpEq, htyEq, hd⟩ := hParams q
    have hnr := famAx_to_noRec hp hi hd
    rw [substFamAxCtx_of_prefix] at hnr
    rcases hpEq with hEq | hDef
    · rw [hEq] at hnr
      rcases htyEq with hTyEq | hTeq
      · rwa [hTyEq] at hnr
      · exact typeEqNoRec_retype hTeq hnr
    · rcases htyEq with hTyEq | hTeq
      · rw [hTyEq] at hDef; exact hDef.right
      · exact typeEqNoRec_retype hTeq hDef.right
  have hCtors' : ∀ c, Nonempty (NestedCtorValid (E₀ := E₀) (I := I) S st c) := by
    intro c
    obtain ⟨isChild, hNonChild, hChild, hTgt, hRecTele, hRecIdx, hRecTgt⟩ := hCtors c
    refine ⟨{
      isChild := isChild
      ordNonChild := fun f hf => by
        obtain ⟨ty₀, Γ_fam, lhsFam, rhsFam, hav, hΓEq, hL, hR, hteq⟩ := hNonChild f hf
        have hnr : TypeEqNoRec E₀ I (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
            (substFamAxM T_ext.toFamMap lhsFam)
            (substFamAxM T_ext.toFamMap rhsFam) :=
          typeEqNoRec_ctxEquiv hΓEq (famAxTarget_to_typeEqNoRec T_ext hteq)
        refine ⟨ty₀, ?_, hav⟩
        rcases hL with hLEq | hLTeq
        · rw [hLEq] at hnr
          rcases hR with hREq | hRTeq
          · rwa [hREq] at hnr
          · exact typeEqNoRec_trans hnr hRTeq
        · have h1 := typeEqNoRec_trans hLTeq hnr
          rcases hR with hREq | hRTeq
          · rwa [hREq] at h1
          · exact typeEqNoRec_trans h1 hRTeq
      ordChild := fun f hf =>
        let hEx := hChild f hf
        { arity := hEx.choose
          tele := hEx.choose_spec.choose
          teleAvoids := hEx.choose_spec.choose_spec.choose_spec.choose_spec.1
          target := hEx.choose_spec.choose_spec.choose
          indices := hEx.choose_spec.choose_spec.choose_spec.choose
          conv := by
            obtain ⟨Γ_fam, lhsFam, rhsFam, hΓEq, hL, hR, hteq⟩ :=
              hEx.choose_spec.choose_spec.choose_spec.choose_spec.2.1
            have hnr : TypeEqNoRec E₀ I (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
                (substFamAxM T_ext.toFamMap lhsFam)
                (substFamAxM T_ext.toFamMap rhsFam) :=
              typeEqNoRec_ctxEquiv hΓEq (famAxTarget_to_typeEqNoRec T_ext hteq)
            rcases hL with hLEq | hLTeq
            · rw [hLEq] at hnr
              rcases hR with hREq | hRTeq
              · rwa [hREq] at hnr
              · exact typeEqNoRec_trans hnr hRTeq
            · have h1 := typeEqNoRec_trans hLTeq hnr
              rcases hR with hREq | hRTeq
              · rwa [hREq] at h1
              · exact typeEqNoRec_trans h1 hRTeq
          teleSmall := fun hlive => by
            obtain ⟨Γ_fam, teleFam, hΓEq, hTeleEq, htwf⟩ :=
              hEx.choose_spec.choose_spec.choose_spec.choose_spec.2.2 hlive
            rw [← hTeleEq]
            exact teleWFNoRec_ctxEquiv hΓEq (famAxTarget_to_teleWFNoRec T_ext htwf) }
      targetNoHere := hTgt
      recTeleNoHere := hRecTele
      recIdxNoHere := hRecIdx
      recTarget := hRecTgt }⟩
  exact ⟨{
    paramsTyping := hParams'
    levelRel := fun _ => levelRel_of_eval_eq hlevelEq
    levelOk := fun _ => levelOk_of_eval_eq hlevelEq
    ctors := fun c => (hCtors' c).some }⟩

/-- **Positive-level nested inductive admission → `NestedSupported₀` & `Entry.SetSupported`:**
when `Level.one ≤ I.level` (e.g. from `term.Terms.positive` via `one_le_of_terms_positive`),
the zero-level branch of `Inductive.NestedSupported₀` is vacuous, so `NestedStateValid₀` from
`nestedStateValid₀_of_famAx` immediately yields `I.NestedSupported₀ E₀` and
`Entry.SetSupported E₀ (.inductive I)`! -/
theorem nestedSupported₀_of_positive_states {ζ₀ : Sigs} {ι : IndSig}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hpos : Level.one ≤ I.level)
    (hord : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecSmall : ∀ s c r,
      TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele)
    (hrecIdxNoHere : ∀ s c r i,
      ∃ e₀ : Expr ζ₀ ι.nlevels
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
        ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (hprimAuxUniform : ∀ s c r (a : Fin ι.nnested),
      (ι.ctors s c).recursiveTarget r = .inr a →
      ∀ q, ((I.auxSorts a).params q).SelfUniform le_rfl)
    {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (auxIdx : Fin ι.nnested → Fin nStates)
    (hvalid : ∀ k, Nonempty (NestedStateValid₀ (E₀ := E₀) (I := I) S (S k)))
    (haux : ∀ a, S (auxIdx a) = NestedState.ofAux I a) :
    I.NestedSupported₀ E₀ := by
  classical
  refine ⟨hord, hrecSmall, hrecIdxNoHere, hprimAuxUniform,
    nStates, S, auxIdx, fun k => (hvalid k).some, haux, fun ⟨ls, hzero⟩ => ?_⟩
  have h1 := hpos (Level.eval ![] ∘ ls)
  rw [Level.one, Level.eval_succ, Level.eval_zero] at h1
  rw [Level.eval_inst] at hzero
  omega

/-- **Positive-level nested inductive block admission + derived `NestedSupported₀` +
`Entry.SetSupported` + set-theoretic model extension (`nested_block_admit_and_setSupported`):**
the nested counterpart to `ordinary_block_admit_and_setSupported` (`InductiveEndToEnd.lean:1140`)
for positive-level (`Level.one ≤ I.level`) nested blocks. Composes:
1. `check_container_levels_cert` + `level_eval_eq_of_terms_level_eq` (extracting pointwise
   container-level equalities from Rust `Nested::check_container_levels`),
2. `nestedStateValid₀_of_famAx` (discharging every state's `NestedStateValid₀` from World-2
   `famAxEnv` parameter typings and World-1 `FamTarget` field/smallness certificates),
3. `nestedSupported₀_of_positive_states` (deriving `I.NestedSupported₀ E₀` without assuming it),
4. `inductiveBlockWF_of_famAx`, `envWF_snoc_inductive_of_famAx`, `setSupported_of_nested`, and
   `model_extend_inductive`, yielding `InductiveBlockWF`, `EnvWF`, `NestedSupported₀`,
   `Entry.SetSupported`, and a consistent extended set-theoretic model from any `Env.Model.{0} E₀`. -/
theorem nested_block_admit_and_setSupported {ζ₀ : Sigs} {ι : IndSig}
    (E₀ : Env ζ₀) (hE₀ : EnvWF E₀) (I : Inductive ζ₀ ι) (hne : ι.nnested ≠ 0)
    (auxIndices : (a : Fin ι.nnested) → Metalean.Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.auxNindices a))
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s : Fin ι.nsorts, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    (hauxIdx : ∀ a : Fin ι.nnested, TeleWF E₀ (fun _ => True) I.params (auxIndices a))
    (hauxIdxEq : ∀ (a : Fin ι.nnested)
      (i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort)),
      TypeEqNoRec E₀ I ((I.params ++ auxIndices a).map (.step .refl))
        (((I.params ++ auxIndices a).map (.step .refl)).get
          ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
          (I.auxSorts a).levels (I.auxSorts a).sort
          (fun q => ((I.auxSorts a).params q).subst (fun p => .var ⟨p.val, by omega⟩))
          (fun j => .var ⟨ι.nparams + (j.cast (I.auxSorts a).nindices_eq).val, by omega⟩) i))
    (hlevelEq : ∀ a : Fin ι.nnested,
      (E₀.get (I.auxSorts a).head).block.level{(I.auxSorts a).levels} = I.level)
    (hord : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      FieldWF E₀ (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
        ((I.ctors s c).ordinary f))
    (hrecTele : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      TeleWF E₀ (fun _ => True) (I.params ++ (I.ctors s c).ordinaryTele)
        ((I.ctors s c).recursive f).tele)
    (hrecIdx : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
      (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))),
      let M_ext := famMapExtended E₀ I auxIndices
      let Γ_rec := ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)
      let targetTy := (E₀.snoc (.inductive I)).allIndexType .here Level.param
        ((ι.ctors s c).recursiveTarget f) (fun p => .var ⟨p.val, by omega⟩)
        ((I.ctors s c).recursive f).indices i
      ∃ (idxFam tyFam : Expr (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)),
        (substFamAxM M_ext idxFam = ((I.ctors s c).recursive f).indices i ∨
          DefeqNoRec E₀ I Γ_rec (substFamAxM M_ext idxFam) (((I.ctors s c).recursive f).indices i)
            (substFamAxM M_ext tyFam)) ∧
        (substFamAxM M_ext tyFam = targetTy ∨
          TypeEqNoRec E₀ I Γ_rec (substFamAxM M_ext tyFam) targetTy) ∧
        Defeq M_ext.env
          (((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele).map
            (famAxPrefix ζ₀ ι.nlevels (ι.nsorts + ι.nnested)))
          idxFam idxFam tyFam)
    (htgt : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      I.IdxWF E₀ (I.params ++ (I.ctors s c).ordinaryTele) s Level.param
        (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices)
    (hauxParams : ∀ (a : Fin ι.nnested) (q : Fin (I.auxSorts a).containerSig.nparams),
      let Γ_p := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
      let targetTy := ((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
        (I.auxSorts a).levels (I.auxSorts a).params q
      ∃ (pFam tyFam : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ι.nlevels ι.nparams),
        (substFamAx E₀ I pFam = (I.auxSorts a).params q ∨
          DefeqNoRec E₀ I Γ_p (substFamAx E₀ I pFam) ((I.auxSorts a).params q)
            (substFamAx E₀ I tyFam)) ∧
        (substFamAx E₀ I tyFam = targetTy ∨
          TypeEqNoRec E₀ I Γ_p (substFamAx E₀ I tyFam) targetTy) ∧
        Defeq (famAxEnv E₀ I.params I.indices I.level)
          (I.params.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
          pFam pFam tyFam)
    (hauxIhTele : ∀ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs),
      let M_ext := famMapExtended E₀ I auxIndices
      let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
      ∃ (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels 0
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields))
        (ihTeleFam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
            (ι.auxCtors a c).ihArity f)),
        CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_F ∧
        TeleEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam)
          (substFamAxCtxM M_ext ihTeleFam) (((I.auxSorts a).ctors c).ihTele f) ∧
        TeleWF M_ext.env (fun _ => True) Γ_fam ihTeleFam)
    (hauxIhIdx : ∀ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs)
      (i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f))),
      let M_ext := famMapExtended E₀ I auxIndices
      let Γ_I := (I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c) ++
        ((I.auxSorts a).ctors c).ihTele f
      let targetTy := (E₀.snoc (.inductive I)).allIndexType .here Level.param
        ((ι.auxCtors a c).ihTarget f) (fun p => .var ⟨p.val, by omega⟩)
        (((I.auxSorts a).ctors c).ihIndices f) i
      ∃ (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels 0
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
            (ι.auxCtors a c).ihArity f))
        (idxFam tyFam : Expr (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
            (ι.auxCtors a c).ihArity f)),
        CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_I ∧
        (substFamAxM M_ext idxFam = ((I.auxSorts a).ctors c).ihIndices f i ∨
          DefeqNoRec E₀ I Γ_I (substFamAxM M_ext idxFam) (((I.auxSorts a).ctors c).ihIndices f i)
            (substFamAxM M_ext tyFam)) ∧
        (substFamAxM M_ext tyFam = targetTy ∨
          TypeEqNoRec E₀ I Γ_I (substFamAxM M_ext tyFam) targetTy) ∧
        Defeq M_ext.env Γ_fam idxFam idxFam tyFam)
    (hauxIhConv : ∀ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs),
      let M_ext := famMapExtended E₀ I auxIndices
      let E' := E₀.snoc (.inductive I)
      let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
        E'.allFieldTele .here Level.param .var (.inr a) c
      let ac := (I.auxSorts a).ctors c
      let j := (ι.auxCtors a c).ihFieldPos f
      let lhsTarget := Metalean.Ctx.get ⟨ι.nparams + j.val,
        by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩ Γ_F
      let rhsTarget := Metalean.Ctx.pi ((E'.get .here).block.sortType .here
        ((ι.auxCtors a c).ihTarget f) Level.param (fun p => .var ⟨p.val, by omega⟩) (ac.ihIndices f))
        (ac.ihTele f)
      ∃ (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels 0
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields))
        (lhsFam rhsFam : Expr (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)),
        CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_F ∧
        (substFamAxM M_ext lhsFam = lhsTarget ∨
          TypeEqNoRec E₀ I Γ_F lhsTarget (substFamAxM M_ext lhsFam)) ∧
        (substFamAxM M_ext rhsFam = rhsTarget ∨
          TypeEqNoRec E₀ I Γ_F (substFamAxM M_ext rhsFam) rhsTarget) ∧
        TypeEq M_ext.env Γ_fam lhsFam rhsFam)
    -- Positive-level & Rust `check_container_levels` + `FamAx` state graph certificates:
    {nst : inductive.Nested} {inp inp' : parse.Input} {res : U32} {ils : Slice U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t)
    (hCheckLevels : inductive.Nested.check_container_levels nst inp res ils = Result.ok (.Ok (), inp'))
    (ps : List U32) (hnd : ps.Nodup) (hpsLen : ps.length = ι.nlevels)
    (hresDen : ∃ uRes, LvlEval (arenaCell inp.t.u.levels) res uRes ∧ LvlDenotes ps uRes (hpsLen ▸ I.level))
    (hpos : Level.one ≤ I.level)
    (hordLvl : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecSmall : ∀ s c r,
      TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele)
    (hrecIdxNoHere : ∀ s c r i,
      ∃ e₀ : Expr ζ₀ ι.nlevels
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
        ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (hprimAuxUniform : ∀ s c r (a : Fin ι.nnested),
      (ι.ctors s c).recursiveTarget r = .inr a →
      ∀ q, ((I.auxSorts a).params q).SelfUniform le_rfl)
    {kf : Nat} (T_ext : FamTarget E₀ I kf)
    {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (auxIdx : Fin ι.nnested → Fin nStates)
    (haux : ∀ a, S (auxIdx a) = NestedState.ofAux I a)
    (hStateLevelCert : ∀ k : Fin nStates, ∃ p ∈ nst.mapping.val,
      ∀ (head container : U32) (us : expr_ast.universe_args.UniverseArgs)
        (val : env.Decl) (np ni : Usize) (ctors : alloc.vec.Vec U32) (rc rf : Bool) (ns : Usize)
        (al : alloc.vec.Vec U32) (result1 index level : U32) (tPre tMid : term.Terms),
        tPre.scope = inp.t.scope →
        ArenaExtends inp.t.u.levels tPre.u.levels →
        ArenaExtends tPre.u.levels tMid.u.levels →
        ArenaExtends tMid.u.levels inp'.t.u.levels →
        LevelArenaWF tMid.u.levels →
        inductive.Nested.check_container_levels_loop0_loop0 { inp with t := tPre } p.2 = Result.ok head →
        arenaCell inp.t.scope.nodes head.val = some (.Const container us) →
        env.Environment.get inp.env container = Result.ok (.Ok val) →
        val.kind = .Inductive np ni ctors rc rf ns al result1 index →
        (∃ (params : alloc.vec.Vec U32) (s2 : Slice U32),
          alloc.vec.CloneVec.clone core.clone.CloneU32 val.params = Result.ok params ∧
          expr_ast.universe_args.UniverseArgs.as_slice us = Result.ok s2 ∧
          term.Terms.subst_level tPre result1 (alloc.vec.Vec.deref params) s2 = Result.ok (level, tMid)) →
        universe.Terms.level_eq tMid level res = Result.ok true →
        ∃ uLvl, LvlEval (arenaCell tMid.u.levels) level uLvl ∧
          LvlDenotes ps uLvl (hpsLen ▸ ((E₀.get (S k).head).block.level{(S k).levels})))
    (hStateParams : ∀ (k : Fin nStates) (q : Fin (S k).sig.nparams),
      let Γ_p := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
      let targetTy := ((E₀.snoc (.inductive I)).get (.there (S k).head)).block.paramType
        (S k).levels (S k).params q
      ∃ (pFam tyFam : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ι.nlevels ι.nparams),
        (substFamAx E₀ I pFam = (S k).params q ∨
          DefeqNoRec E₀ I Γ_p (substFamAx E₀ I pFam) ((S k).params q) (substFamAx E₀ I tyFam)) ∧
        (substFamAx E₀ I tyFam = targetTy ∨
          TypeEqNoRec E₀ I Γ_p (substFamAx E₀ I tyFam) targetTy) ∧
        Defeq (famAxEnv E₀ I.params I.indices I.level)
          (I.params.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) pFam pFam tyFam)
    (hStateCtors : ∀ (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort)),
      let st := S k
      let M_ext := T_ext.toFamMap
      ∃ isChild : Fin (st.sig.ctors st.sort c).nfields → Bool,
        (∀ (f : Fin (st.sig.ctors st.sort c).nfields), isChild f = false →
          let Γ_f := st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt)
          let lhs := st.substParams (((E₀.get st.head).block.ctors st.sort c).ordinary f).type
          ∃ (ty₀ : Expr ζ₀ ι.nlevels (ι.nparams + f.val))
            (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels 0 (ι.nparams + f.val))
            (lhsFam rhsFam : Expr (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels (ι.nparams + f.val)),
            ty₀.avoidsVar (childAvoidMask (ι := ι) isChild f.val 0 (Nat.le_of_lt f.isLt)) ∧
            CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_f ∧
            (substFamAxM M_ext lhsFam = lhs ∨ TypeEqNoRec E₀ I Γ_f lhs (substFamAxM M_ext lhsFam)) ∧
            (substFamAxM M_ext rhsFam = ty₀.map (.step .refl) ∨
              TypeEqNoRec E₀ I Γ_f (substFamAxM M_ext rhsFam) (ty₀.map (.step .refl))) ∧
            TypeEq T_ext.env Γ_fam lhsFam rhsFam) ∧
        (∀ (f : Fin (st.sig.ctors st.sort c).nfields), isChild f = true →
          let Γ_f := st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt)
          let lhs := st.substParams (((E₀.get st.head).block.ctors st.sort c).ordinary f).type
          ∃ (arity : Nat)
            (tele : Metalean.Ctx ζ₀ ι.nlevels (ι.nparams + f.val) (ι.nparams + f.val + arity))
            (target : Sum (Fin ι.nsorts) (Fin nStates))
            (indices : Fin (NestedTarget.nindices S target) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + arity)),
            TeleAvoidsChild (ι := ι) isChild f.val (Nat.le_of_lt f.isLt) tele ∧
            (∃ (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels 0 (ι.nparams + f.val))
              (lhsFam rhsFam : Expr (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels (ι.nparams + f.val)),
              let rhs := Metalean.Ctx.pi (NestedTarget.sortExpr S f.val arity target indices) (tele.map (.step .refl))
              CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_f ∧
              (substFamAxM M_ext lhsFam = lhs ∨ TypeEqNoRec E₀ I Γ_f lhs (substFamAxM M_ext lhsFam)) ∧
              (substFamAxM M_ext rhsFam = rhs ∨ TypeEqNoRec E₀ I Γ_f (substFamAxM M_ext rhsFam) rhs) ∧
              TypeEq T_ext.env Γ_fam lhsFam rhsFam) ∧
            (NestedTarget.isLive S target →
              ∃ (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels 0 (ι.nparams + f.val))
                (teleFam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels kf) ι.nlevels
                  (ι.nparams + f.val) (ι.nparams + f.val + arity)),
                CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_f ∧
                substFamAxCtxM M_ext teleFam = tele.map (.step .refl) ∧
                TeleWF T_ext.env I.LevelOK Γ_fam teleFam)) ∧
        (∀ i : Fin (st.sig.nindices st.sort),
          ∃ ti₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields),
            st.substParams (((E₀.get st.head).block.ctors st.sort c).targetIndices i) = ti₀.map (.step .refl)) ∧
        (∀ (r : Fin (st.sig.ctors st.sort c).nrecFields) (j : Fin ((st.sig.ctors st.sort c).recursiveArity r)),
          ∃ b₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields + j.val),
            st.substParams₂ ((((E₀.get st.head).block.ctors st.sort c).recursive r).tele.proj j) = b₀.map (.step .refl) ∧
            b₀.avoidsVar (childAvoidMask (ι := ι) isChild (st.sig.ctors st.sort c).nfields j.val le_rfl)) ∧
        (∀ (r : Fin (st.sig.ctors st.sort c).nrecFields)
          (i : Fin (st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r))),
          ∃ r₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields + (st.sig.ctors st.sort c).recursiveArity r),
            st.substParams₂ (((((E₀.get st.head).block.ctors st.sort c).recursive r).indices i).instSelf st.head) =
              r₀.map (.step .refl)) ∧
        (∀ r : Fin (st.sig.ctors st.sort c).nrecFields, ∃ k' : Fin nStates, NestedRecTargetMatches S st c r k')) :
    InductiveBlockWF E₀ I ∧
    EnvWF (E₀.snoc (.inductive I)) ∧
    I.NestedSupported₀ E₀ ∧
    Entry.SetSupported E₀ (.inductive I) ∧
    (Env.Model.{0} E₀ →
      (E₀.snoc (.inductive I)).Con ∧
      (¬ ∃ e : Expr (ζ₀.snoc (.inductive ι)) 0 0, (E₀.snoc (.inductive I))[.nil] ⊢ e : Expr.falseTy)) := by
  obtain ⟨_, _, _, hCerts⟩ := check_container_levels_cert hok hlw hinst hCheckLevels
  obtain ⟨uRes, hResEv, hResDen⟩ := hresDen
  have hStateLevelEq : ∀ (k : Fin nStates) (ν : Param ι.nlevels → Nat),
      ((E₀.get (S k).head).block.level{(S k).levels}).eval ν = I.level.eval ν := by
    intro k
    obtain ⟨p, hpMem, hDenK⟩ := hStateLevelCert k
    obtain ⟨head, container, us, val, np, ni, ctors, rc, rf, ns, al, result1, index, level,
      tPre, tMid, hscP, hxLP, hxPM, hxLM, hlwM, hhd, hcl, hr, hvk, hsub, hleq⟩ := hCerts p hpMem
    obtain ⟨uLvl, hLvlEv, hLvlDen⟩ := hDenK head container us val np ni ctors rc rf ns al
      result1 index level tPre tMid hscP hxLP hxPM hxLM hlwM hhd hcl hr hvk hsub hleq
    have hResEvMid : LvlEval (arenaCell tMid.u.levels) res uRes :=
      hResEv.mono (hxLP.trans hxPM)
    have hEvalEq := level_eval_eq_of_terms_level_eq hnd hlwM hLvlEv hResEvMid hLvlDen hResDen hleq
    have hCastEval : ∀ {m n : Nat} (h : m = n) (lv : Level n) (ν : Param n → Nat),
        (h ▸ lv : Level m).eval (fun i : Param m => ν ⟨i.val, h ▸ i.isLt⟩) = lv.eval ν := by
      intro m n h; subst h; intro lv ν; rfl
    intro ν
    have hEqν := hEvalEq (fun i : Param ps.length => ν ⟨i.val, hpsLen ▸ i.isLt⟩)
    rw [hCastEval hpsLen, hCastEval hpsLen] at hEqν
    exact hEqν
  have hValid : ∀ k : Fin nStates, Nonempty (NestedStateValid₀ (E₀ := E₀) (I := I) S (S k)) :=
    fun k => nestedStateValid₀_of_famAx hp hi T_ext S (S k) (hStateLevelEq k)
      (hStateParams k) (hStateCtors k)
  have hnest : I.NestedSupported₀ E₀ :=
    nestedSupported₀_of_positive_states hpos hordLvl hrecSmall hrecIdxNoHere hprimAuxUniform
      S auxIdx hValid haux
  have hauxRel : ∀ a : Fin ι.nnested, 0 < ι.auxNctors a →
      I.level ≤ I.level.imax ((E₀.get (I.auxSorts a).head).block.level{(I.auxSorts a).levels}) :=
    fun a _ => levelRel_of_eval_eq (fun ν => by rw [hlevelEq a])
  have hBlock : InductiveBlockWF E₀ I :=
    inductiveBlockWF_of_famAx E₀ I auxIndices hp hi hauxIdx hauxIdxEq hlevelEq hord hrecTele
      hrecIdx htgt hauxRel hauxParams hauxIhTele hauxIhIdx hauxIhConv
  have hE' : EnvWF (E₀.snoc (.inductive I)) := envWF_snoc_inductive_of_famAx hE₀ I hBlock
  have hSupp : Entry.SetSupported E₀ (.inductive I) := setSupported_of_nested hne hnest
  refine ⟨hBlock, hE', hnest, hSupp, fun m => ?_⟩
  let m' := (model_extend_inductive hE₀ hBlock hSupp m).1
  obtain ⟨hcon, hnf, _⟩ := model_sound hE' m'
  exact ⟨hcon, hnf⟩

#print axioms level_eval_eq_of_terms_level_eq
#print axioms levelRel_of_eval_eq
#print axioms levelOk_of_eval_eq
#print axioms check_container_levels_cert
#print axioms nestedStateValid₀_of_famAx
#print axioms nestedSupported₀_of_positive_states
#print axioms nested_block_admit_and_setSupported

end Layered.Check
