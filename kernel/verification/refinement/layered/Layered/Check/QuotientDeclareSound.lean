import Layered.Check.EnvOKSteps

/-!
# Declaring a Quotient Primitive Is Sound

An accepted `quotient::declare` (`quotient.rs:16-96`) installs a safe primitive named after its kind,
with one universe parameter (two for `Quot.lift`), whose type, in the input's term store, is the
canonical quotient signature for its kind over the interned `Quot`, `Quot.mk` and `Eq`. The
primitives it depends on are installed and safe, and `Eq` is an inductive with the canonical type
whose single constructor has the canonical `Eq.refl` type. The environment invariant holds of the
new environment. In every world matching the engine that checked the type, given the store
invariant of the input's checking store, the type infers to a sort and the output's term store
keeps the environment and store invariants.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

private theorem quotient_name_of {x : Str}
    (hx : x = toStr "Quot" ∨ x = toStr "Quot.mk" ∨ x = toStr "Quot.lift" ∨ x = toStr "Quot.ind") :
    builtins.quotient_name x = ok true := by
  unfold builtins.quotient_name
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl <;> simp

/-- `Checker::new` over a term store and environment, without overlays. -/
private theorem checker_new_fields {t : term.Terms} {ev : env.Environment} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {ck : check.Checker}
    (h : check.Checker.new t ev synthetic.Context.LIVE s params = ok ck) :
    ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = synthetic.Context.LIVE ∧
      KnownOK ev synthetic.Context.LIVE ck.en.known ∧
      nbe.Known.new ev synthetic.Context.LIVE = ok ck.en.known ∧
      ck.en.nodes.val = [] ∧ ck.en.«meta».val = [] ∧
      ck.en.locals.val = [] := by
  unfold check.Checker.new check.Checker.with_safety at h
  obtain ⟨s1, _, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨ht, hev, hctx, hkn, hn, hm, hl, -⟩ := engine_new_fields hen
  exact ⟨ht, hev, hctx, knownOK_live hkn, hkn, hn, hm, hl⟩

private theorem prerequisite_nonroot {inp inp' : parse.Input} {text : Str} {n : U32}
    (hroot : inp.root = false) (h : quotient.prerequisite inp text = ok (n, inp')) :
    ∃ e', env.Environment.name inp.env text = ok (n, e') ∧ inp' = { inp with env := e' } := by
  unfold quotient.prerequisite at h
  obtain ⟨⟨n0, e'⟩, hnm, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold parse.Input.is_root at hb
  rw [hroot] at hb
  cases Result.ok_injective hb
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨e', hnm, rfl⟩

theorem quotient_declare_sound {inp inp' : parse.Input} {d : env.Decl} {kind : Str} {k : String}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (hk : d.kind = .Quot k)
    (hks : ∃ x, StdModel.strOfString k = ok x)
    (hroot : inp.root = false)
    (h : quotient.declare inp d kind = ok (.Ok (), inp')) :
    ∃ (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      env.Environment.name inp.env (toStr "Quot") = ok (quot, eA) ∧
      env.Environment.name eA (toStr "Quot.mk") = ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = ok (eq, e3) ∧
      ((kind = toStr "type" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot")) ∨
       (kind = toStr "ctor" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.mk")) ∨
       (kind = toStr "lift" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.lift")) ∨
       (kind = toStr "ind" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.ind"))) ∧
      d.params.val.length = (if kind = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = d.params.val[0]?.map level_ast.Univ.Param ∧
      (kind = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = d.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (arenaCell inp.t.scope.nodes) d.ty (quotSigRaw kind quot mk eq u v) ∧
      (kind ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      d.unsafe_ = false ∧ d.«partial» = false ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
      rows d.name = none ∧ inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧
        DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
        EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
        nbe.Known.new e3 synthetic.Context.LIVE = ok ck6.en.known ∧
        ck6.en.env = e3 ∧ ck6.en.context = synthetic.Context.LIVE ∧
        StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
        NodeOverlayOK ck6.en ∧ MetaOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes ∧ ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
        ∀ (W : World) (G : Ghost),
        StoreInv W G inp.checks e3 → WorldMatches W ck6.en →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∃ τ u', ∃ Δ0 : Ctx, (∀ i, Δ0.locals i = none) ∧ Δ0.depth = 0 ∧ Δ0.params = d.params.val ∧
          Δ0.unsafe_ = false ∧ Δ0.partial_ = false ∧
          Derives W Δ0 (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ0 (.whnf τ (.sort u')) := by
  unfold quotient.declare at h
  obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
  cases r0 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h1)).1
  | Ok _ =>
  have hclosed := check_closed_ok hok hr0
  dsimp only at h1
  obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
  obtain ⟨sk, hsk, h3⟩ := bind_eq_ok h2
  have hexp : ∀ expected, sk = Sum.inl expected →
      (kind = toStr "type" ∧ expected = toStr "Quot") ∨ (kind = toStr "ctor" ∧ expected = toStr "Quot.mk") ∨
      (kind = toStr "lift" ∧ expected = toStr "Quot.lift") ∨ (kind = toStr "ind" ∧ expected = toStr "Quot.ind") := by
    intro expected hs
    subst hs
    have k0 := str_eq_ok hb
    split at hsk
    next hbt =>
      cases Result.ok_injective hsk
      exact .inl ⟨of_decide_eq_true (by rw [← k0]; exact hbt), rfl⟩
    next =>
      obtain ⟨b1, hb1, hsk⟩ := bind_eq_ok hsk
      have k1 := str_eq_ok hb1
      split at hsk
      next hbt =>
        cases Result.ok_injective hsk
        exact .inr (.inl ⟨of_decide_eq_true (by rw [← k1]; exact hbt), rfl⟩)
      next =>
        obtain ⟨b2, hb2, hsk⟩ := bind_eq_ok hsk
        have k2 := str_eq_ok hb2
        split at hsk
        next hbt =>
          cases Result.ok_injective hsk
          exact .inr (.inr (.inl ⟨of_decide_eq_true (by rw [← k2]; exact hbt), rfl⟩))
        next =>
          obtain ⟨b3, hb3, hsk⟩ := bind_eq_ok hsk
          have k3 := str_eq_ok hb3
          split at hsk
          next hbt =>
            cases Result.ok_injective hsk
            exact .inr (.inr (.inr ⟨of_decide_eq_true (by rw [← k3]; exact hbt), rfl⟩))
          next =>
            obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
            cases Result.ok_injective hsk
  cases sk with
  | inr p =>
    exfalso
    have : p.1 ≠ .Ok () := by
      split at hsk
      · cases Result.ok_injective hsk
      · obtain ⟨b1, _, hsk⟩ := bind_eq_ok hsk
        split at hsk
        · cases Result.ok_injective hsk
        · obtain ⟨b2, _, hsk⟩ := bind_eq_ok hsk
          split at hsk
          · cases Result.ok_injective hsk
          · obtain ⟨b3, _, hsk⟩ := bind_eq_ok hsk
            split at hsk
            · cases Result.ok_injective hsk
            · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
              cases Result.ok_injective hsk
              exact fun h => by cases h
    exact this (Prod.mk.inj (Result.ok_injective h3)).1
  | inl expected =>
  have hexp := hexp expected rfl
  dsimp only at h3
  obtain ⟨bRoot, hbRoot, h3⟩ := bind_eq_ok h3
  unfold parse.Input.is_root at hbRoot
  rw [hroot] at hbRoot
  cases Result.ok_injective hbRoot
  obtain ⟨⟨input1, display⟩, hdisp, h3⟩ := bind_eq_ok h3
  simp only [Bool.false_eq_true, ↓reduceIte] at hdisp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdisp)
  obtain ⟨names, hnames, h4⟩ := bind_eq_ok h3
  simp only [lift, bind_ok] at h4
  obtain ⟨nm, hnm, h5⟩ := bind_eq_ok h4
  obtain ⟨bn, hbn, h6⟩ := bind_eq_ok h5
  cases bn
  swap
  · simp only [↓reduceIte] at h6
    obtain ⟨_, _, h6⟩ := bind_eq_ok h6
    cases (Prod.mk.inj (Result.ok_injective h6)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h6
  have hnmEq : nm = expected := by
    simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, alloc.sync.Arc.as_ref,
      Str.Insts.CoreCmpPartialEqStr.eq, bind_tc_ok] at hbn
    have h' := Result.ok_injective hbn
    simp only [decide_not, Bool.not_eq_false'] at h'
    exact of_decide_eq_true h'
  have hexp4 : expected = toStr "Quot" ∨ expected = toStr "Quot.mk" ∨ expected = toStr "Quot.lift" ∨
      expected = toStr "Quot.ind" := by
    rcases hexp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hq : builtins.quotient_name nm = ok true := quotient_name_of (hnmEq ▸ hexp4)
  unfold env.Environment.impl.names at hnames
  cases Result.ok_injective hnames
  have hnw := hE.namesWF
  have hnmCell := arena_index_cell hnw hnm
  obtain ⟨b2, hb2, h7⟩ := bind_eq_ok h6
  obtain ⟨count, hcount, h8⟩ := bind_eq_ok h7
  by_cases hlenc : (alloc.vec.Vec.len d.params != count) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlenc)] at h8
    obtain ⟨_, _, h8⟩ := bind_eq_ok h8
    cases (Prod.mk.inj (Result.ok_injective h8)).1
  rw [ite_eq_right_of_eq_false _ _ (eq_false hlenc)] at h8
  have kb := str_eq_ok hb2
  have hcnt : count = if kind = toStr "lift" then 2#usize else 1#usize := by
    by_cases hk : kind = toStr "lift"
    · have : b2 = true := by rw [kb]; exact decide_eq_true hk
      subst this
      simp only [↓reduceIte] at hcount
      cases Result.ok_injective hcount
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
    · have : b2 = false := by rw [kb]; exact decide_eq_false hk
      subst this
      simp only [Bool.false_eq_true, ↓reduceIte] at hcount
      cases Result.ok_injective hcount
      rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
  have hlen : d.params.val.length = (if kind = toStr "lift" then 2 else 1) := by
    have hv : d.params.val.length = count.val := by simpa using hlenc
    rw [hv, hcnt]
    split <;> rfl
  obtain ⟨i2, hi2, h9⟩ := bind_eq_ok h8
  obtain ⟨⟨u, tA⟩, hu, h10⟩ := bind_eq_ok h9
  obtain ⟨tA1, hokA, hwA, hiA, hxA, hcA⟩ := terms_level_ok hok hlw hinst hu
  obtain ⟨⟨t1, v⟩, hv, h11⟩ := bind_eq_ok h10
  have hT1 : t1.scope = inp.t.scope ∧ StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧ InstOK t1 ∧
      ArenaExtends inp.t.u.levels t1.u.levels ∧ ArenaExtends tA.u.levels t1.u.levels ∧
      (kind = toStr "lift" → arenaCell t1.u.levels v.val = d.params.val[1]?.map level_ast.Univ.Param) := by
    split at hv
    · obtain ⟨i3, hi3, hv⟩ := bind_eq_ok hv
      obtain ⟨⟨v1, t2⟩, hv1, hv⟩ := bind_eq_ok hv
      cases Result.ok_injective hv
      obtain ⟨tB, hokB, hwB, hiB, hxB, hcB⟩ := terms_level_ok hokA hwA hiA hv1
      refine ⟨by rw [tB, tA1], hokB, hwB, hiB, hxA.trans hxB, hxB, fun _ => ?_⟩
      have h1 : d.params.val[1]? = some i3 := vec_index hi3
      rw [h1]; exact hcB
    · next hc2 =>
      cases Result.ok_injective hv
      refine ⟨by rw [tA1], hokA, hwA, hiA, hxA, ArenaExtends.refl _, fun hk => ?_⟩
      exact absurd (by rw [hcnt, ite_eq_left_of_eq_true _ _ (eq_true hk)]) hc2
  obtain ⟨hscope1, hok1, hw1, hi1, hx1, hxA1, hcV⟩ := hT1
  obtain ⟨⟨quot, input2⟩, hquot0, h12⟩ := bind_eq_ok h11
  obtain ⟨eA, hquot, rfl⟩ := prerequisite_nonroot (inp := { inp with t := t1 }) hroot hquot0
  obtain ⟨⟨mk, input3⟩, hmk0, h13⟩ := bind_eq_ok h12
  obtain ⟨eB, hmk, rfl⟩ := prerequisite_nonroot (inp := { inp with t := t1, env := eA }) hroot hmk0
  obtain ⟨b3, hb3, h14⟩ := bind_eq_ok h13
  obtain ⟨s2, hs2, h15⟩ := bind_eq_ok h14
  have hEB : EnvOK inp.t eB synthetic.Context.LIVE rows := (hE.name hquot).name hmk
  have hcond : b3 = true ↔ kind ≠ toStr "type" := by
    simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
      Str.Insts.CoreCmpPartialEqStr.eq, bind_tc_ok] at hb3
    rw [← Result.ok_injective hb3]
    simp
  have hs2' : (s2 = Sum.inl { inp with t := t1, env := eB } ∧
      (kind ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧
        dq.unsafe_ = false ∧ dq.«partial» = false)) ∨
      ∃ e x, s2 = Sum.inr (core.result.Result.Err e, x) := by
    split at hs2
    · rename_i hbt
      obtain ⟨r1, hr1, hs2⟩ := bind_eq_ok hs2
      cases r1 with
      | Err e => cases Result.ok_injective hs2; exact .inr ⟨_, _, rfl⟩
      | Ok val =>
        obtain ⟨⟨d1, b5⟩, hdb, hs2⟩ := bind_eq_ok hs2
        have hdq : b5 = true → rows quot = some d1 ∧ d1.kind = .Quot "type" := fun hb5 => by
          subst hb5
          unfold parse.views.Input.get_dependency at hr1
          obtain ⟨rv, _, hr1⟩ := bind_eq_ok hr1
          cases rv with
          | Err e => cases Result.ok_injective hr1
          | Ok _ =>
          have hrow := (env_get_rows hEB.table _ _).mp hr1
          split at hdb
          · rename_i k' hk'
            obtain ⟨b6, hb6, hdb⟩ := bind_eq_ok hdb
            unfold alloc.string.String.Insts.CoreCmpPartialEqStr.eq at hb6
            obtain ⟨x, hx, hb6⟩ := bind_eq_ok hb6
            cases Result.ok_injective hb6
            split at hdb
            · rename_i hdx
              obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hdb)
              exact ⟨hrow, by rw [hk', (strOfString_eq_toStr hx type_fits).mp (of_decide_eq_true hdx)]⟩
            · cases (Prod.mk.inj (Result.ok_injective hdb)).2
          · cases (Prod.mk.inj (Result.ok_injective hdb)).2
        change (if b5 = true then _ else _) = ok s2 at hs2
        split at hs2
        · rename_i hb5
          split at hs2
          · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; exact .inr ⟨_, _, rfl⟩
          · rename_i hun
            split at hs2
            · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2; exact .inr ⟨_, _, rfl⟩
            · rename_i hpa
              cases Result.ok_injective hs2
              obtain ⟨hr, hkd⟩ := hdq hb5
              exact .inl ⟨rfl, fun _ => ⟨d1, hr, hkd, by simpa using hun, by simpa using hpa⟩⟩
        · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2; exact .inr ⟨_, _, rfl⟩
    · rename_i hbt
      cases Result.ok_injective hs2
      exact .inl ⟨rfl, fun hc => absurd (hcond.mpr hc) hbt⟩
  rcases hs2' with ⟨rfl, hdepQ⟩ | ⟨e, x, rfl⟩
  swap
  · cases (Prod.mk.inj (Result.ok_injective h15)).1
  dsimp only at h15
  obtain ⟨b4, hb4, h16⟩ := bind_eq_ok h15
  obtain ⟨s3, hs3, h17⟩ := bind_eq_ok h16
  have hcond : b4 = true ↔ (kind = toStr "lift" ∨ kind = toStr "ind") := by
    split at hb4
    · rename_i hb2t
      cases Result.ok_injective hb4
      have : kind = toStr "lift" := of_decide_eq_true (kb ▸ hb2t)
      exact ⟨fun _ => .inl this, fun _ => rfl⟩
    · rename_i hb2f
      have hnl : kind ≠ toStr "lift" := fun h' => hb2f (kb ▸ decide_eq_true h')
      obtain ⟨b6, hb6, hb4⟩ := bind_eq_ok hb4
      have k6 := str_eq_ok hb6
      split at hb4
      · rename_i h6
        cases Result.ok_injective hb4
        have : kind = toStr "ind" := of_decide_eq_true (k6 ▸ h6)
        exact ⟨fun _ => .inr this, fun _ => rfl⟩
      · rename_i h6
        cases Result.ok_injective hb4
        have : kind ≠ toStr "ind" := fun h' => h6 (k6 ▸ decide_eq_true h')
        exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => (h.elim hnl this).elim⟩
  have hs3' : (s3 = Sum.inl () ∧ ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ dm, rows mk = some dm ∧
      dm.kind = .Quot "ctor" ∧ dm.unsafe_ = false ∧ dm.«partial» = false)) ∨
      ∃ e x, s3 = Sum.inr (core.result.Result.Err e, x) := by
    split at hs3
    · rename_i hbt
      obtain ⟨r1, hr1, hs3⟩ := bind_eq_ok hs3
      cases r1 with
      | Err e => cases Result.ok_injective hs3; exact .inr ⟨_, _, rfl⟩
      | Ok val =>
        obtain ⟨⟨d1, b5⟩, hdb, hs3⟩ := bind_eq_ok hs3
        have hdq : b5 = true → rows mk = some d1 ∧ d1.kind = .Quot "ctor" := fun hb5 => by
          subst hb5
          unfold parse.views.Input.get_dependency at hr1
          obtain ⟨rv, _, hr1⟩ := bind_eq_ok hr1
          cases rv with
          | Err e => cases Result.ok_injective hr1
          | Ok _ =>
          have hrow := (env_get_rows hEB.table _ _).mp hr1
          split at hdb
          · rename_i k' hk'
            obtain ⟨b6, hb6, hdb⟩ := bind_eq_ok hdb
            unfold alloc.string.String.Insts.CoreCmpPartialEqStr.eq at hb6
            obtain ⟨x, hx, hb6⟩ := bind_eq_ok hb6
            cases Result.ok_injective hb6
            split at hdb
            · rename_i hdx
              obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hdb)
              exact ⟨hrow, by rw [hk', (strOfString_eq_toStr hx ctor_fits).mp (of_decide_eq_true hdx)]⟩
            · cases (Prod.mk.inj (Result.ok_injective hdb)).2
          · cases (Prod.mk.inj (Result.ok_injective hdb)).2
        change (if b5 = true then _ else _) = ok s3 at hs3
        split at hs3
        · rename_i hb5
          split at hs3
          · obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3; exact .inr ⟨_, _, rfl⟩
          · rename_i hun
            split at hs3
            · obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3; exact .inr ⟨_, _, rfl⟩
            · rename_i hpa
              cases Result.ok_injective hs3
              obtain ⟨hr, hkd⟩ := hdq hb5
              exact .inl ⟨rfl, fun _ => ⟨d1, hr, hkd, by simpa using hun, by simpa using hpa⟩⟩
        · obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3; exact .inr ⟨_, _, rfl⟩
    · rename_i hbt
      cases Result.ok_injective hs3
      exact .inl ⟨rfl, fun hc => absurd (hcond.mpr hc) hbt⟩
  rcases hs3' with ⟨rfl, hdepM⟩ | ⟨e, x, rfl⟩
  swap
  · cases (Prod.mk.inj (Result.ok_injective h17)).1
  dsimp only at h17
  obtain ⟨⟨eq, input5⟩, heq0, h18⟩ := bind_eq_ok h17
  obtain ⟨e3, heq, rfl⟩ := prerequisite_nonroot (inp := { inp with t := t1, env := eB }) hroot heq0
  have hE3 : EnvOK inp.t e3 synthetic.Context.LIVE rows := ((hE.name hquot).name hmk).name heq
  have hK3 : NamesKeep inp.env e3 := ((name_keep hquot).trans (name_keep hmk)).trans (name_keep heq)
  obtain ⟨hnw3, hnx3⟩ := hK3 hnw
  obtain ⟨r1, _, h19⟩ := bind_eq_ok h18
  cases r1 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h19)).1
  | Ok _ =>
  try dsimp only at h19
  obtain ⟨r2, hr2, h20⟩ := bind_eq_ok h19
  cases r2 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h20)).1
  | Ok val =>
  try dsimp only at h20
  generalize hvk : val.kind = vk at h20
  cases vk with
  | Inductive i3 i4 ctors rec refl nst all res idx =>
    try dsimp only at h20
    split at h20
    case h_2 => obtain ⟨_, _, h20⟩ := bind_eq_ok h20; cases (Prod.mk.inj (Result.ok_injective h20)).1
    rename_i hnp
    split at h20
    case h_2 => obtain ⟨_, _, h20⟩ := bind_eq_ok h20; cases (Prod.mk.inj (Result.ok_injective h20)).1
    rename_i hni
    obtain ⟨s4All, _, h20⟩ := bind_eq_ok h20
    obtain ⟨b6All, _, h20⟩ := bind_eq_ok h20
    cases b6All with
    | true =>
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h20
      obtain ⟨_, _, h20⟩ := bind_eq_ok h20; cases (Prod.mk.inj (Result.ok_injective h20)).1
    | false =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at h20
    by_cases hnst0 : (nst != 0#usize) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnst0)] at h20
      obtain ⟨_, _, h20⟩ := bind_eq_ok h20; cases (Prod.mk.inj (Result.ok_injective h20)).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnst0)] at h20
    by_cases hplen : (alloc.vec.Vec.len val.params != 1#usize) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hplen)] at h20
      obtain ⟨_, _, h20⟩ := bind_eq_ok h20; cases (Prod.mk.inj (Result.ok_injective h20)).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hplen)] at h20
    by_cases hclen : (alloc.vec.Vec.len ctors != 1#usize) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hclen)] at h20
      obtain ⟨_, _, h20⟩ := bind_eq_ok h20; cases (Prod.mk.inj (Result.ok_injective h20)).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hclen)] at h20
    have hvlen : val.params.val.length = 1 := by simpa using hplen
    obtain ⟨i7, hi7, h21⟩ := bind_eq_ok h20
    have hctors : ctors.val = [i7] := by
      have hl : ctors.val.length = 1 := by simpa using hclen
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
      have h0 : ctors.val[0]? = some i7 := vec_index hi7
      rw [hx] at h0 ⊢
      cases h0; rfl
    obtain ⟨r3, _, h22⟩ := bind_eq_ok h21
    cases r3 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h22)).1
    | Ok _ =>
    try dsimp only at h22
    obtain ⟨r4, hr4, h23⟩ := bind_eq_ok h22
    cases r4 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h23)).1
    | Ok val1 =>
    try dsimp only at h23
    obtain ⟨⟨d1Eq, b7Eq⟩, hd1Eq, h23a⟩ := bind_eq_ok h23
    clear h23
    have hd1EqVal : d1Eq = val1 := by
      split at hd1Eq
      · split at hd1Eq
        · split at hd1Eq
          · split at hd1Eq <;> exact (Prod.mk.inj (Result.ok_injective hd1Eq)).1.symm
          · exact (Prod.mk.inj (Result.ok_injective hd1Eq)).1.symm
        · exact (Prod.mk.inj (Result.ok_injective hd1Eq)).1.symm
      · exact (Prod.mk.inj (Result.ok_injective hd1Eq)).1.symm
    subst d1Eq
    change (if b7Eq = true then _ else _) = _ at h23a
    cases b7Eq with
    | false =>
      rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at h23a
      obtain ⟨_, _, h23a⟩ := bind_eq_ok h23a; cases (Prod.mk.inj (Result.ok_injective h23a)).1
    | true =>
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h23a
    by_cases hvu : val.unsafe_ = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hvu)] at h23a
      obtain ⟨_, _, h23a⟩ := bind_eq_ok h23a; cases (Prod.mk.inj (Result.ok_injective h23a)).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hvu)] at h23a
    by_cases hvp : val.partial = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hvp)] at h23a
      obtain ⟨_, _, h23a⟩ := bind_eq_ok h23a; cases (Prod.mk.inj (Result.ok_injective h23a)).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hvp)] at h23a
    by_cases hdu : val1.unsafe_ = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hdu)] at h23a
      obtain ⟨_, _, h23a⟩ := bind_eq_ok h23a; cases (Prod.mk.inj (Result.ok_injective h23a)).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hdu)] at h23a
    by_cases hdp : val1.partial = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hdp)] at h23a
      obtain ⟨_, _, h23a⟩ := bind_eq_ok h23a; cases (Prod.mk.inj (Result.ok_injective h23a)).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hdp)] at h23a
    obtain ⟨i8, hi8, h24⟩ := bind_eq_ok h23a
    obtain ⟨⟨eu, t2⟩, heu, h25⟩ := bind_eq_ok h24
    obtain ⟨ht2, hok2, hw2, hin2, hx2, hcell2⟩ := terms_level_ok hok1 hw1 hi1 heu
    obtain ⟨⟨t3, _⟩, ht3, h26⟩ := bind_eq_ok h25
    obtain ⟨⟨s4, _⟩, hs4, h27⟩ := bind_eq_ok h26
    obtain ⟨v1, _, h28⟩ := bind_eq_ok h27
    obtain ⟨eqck, heqck, h29⟩ := bind_eq_ok h28
    obtain ⟨⟨r5, eqck1⟩, hce, h30⟩ := bind_eq_ok h29
    obtain ⟨⟨t4, s5⟩, hip1, h31⟩ := bind_eq_ok h30
    cases r5 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h31)).1
    | Ok _ =>
    try dsimp only at h31
    obtain ⟨⟨t5, _⟩, ht5, h32⟩ := bind_eq_ok h31
    obtain ⟨⟨s6, _⟩, hs6, h33⟩ := bind_eq_ok h32
    obtain ⟨v2, hv2, h34⟩ := bind_eq_ok h33
    obtain ⟨ck, hck, h35⟩ := bind_eq_ok h34
    obtain ⟨⟨r6, ck1⟩, hcqt, h36⟩ := bind_eq_ok h35
    obtain ⟨⟨t6, s7⟩, hip2, h37⟩ := bind_eq_ok h36
    cases r6 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h37)).1
    | Ok _ =>
    try dsimp only at h37
    obtain ⟨⟨r7, t7⟩, hval, h38⟩ := bind_eq_ok h37
    cases r7 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h38)).1
    | Ok _ =>
    obtain ⟨⟨r8, e4⟩, hins, h39⟩ := bind_eq_ok h38
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h39)
    -- the two checkers
    cases take_terms ht3
    cases take_store hs4
    obtain ⟨hckt0, -, -, -, -, -, -⟩ := checker_new_fields heqck
    have hrow : ∀ {n : U32} {dd : env.Decl}, env.Environment.get e3 n = ok (.Ok dd) → rows n = some dd :=
      fun hg => (env_get_rows hE3.table _ _).mp hg
    have hsc2 : t2.scope = inp.t.scope := by rw [ht2]; exact hscope1
    obtain ⟨TI, hTI0, -⟩ := hE3.tyClosed _ _ (hrow hr2)
    obtain ⟨TC, hTC0, -⟩ := hE3.tyClosed _ _ (hrow hr4)
    have hTI : RawTermDenotes (arenaCell eqck.en.t.scope.nodes) val.ty TI := by rw [hckt0, hsc2]; exact hTI0
    have hTC : RawTermDenotes (arenaCell eqck.en.t.scope.nodes) val1.ty TC := by rw [hckt0, hsc2]; exact hTC0
    unfold check.Checker.into_parts nbe.Engine.into_parts at hip1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hip1)
    obtain ⟨hTIeq, hmap, hgE, hxN, hxL, hokE, hwE, hiE⟩ := check_eq_sound (hckt0 ▸ hok2) (hckt0 ▸ hw2) (hckt0 ▸ hin2) hTI hTC
      (by rw [hckt0]; exact LvlEval.param hcell2) hce
    cases take_terms ht5
    cases take_store hs6
    obtain ⟨hckt, hcke, hckc, hckk, hckkn, hckn, hckm, -⟩ := checker_new_fields hck
    obtain ⟨T, hT, hT0⟩ := hclosed
    have hTck : RawTermDenotes (arenaCell ck.en.t.scope.nodes) d.ty T := by
      rw [hckt]
      exact hT.mono (fun i x hc => hxN i x (by rw [hckt0, hsc2]; exact hc))
    obtain ⟨hTsig, ck6, l6, hg6, hne6, hx6, hs6, hok6, hT6, hinf⟩ := check_quotient_type_sig (hckt ▸ hokE) hTck hcqt
    -- validate
    have hnmCell3 : arenaCell e3.names d.name.val = some nm := by
      rw [cast_usize_val] at hnmCell; exact hnx3 _ _ hnmCell
    have hsafe := validate_quotient_safe (arena_index_of_cell hnw3 (by rw [cast_usize_val]; exact hnmCell3))
      hq (reserved_shape_quot (hnmEq ▸ hexp4)) hk hval
    obtain ⟨hrn, -, hnames4, hmap4, -, -⟩ := env_insert_rows hE3.table hins
    have hE4 := hE3.insert_quot hins hk ⟨T, hT, hT0⟩ ⟨hsafe.1, hsafe.2.1⟩ (arenaCell_some_lt hnw3 hnmCell3) hks
    obtain ⟨t6', lv, lb, xs, hck6, _⟩ := hg6
    subst hck6
    have hu6 : t6'.u = eqck1.en.t.u := by
      have := congrArg term.Terms.u hs6
      simpa [hckt] using this
    have hw6 : LevelArenaWF t6'.u.levels := by rw [hu6]; exact hwE
    have hi6 : InstOK t6' := (hckt ▸ hiE).scope_grow hs6 hx6
    have hNodes : ArenaExtends inp.t.scope.nodes t6'.scope.nodes := fun i x hc =>
      hx6 i x (by rw [hckt]; exact hxN i x (by rw [hckt0, hsc2]; exact hc))
    have hLev : ArenaExtends inp.t.u.levels t6'.u.levels := fun i x hc => by
      rw [hu6]; exact hxL i x (by rw [hckt0]; exact hx2 i x (hx1 i x hc))
    have hnb : NodeOverlayOK { ck with en := { ck.en with t := t6', locals := lv, local_binders := lb } }.en :=
      fun k x hx => by simp [hckn] at hx
    have hmb : MetaOverlayOK { ck with en := { ck.en with t := t6', locals := lv, local_binders := lb } }.en :=
      fun k x hx => by simp [hckm] at hx
    have hnameCell : arenaCell inp.env.names d.name.val = some nm := by
      rw [cast_usize_val] at hnmCell; exact hnmCell
    have hL1 : ArenaExtends t1.u.levels t6'.u.levels := fun i x hc => by
      rw [hu6]; exact hxL i x (by rw [hckt0]; exact hx2 i x hc)
    have hcellU : arenaCell t6'.u.levels u.val = d.params.val[0]?.map level_ast.Univ.Param := by
      have h0 : d.params.val[0]? = some i2 := vec_index hi2
      rw [h0]; exact hL1 _ _ (hxA1 _ _ hcA)
    have hcellV : kind = toStr "lift" → arenaCell t6'.u.levels v.val = d.params.val[1]?.map level_ast.Univ.Param :=
      fun hk => by
        obtain ⟨p, hp⟩ : ∃ p, d.params.val[1]? = some p := by
          rw [List.getElem?_eq_getElem (by rw [hlen, ite_eq_left_of_eq_true _ _ (eq_true hk)]; omega)]; exact ⟨_, rfl⟩
        have hc := hcV hk
        rw [hp] at hc ⊢
        exact hL1 _ _ hc
    have hvp : val.params.val = [i8] := by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hvlen
      have h0 : val.params.val[0]? = some i8 := vec_index hi8
      rw [hx] at h0 ⊢
      cases h0; rfl
    have hcellE : arenaCell t6'.u.levels eu.val = val.params.val[0]?.map level_ast.Univ.Param := by
      rw [hvp, hu6]
      exact hxL _ _ (by rw [hckt0]; exact hcell2)
    have hmap' : RawLvlMap (LevelSubst (arenaCell t6'.u.levels) val1.params.val (val.params.val.map Lvl.param)) TC
        (eqReflRaw eq eu) := by
      rw [hu6, hvp]; exact hmap
    refine ⟨quot, mk, eq, u, v, eA, eB, e3,
      { ck with en := { ck.en with t := t6', locals := lv, local_binders := lb } }, hquot, hmk, heq, by
        rcases hexp with ⟨hk', he⟩ | ⟨hk', he⟩ | ⟨hk', he⟩ | ⟨hk', he⟩ <;>
          [exact .inl ⟨hk', by rw [hnameCell, hnmEq, he]⟩;
           exact .inr (.inl ⟨hk', by rw [hnameCell, hnmEq, he]⟩);
           exact .inr (.inr (.inl ⟨hk', by rw [hnameCell, hnmEq, he]⟩));
           exact .inr (.inr (.inr ⟨hk', by rw [hnameCell, hnmEq, he]⟩))],
      hlen, hcellU, hcellV, hTsig ▸ hT, hdepQ, hdepM,
      ⟨val, val1, i7, eu, TC, hrow hr2, ⟨i3, i4, ctors, rec, refl, nst, all, res, idx, hvk, hnp, hni, hctors⟩,
        hvlen, hrow hr4, hcellE, hTIeq ▸ hTI0, hTC0, hmap'⟩,
      hsafe.1, hsafe.2.1, hE4, hrn, hnames4, hmap4,
      ((name_kept hquot).trans (name_kept hmk)).trans (name_kept heq),
      ((name_grow hquot).trans (name_grow hmk)).trans (name_grow heq), hK3,
      hE3.grow hNodes hlw.mem hw6.mem hLev, hckk, hckkn, hcke, hckc, hok6, hw6, hnb, hmb, hne6, hNodes, hLev, ?_⟩
    intro W G hstore hw
    obtain ⟨G1, Δ1, -, hstore1, -⟩ := checker_with_safety_grown_inv hstore heqck
    have hs5 : eqck1.en.s = eqck.en.s := by obtain ⟨_, _, _, _, rfl, _⟩ := hgE; rfl
    obtain ⟨G2, Δ2, hgrown, -, -, hdep2, hpar2, huns2, hpart2, hloc2, -⟩ :=
      checker_with_safety_grown_inv (hs5 ▸ hstore1) hck
    have hnf := not_hasFree_of_matches hw hok6.terms.nodesWF hnb ⟨T, hT6, hT0⟩
    obtain ⟨_, en1, t', hp, hls, hck1, τ, u', Δ0, hl0, hdep0, hpar0, -, huns0, hpart0, hd1, hd2⟩ :=
      infer_sort_closed_sound W (hgrown t6' lv lb hw) hnf hinf
    unfold check.Checker.into_parts nbe.Engine.into_parts at hip2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hip2)
    subst hck1
    have ht7 : t7 = t' := hsafe.2.2
    subst ht7
    have hls' : LevelSteps t6' t7 := by rw [hp.sameT] at hls; exact hls
    obtain ⟨hsT, hokT, hwT, hiT, hxT⟩ := hls'.ok hok6 hw6 hi6
    have hNT : ArenaExtends inp.t.scope.nodes t7.scope.nodes := by rw [hsT]; exact hNodes
    have hv2' : v2.val = d.params.val := by
      have := vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl) d.params
      rw [this] at hv2
      cases Result.ok_injective hv2
      rfl
    refine ⟨⟨hE4.grow hNT hlw.mem hwT.mem (hLev.trans hxT), hokT, hwT, hiT, hNT, hLev.trans hxT, hxT⟩, ?_⟩
    exact ⟨τ, u', Δ0, hl0, hdep0.trans hdep2, hpar0.trans (hpar2.trans hv2'), huns0.trans huns2,
      hpart0.trans hpart2, hd1, hd2⟩
  | _ =>
    obtain ⟨_, _, h20⟩ := bind_eq_ok h20
    cases (Prod.mk.inj (Result.ok_injective h20)).1

#print axioms quotient_declare_sound

end Layered.Check
