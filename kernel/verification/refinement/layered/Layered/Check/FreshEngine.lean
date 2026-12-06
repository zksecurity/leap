import Layered.Check.Continuing
import Layered.Check.TermStep

/-!
# Fresh Checkers over an Input

`Checker::with_safety` and `Checker::continuing` build an engine over a term store, an environment and
the live synthetic context, with no node or metadata overlays. Such an engine satisfies `OuterOK`
from the store's and the environment's invariants, and its world is the world of every engine over
the same static parts.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `W` is the world of every engine over the terms `t`, the environment `ev`, the live context and
the known names `kn`. -/
def WorldOf (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) (W : World) : Prop :=
  ∀ en : nbe.Engine, en.t = t → en.env = ev → en.context = synthetic.Context.LIVE → en.known = kn →
    engineWorld en = W

/-- An engine over a store, an environment and the live context with no overlays satisfies `OuterOK`. -/
theorem fresh_engine_outer {rows : U32 → Option env.Decl} {en : nbe.Engine} {t : term.Terms}
    {ev : env.Environment} {kn : nbe.Known} {W : World}
    (ht : en.t = t) (hev : en.env = ev) (hctx : en.context = synthetic.Context.LIVE) (hkn : en.known = kn)
    (hn : en.nodes.val = []) (hm : en.«meta».val = [])
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev synthetic.Context.LIVE rows) (hK : nbe.Known.new ev synthetic.Context.LIVE = ok kn)
    (hW : WorldOf t ev kn W) (hNat : ∀ n, W.authorized n → NatReservedOK W) :
    OuterOK rows en ∧ engineWorld en = W := by
  have hWe : engineWorld en = W := hW en ht hev hctx hkn
  subst ht hev hkn
  refine ⟨⟨hok, hlw, hinst, fun k x hx => by simp [hn] at hx, fun k x hx => by simp [hm] at hx,
    by rw [hctx]; exact hE, by rw [hctx]; exact knownOK_live hK, by rw [hWe]; exact hNat⟩, hWe⟩

/-- `Checker::with_safety` (`check.rs:160-177`) over an input: the checker's engine satisfies `Inv` in a
root frame and `OuterOK`, its world is the input's, and its store keeps `StoreInv`. -/
theorem checker_with_safety_ok {rows : U32 → Option env.Decl} {t : term.Terms} {ev : env.Environment}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker} {kn : nbe.Known}
    {W : World} {G : Ghost}
    (h : check.Checker.with_safety t ev synthetic.Context.LIVE s params unsafe_ = ok ck)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev synthetic.Context.LIVE rows) (hK : nbe.Known.new ev synthetic.Context.LIVE = ok kn)
    (hW : WorldOf t ev kn W) (hNat : ∀ n, W.authorized n → NatReservedOK W)
    (hstore : StoreInv W G s ev) :
    ∃ G' Δ, Inv (engineWorld ck.en) G' Δ ck.en ∧ OuterOK rows ck.en ∧ engineWorld ck.en = W ∧
      StoreInv W G' ck.en.s ev ∧ ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = synthetic.Context.LIVE ∧
      ck.en.known = kn ∧ ck.en.locals.val = [] ∧ ck.en.«meta».val = [] ∧ Δ.params = params.val ∧
      Δ.unsafe_ = unsafe_ ∧ Δ.partial_ = false ∧ ck.gadgets = none := by
  have h0 := h
  unfold check.Checker.with_safety at h0
  obtain ⟨store1, -, h0⟩ := bind_eq_ok h0
  obtain ⟨en, hnew, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  obtain ⟨ht, hev, hctx, hknew, hn, hm, hl, -⟩ := engine_new_fields hnew
  have hkn : en.known = kn := Result.ok_injective (hknew.symm.trans hK)
  obtain ⟨ho, hWe⟩ := fresh_engine_outer (rows := rows) ht hev hctx hkn hn hm hok hlw hinst hE hK
    hW hNat
  have hwm : WorldMatches W en := hWe ▸ ho.world
  obtain ⟨G', Δ, hinv, hst, -, -, hpar, huns, hpart, -, hgad⟩ := checker_with_safety_inv hstore h hwm
  exact ⟨G', Δ, hWe ▸ hinv, ho, hWe, hst, ht, hev, hctx, hkn, hl, hm, hpar, huns, hpart, hgad⟩

/-- `Checker::continuing` (`check.rs`) over an input: the checker's engine with the saved locals
satisfies `Inv` and `OuterOK`, its world is the input's, and its store keeps `StoreInv`. -/
theorem checker_continuing_ok {rows : U32 → Option env.Decl} {t : term.Terms} {ev : env.Environment}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker} {kn : nbe.Known}
    {W : World} {G : Ghost} {locals : alloc.vec.Vec (U32 × Option U32)} {lbs : alloc.vec.Vec (U32 × U32)}
    (h : check.Checker.continuing t ev synthetic.Context.LIVE s params unsafe_ locals lbs = ok ck)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev synthetic.Context.LIVE rows) (hK : nbe.Known.new ev synthetic.Context.LIVE = ok kn)
    (hW : WorldOf t ev kn W) (hNat : ∀ n, W.authorized n → NatReservedOK W)
    (hstore : StoreInv W G s ev)
    (hopen : ∀ (lid : Nat) (l : LocalCode), G.locals s.context.val lid = some l →
      ∃ tyExpr, locals.val[l.index]? = some (tyExpr, l.value) ∧
        Evidence W G.locals (.dependent s.context.val) (.eval CEnv.empty tyExpr l.ty)) :
    ∃ G' Δ, Inv (engineWorld ck.en) G' Δ ck.en ∧ OuterOK rows ck.en ∧ engineWorld ck.en = W ∧
      StoreInv W G' ck.en.s ev ∧ G'.locals = G.locals ∧ ck.en.s.context = s.context ∧
      Δ.context = s.context.val ∧ Δ.locals = G.locals s.context.val ∧ ck.en.locals = locals ∧
      ck.en.local_binders = lbs ∧ ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.«meta».val = [] ∧ ck.gadgets = none ∧
      Δ.params = params.val ∧ Δ.unsafe_ = unsafe_ ∧ Δ.partial_ = false := by
  have h0 := h
  unfold check.Checker.continuing at h0
  obtain ⟨e, hnew, h0⟩ := bind_eq_ok h0
  obtain ⟨e1, hil, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  unfold nbe.Engine.initialize_locals at hil
  obtain ⟨b, -, hil⟩ := bind_eq_ok hil
  obtain ⟨_, -, hil⟩ := bind_eq_ok hil
  cases Result.ok_injective hil
  obtain ⟨ht, hev, hctx, hknew, hn, hm, -⟩ := engine_new_fields hnew
  have hkn : e.known = kn := Result.ok_injective (hknew.symm.trans hK)
  obtain ⟨ho, hWe⟩ := fresh_engine_outer (rows := rows)
    (en := { { e with locals := locals } with local_binders := lbs }) ht hev hctx hkn hn hm hok hlw hinst hE
    hK hW hNat
  have hwm : WorldMatches W _ := hWe ▸ ho.world
  obtain ⟨G', Δ, hinv, hst, hGl, hctxs, hΔc, hΔl, hloc, hlb, hte, heve, -, -, hpar, huns, hpart⟩ :=
    checker_continuing_inv hstore hopen h hwm
  exact ⟨G', Δ, hWe ▸ hinv, ho, hWe, hst, hGl, hctxs, hΔc, hΔl, hloc, hlb, hte, heve, hm, rfl, hpar, huns, hpart⟩

theorem view_name_grow {vw1 vw2 : nbe.View} (hw1 : InMemoryArenaWF vw1.env.names)
    (hw2 : InMemoryArenaWF vw2.env.names) (hx : ArenaExtends vw1.env.names vw2.env.names) {n : U32} {s : Str}
    (h : nbe.View.name vw1 n = ok s) : nbe.View.name vw2 n = ok s := by
  unfold nbe.View.name env.Environment.impl.names at h ⊢
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  rw [arena_index_of_cell hw2 (hx _ _ (arena_index_cell hw1 ha1))]
  simpa using h

theorem nat_op_choose_eq {M F : nbe.Engine} {n : U32}
    (hgrow : ∀ s, nbe.View.name (engineView M) n = ok s → nbe.View.name (engineView F) n = ok s)
    {op : nbe.NatOp} (h : (engineWorld M).natOp n = some op) : (engineWorld F).natOp n = some op := by
  classical
  simp only [engineWorld] at h ⊢
  split at h
  · rename_i hM
    cases h
    obtain ⟨s, hs, hop⟩ := hM.choose_spec
    have hF : ∃ op s, nbe.View.name (engineView F) n = ok s ∧ nbe.nat_op s = ok (some op) :=
      ⟨_, s, hgrow s hs, hop⟩
    split
    · rename_i hF'
      obtain ⟨s', hs', hop'⟩ := hF'.choose_spec
      rw [hgrow s hs] at hs'
      cases Result.ok_injective hs'
      rw [hop] at hop'
      exact congrArg some (Option.some.inj (Result.ok_injective hop')).symm
    · rename_i hnF
      exact absurd hF hnF
  · cases h

/-- The world of an engine over an environment with more rows and an extended names arena extends the
world of an engine over the earlier environment. -/
theorem engineWorld_extends_grow {M F : nbe.Engine} {rows rows' : U32 → Option env.Decl}
    (hxN : ArenaExtends M.t.scope.nodes F.t.scope.nodes) (hxL : ArenaExtends M.t.u.levels F.t.u.levels)
    (hE : EnvRows M.env rows) (hE' : EnvRows F.env rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hw : InMemoryArenaWF M.env.names) (hw' : InMemoryArenaWF F.env.names)
    (hnames : ArenaExtends M.env.names F.env.names) (hkn : F.known = M.known) (hauth : NativeAuthorizedPersists M F) :
    WorldExtends (engineWorld M) (engineWorld F) where
  node _ _ h := hxN _ _ h
  srcLevel _ _ h := hxL _ _ h
  level _ _ h := engineWorld_level.mpr (LvlEval.mono hxL (engineWorld_level.mp h))
  decl n d h := by
    rw [engineWorld_decl_rows hE] at h
    rw [engineWorld_decl_rows hE']
    obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hsub n d0 h0]
    rfl
  known := hkn
  natOp n op h := nat_op_choose_eq (fun s hs => view_name_grow hw hw' hnames hs) h
  authorized n h := by
    simp only [engineWorld] at h ⊢
    obtain ⟨⟨op, s, hs, hop⟩, ha⟩ := h
    exact ⟨⟨op, s, view_name_grow hw hw' hnames hs, hop⟩, hauth n ha⟩

theorem checker_continuing_fields {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    {locals : alloc.vec.Vec (U32 × Option U32)} {lbs : alloc.vec.Vec (U32 × U32)}
    (h : check.Checker.continuing t ev ctx s params unsafe_ locals lbs = ok ck) :
    ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = ctx ∧ nbe.Known.new ev ctx = ok ck.en.known := by
  unfold check.Checker.continuing at h
  obtain ⟨e, hnew, h⟩ := bind_eq_ok h
  obtain ⟨e1, hil, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Engine.initialize_locals at hil
  obtain ⟨b, -, hil⟩ := bind_eq_ok hil
  obtain ⟨_, -, hil⟩ := bind_eq_ok hil
  cases Result.ok_injective hil
  obtain ⟨ht, hev, hctx, hkn, -⟩ := engine_new_fields hnew
  exact ⟨ht, hev, hctx, hkn⟩

theorem NatReservedOK.mono_world {W W' : World} (hX : WorldExtends W W') (h : NatReservedOK W) : NatReservedOK W' := by
  obtain ⟨hz, hs⟩ := h
  refine ⟨fun z hz' => ?_, fun s hs' => ?_⟩
  · rw [hX.known] at hz' ⊢
    obtain ⟨hk, d, hd, hsafe⟩ := hz z hz'
    exact ⟨hk, d, hX.decl _ _ hd, hsafe⟩
  · rw [hX.known] at hs' ⊢
    obtain ⟨hk, d, hd, hsafe⟩ := hs s hs'
    exact ⟨hk, d, hX.decl _ _ hd, hsafe⟩

/-- Native authorization over an environment's live engine guards the reserved `Nat` constructors:
whenever some name is authorized, `Nat.zero` and `Nat.succ` resolve to safe rows. -/
def AuthorizedNatReserved : Prop :=
  ∀ (en : nbe.Engine) (rows : U32 → Option env.Decl), EnvOK en.t en.env synthetic.Context.LIVE rows →
    en.context = synthetic.Context.LIVE → nbe.Known.new en.env synthetic.Context.LIVE = ok en.known →
    ∀ n, (engineWorld en).authorized n → NatReservedOK (engineWorld en)

/-- The guarded `Nat` reservation of the world of every live engine over `t`, `ev` and the known names
`kn` of `ev`. -/
theorem AuthorizedNatReserved.world (hNR : AuthorizedNatReserved) {t : term.Terms} {ev : env.Environment}
    {kn : nbe.Known} {W : World} {rows : U32 → Option env.Decl} (hE : EnvOK t ev synthetic.Context.LIVE rows)
    (hK : nbe.Known.new ev synthetic.Context.LIVE = ok kn) (hW : WorldOf t ev kn W) {en : nbe.Engine}
    (ht : en.t = t) (hev : en.env = ev) (hctx : en.context = synthetic.Context.LIVE) (hkn : en.known = kn) :
    ∀ n, W.authorized n → NatReservedOK W := by
  rw [← hW en ht hev hctx hkn]
  subst ht hev hkn
  exact hNR en rows hE hctx hK

/-- After a phase of `generate_inner`: the phase's checker is taken apart, the environment gains rows
and names, and a continuing checker with the phase's locals satisfies `Inv` and `OuterOK` in a world
that extends the phase's. -/
theorem phase_continuing {rows rows' : U32 → Option env.Decl} {ck ck2 : check.Checker} {G : Ghost} {Δ : Ctx}
    {ev' : env.Environment} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hE' : EnvOK ck.en.t ev' synthetic.Context.LIVE rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hnames : ArenaExtends ck.en.env.names ev'.names)
    (hkn : nbe.Known.new ev' synthetic.Context.LIVE = ok ck.en.known)
    (hauth : ∀ n, NativeMatch ck.en.t ck.en.env ck.en.context n →
      NativeMatch ck.en.t ev' synthetic.Context.LIVE n)
    (hNR : AuthorizedNatReserved)
    (h : check.Checker.continuing ck.en.t ev' synthetic.Context.LIVE ck.en.s params unsafe_ ck.en.locals
      ck.en.local_binders = ok ck2) :
    ∃ G' Δ', Inv (engineWorld ck2.en) G' Δ' ck2.en ∧ OuterOK rows' ck2.en ∧
      WorldExtends (engineWorld ck.en) (engineWorld ck2.en) ∧ G'.locals = G.locals ∧
      ck2.en.locals = ck.en.locals ∧ ck2.en.local_binders = ck.en.local_binders ∧ ck2.en.t = ck.en.t ∧
      ck2.en.env = ev' ∧ ck2.en.context = synthetic.Context.LIVE ∧ ck2.en.«meta».val = [] ∧ ck2.gadgets = none ∧
      Δ'.params = params.val ∧ Δ'.unsafe_ = unsafe_ ∧ Δ'.partial_ = false := by
  obtain ⟨ht2, hev2, hctx2, hkn2⟩ := checker_continuing_fields h
  have hkn2' : ck2.en.known = ck.en.known := Result.ok_injective (hkn2.symm.trans hkn)
  have hW : WorldOf ck.en.t ev' ck.en.known (engineWorld ck2.en) := fun en ht hev hc hk =>
    engineWorld_congr (ht.trans ht2.symm) (hev.trans hev2.symm) (hc.trans hctx2.symm) (hk.trans hkn2'.symm)
  have hX : WorldExtends (engineWorld ck.en) (engineWorld ck2.en) :=
    engineWorld_extends_grow (by rw [ht2]; exact ArenaExtends.refl _) (by rw [ht2]; exact ArenaExtends.refl _)
      ho.env.table (by rw [hev2]; exact hE'.table) hsub ho.env.namesWF (by rw [hev2]; exact hE'.namesWF)
      (by rw [hev2]; exact hnames) hkn2' (fun n ha => by rw [ht2, hev2, hctx2]; exact hauth n ha)
  have hst : StoreInv (engineWorld ck2.en) G ck.en.s ev' :=
    (StoreInv.env_grow hinv.toStoreInv ho.env hE' hsub).mono_world hX
  have hopen : ∀ (lid : Nat) (l : LocalCode), G.locals ck.en.s.context.val lid = some l →
      ∃ tyExpr, ck.en.locals.val[l.index]? = some (tyExpr, l.value) ∧
        Evidence (engineWorld ck2.en) G.locals (.dependent ck.en.s.context.val) (.eval CEnv.empty tyExpr l.ty) := by
    intro lid l hl
    rw [hinv.frame.context] at hl ⊢
    obtain ⟨tyExpr, h1, h2⟩ := hinv.extra.openLocals lid l hl
    exact ⟨tyExpr, h1, h2.mono_world hX⟩
  obtain ⟨G', Δ', hinv2, ho2, -, -, hGl, -, -, -, hloc, hlb, hte, heve, hm, hgad, hpar, huns, hpart⟩ :=
    checker_continuing_ok (rows := rows') h ho.store ho.levels ho.inst
      hE' hkn hW (hNR.world hE' hkn hW ht2 hev2 hctx2 hkn2') hst hopen
  exact ⟨G', Δ', hinv2, ho2, hX, hGl, hloc, hlb, hte, heve, hctx2, hm, hgad, hpar, huns, hpart⟩

theorem checker_with_safety_fields {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (h : check.Checker.with_safety t ev ctx s params unsafe_ = ok ck) :
    ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = ctx ∧ nbe.Known.new ev ctx = ok ck.en.known ∧
      ck.en.nodes.val = [] ∧ ck.en.«meta».val = [] ∧ ck.en.locals.val = [] ∧ ck.gadgets = none := by
  unfold check.Checker.with_safety at h
  obtain ⟨store1, -, h⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := engine_new_fields hnew
  exact ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩

/-- `Checker::with_safety` after earlier work on an engine `M`: over terms and an environment that
extend `M`'s, the checker's engine satisfies `Inv` and `OuterOK` in a world extending `M`'s. -/
theorem checker_with_safety_extends {rows rows' : U32 → Option env.Decl} {M : nbe.Engine} {G : Ghost}
    {t : term.Terms} {ev : env.Environment} {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    {ck : check.Checker}
    (hst : StoreInv (engineWorld M) G s M.env) (hoM : OuterOK rows M)
    (h : check.Checker.with_safety t ev synthetic.Context.LIVE s params unsafe_ = ok ck)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev synthetic.Context.LIVE rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hxN : ArenaExtends M.t.scope.nodes t.scope.nodes) (hxL : ArenaExtends M.t.u.levels t.u.levels)
    (hnames : ArenaExtends M.env.names ev.names) (hkn : nbe.Known.new ev synthetic.Context.LIVE = ok M.known)
    (hauth : ∀ n, NativeMatch M.t M.env M.context n →
      NativeMatch t ev synthetic.Context.LIVE n)
    (hNR : AuthorizedNatReserved) :
    ∃ G' Δ, Inv (engineWorld ck.en) G' Δ ck.en ∧ OuterOK rows' ck.en ∧
      WorldExtends (engineWorld M) (engineWorld ck.en) ∧ StoreInv (engineWorld ck.en) G' ck.en.s ev ∧
      ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = synthetic.Context.LIVE ∧ ck.en.known = M.known ∧
      ck.en.locals.val = [] ∧ ck.en.«meta».val = [] ∧ Δ.params = params.val ∧ Δ.unsafe_ = unsafe_ ∧
      Δ.partial_ = false ∧ ck.gadgets = none := by
  obtain ⟨ht, hev, hctx, hknew, -, -, -, -⟩ := checker_with_safety_fields h
  have hkn' : ck.en.known = M.known := Result.ok_injective (hknew.symm.trans hkn)
  have hW : WorldOf t ev M.known (engineWorld ck.en) := fun en ht' hev' hc' hk' =>
    engineWorld_congr (ht'.trans ht.symm) (hev'.trans hev.symm) (hc'.trans hctx.symm) (hk'.trans hkn'.symm)
  have hX : WorldExtends (engineWorld M) (engineWorld ck.en) :=
    engineWorld_extends_grow (by rw [ht]; exact hxN) (by rw [ht]; exact hxL) hoM.env.table
      (by rw [hev]; exact hE.table) hsub hoM.env.namesWF (by rw [hev]; exact hE.namesWF) (by rw [hev]; exact hnames)
      hkn' (fun n ha => by rw [ht, hev, hctx]; exact hauth n ha)
  have hst' : StoreInv (engineWorld ck.en) G s ev :=
    (StoreInv.env_grow hst hoM.env hE hsub).mono_world hX
  obtain ⟨G', Δ, hinv, ho, -, hst2, ht2, hev2, hctx2, hkn2, hl, hm, hpar, huns, hpart, hgad⟩ :=
    checker_with_safety_ok (rows := rows') h hok hlw hinst hE hkn hW
      (hNR.world hE hkn hW ht hev hctx hkn') hst'
  exact ⟨G', Δ, hinv, ho, hX, hst2, ht2, hev2, hctx2, hkn2, hl, hm, hpar, huns, hpart, hgad⟩

#print axioms NatReservedOK.mono_world
#print axioms checker_with_safety_extends

#print axioms phase_continuing

#print axioms checker_with_safety_ok
#print axioms checker_continuing_ok
#print axioms engineWorld_extends_grow

#print axioms fresh_engine_outer

end Layered.Check
