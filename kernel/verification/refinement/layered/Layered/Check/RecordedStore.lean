import Layered.Check.GenerateInnerOk

/-!
# The recorded store

Store invariants for the static world of a captured context, including transport through environment growth.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A reset has no live declarations or native operations. Its known slots are unchanged. -/
def worldWithoutNative (W : World) : World :=
  { W with decl := fun _ => none, natOp := fun _ => none, byteOp := fun _ => none, authorized := fun _ => False }

theorem worldWithoutNative_extends (W : World) : WorldExtends (worldWithoutNative W) W :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, (fun _ _ h => by cases h), rfl,
    (fun _ _ h => by cases h), (fun _ _ h => by cases h), fun _ h => h.elim⟩

/-- A retained receipt cannot authorize a reduction in a reset world, even if the cached name
still occupies the `String.ofList` slot. -/
theorem worldWithoutNative_ok (W : World) (R : Rd) : NativeOK (worldWithoutNative W) R :=
  fun _ _ _ _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h), fun h => by
    have impossible := h.2
    cases impossible⟩

/-- A store satisfying the invariant in every world that authorizes its verdict map satisfies it, with its
map cleared, in any world. -/
theorem storeInv_of_guard {s : nbe.Store} {ev : env.Environment}
    (guard : ∀ W' ev', NativeOK W' ⟨s, ev'⟩ → StoreInv W' Ghost.init s ev') (W : World) :
    ∃ vs, StoreInv W Ghost.init { s with native := vs } ev := by
  obtain ⟨vs0, hent⟩ : ∃ vs0 : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global,
      vs0.contents.entries = [] := by
    have hspec := KernelModel.map_clear_spec s.native
    rw [show std.collections.hash.map.HashMap.clear s.native = Result.ok _ from rfl, WP.spec_ok] at hspec
    exact ⟨_, hspec⟩
  have h0 := guard (worldWithoutNative W) ev (worldWithoutNative_ok W _)
  exact ⟨vs0, h0.mono_world_with_native (worldWithoutNative_extends W) (fun _ _ hm => by simp [hent] at hm)⟩

/-- The declarations of a static world are its rows. -/
theorem staticWorld_decl_rows {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hrows : EnvRows ev rows) (n : U32) :
    (staticWorld t ev ctx kn).decl n = (rows n).map declInfo := by
  unfold staticWorld; dsimp only
  cases hr : rows n with
  | none =>
    split
    · rename_i hex
      obtain ⟨d, hd⟩ := hex
      rw [env_get_opt_rows hrows n, hr] at hd
      cases Result.ok_injective hd
    · rfl
  | some d =>
    simp only [Option.map_some]
    split
    · rename_i hex
      have hd : ev.get_opt n = Result.ok (some d) := by rw [env_get_opt_rows hrows n, hr]
      have hch : hex.choose = d :=
        Option.some.inj (Result.ok_injective (hex.choose_spec.symm.trans hd))
      rw [hch]
    · rename_i hex
      exact (hex ⟨d, by rw [env_get_opt_rows hrows n, hr]⟩).elim

/-- The static world at a captured context grows with the terms, the name tables and the rows. -/
theorem staticWorld_extends_grow {t0 t1 : term.Terms} {ev0 ev1 : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows0 rows1 : U32 → Option env.Decl}
    (hlive : ctx.live = false)
    (hE0 : EnvOK t0 ev0 ctx rows0) (hE1 : EnvOK t1 ev1 ctx rows1)
    (hxN : TermArenasExtend t0.scope t1.scope)
    (hxL : ArenaExtends t0.u.levels t1.u.levels)
    (hxNm : ArenaExtends ev0.names ev1.names)
    (hxK : ArenaExtends ev0.name_keys ev1.name_keys)
    (hSub : ∀ n d, rows0 n = some d → rows1 n = some d) :
    WorldExtends (staticWorld t0 ev0 ctx kn) (staticWorld t1 ev1 ctx kn) := by
  have hIdxMono : ∀ i v,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev0.names i = Result.ok v →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev1.names i = Result.ok v :=
    IndexExtends.of_extends hxNm
  have hNatMono : ∀ n op,
      (staticWorld t0 ev0 ctx kn).natOp n = some op →
      (staticWorld t1 ev1 ctx kn).natOp n = some op := by
    intro n op hnop
    unfold staticWorld at hnop ⊢; dsimp only at hnop ⊢
    split at hnop
    · rename_i h0
      have hEqOp : h0.choose = op := Option.some.inj hnop
      obtain ⟨s0, hs0, hn0⟩ := h0.choose_spec
      obtain ⟨_, ha, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective ha
      obtain ⟨_, hi, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hi
      obtain ⟨a1, ha1, hs0⟩ := bind_eq_ok hs0
      have hs1 : (do
          let a ← env.Environment.impl.names ev1
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s0 := by
        rw [env.Environment.impl.names, bind_ok, lift, bind_ok, hIdxMono _ _ ha1, bind_ok]; exact hs0
      split
      · rename_i h1
        obtain ⟨s1, hs1', hn1⟩ := h1.choose_spec
        rw [hs1] at hs1'; cases Result.ok_injective hs1'
        rw [hn0] at hn1; rw [← Option.some.inj (Result.ok_injective hn1), hEqOp]
      · rename_i h1; exact (h1 ⟨h0.choose, s0, hs1, hn0⟩).elim
    · cases hnop
  refine
    { node := fun _ _ h => hxN.cells _ _ h
      srcLevel := fun l lv h => hxL l.val lv h
      level := fun l u h => by
        have hev : LvlEval (arenaCell t0.u.levels) l u := by
          unfold staticWorld at h; dsimp only at h
          split at h
          · rename_i hex; cases Option.some.inj h; exact hex.choose_spec
          · cases h
        have hev1 : LvlEval (arenaCell t1.u.levels) l u := hev.mono hxL
        unfold staticWorld; dsimp only
        have hex : ∃ u', LvlEval (arenaCell t1.u.levels) l u' := ⟨u, hev1⟩
        simp only [hex, ↓reduceDIte]
        congr 1; exact LvlEval.functional hex.choose_spec hev1
      decl := fun n d hd => by
        rw [staticWorld_decl_rows hE0.table] at hd
        rw [staticWorld_decl_rows hE1.table]
        cases hr : rows0 n with
        | none => rw [hr] at hd; cases hd
        | some r =>
          rw [hr] at hd; simp only [Option.map_some] at hd
          rw [hSub n r hr]; exact hd
      known := rfl
      natOp := hNatMono
      byteOp := fun _ _ h => byteOpAt_mono hxNm h
      authorized := fun n hnm0 =>
        NativeMatch.mono hxN hxL (IndexExtends.of_extends hxK) (IndexExtends.of_extends hxNm)
            (fun text m h => by
              unfold synthetic.resolve at h ⊢
              simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h)
            (fun m d hd => by
              have hr := hE0.table.map m
              rw [hd] at hr
              rw [hE1.table.map m, hSub m d (Result.ok_injective hr).symm]) hnm0 }

/-- An environment invariant at a captured context carries to a grown environment satisfying the live
invariant: a captured context resolves independently of the environment. -/
theorem EnvOK.nonlive_grow {t0 t1 : term.Terms} {ev0 ev1 : env.Environment} {ctx : synthetic.Context}
    {rows0 rows1 : U32 → Option env.Decl} (hlive : ctx.live = false) (hE0 : EnvOK t0 ev0 ctx rows0)
    (hE1 : EnvOK t1 ev1 synthetic.Context.LIVE rows1) (hxNm : ArenaExtends ev0.names ev1.names) :
    EnvOK t1 ev1 ctx rows1 :=
  { hE1 with
    reservedNamed := fun text n htx hres =>
      hxNm _ _ (hE0.reservedNamed text n htx (by rw [resolve_nonlive_env (ev := ev1) hlive]; exact hres)) }

/-- A store invariant at a captured context carries to a grown environment over the same terms. -/
theorem storeInv_static_grow {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows rows' : U32 → Option env.Decl} {G : Ghost} {s : nbe.Store} (hlive : ctx.live = false)
    (hE : EnvOK t ev ctx rows) (hE' : EnvOK t ev' ctx rows') (hxNm : ArenaExtends ev.names ev'.names)
    (hxK : ArenaExtends ev.name_keys ev'.name_keys) (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hv : VerdictsOK t ev ctx s.native) (h : StoreInv (staticWorld t ev ctx ctx.known) G s ev) :
    StoreInv (staticWorld t ev' ctx ctx.known) G s ev' := by
  have hX := staticWorld_extends_grow (kn := ctx.known) hlive hE hE' (TermArenasExtend.refl _)
    (ArenaExtends.refl _) hxNm hxK hsub
  have hv' : VerdictsOK t ev' ctx s.native :=
    VerdictsOK.grow hv (TermArenasExtend.refl _) (ArenaExtends.refl _) (IndexExtends.of_extends hxK)
      (IndexExtends.of_extends hxNm) (fun text _ m hm => by rw [resolve_nonlive_env (ev := ev) hlive]; exact hm)
      (rowsKept_of_rows hE.table hE'.table hsub)
  have h1 := h.mono_world_with_native hX (VerdictsOK.nativeOK_static (s := { s with native := s.native }) hv')
  exact Layered.Check.StoreInv.env_grow h1 hE hE' hsub

end Layered.Check
