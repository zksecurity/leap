import LeapRefinement.Levels.Store
import Layered.Nbe.SlotReading
import Layered.Terms.Store

/-! # The level-instantiation invariant for term stores -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Metalean

namespace Layered.Check

/-- Level handle `l'` denotes the level of `l` with parameters `ps` substituted by `vals`. -/
def LevelSubst (levels : Nat → Option level_ast.Univ) (ps : List U32) (vals : List Lvl)
    (l l' : U32) : Prop :=
  ∃ lv, LvlEval levels l lv ∧ LvlEval levels l' (fun φ => lv (substOf ps vals φ))

/-- Level handle `l'` denotes the level `l` denotes over the parameters `ps`, instantiated at what the
levels `us` denote, over every parameter list `qs` over which the `us` denote. The readings of `l` and
the `us` are taken in a well-formed arena that holds them and that `levels` extends. -/
def LevelInst (levels : Nat → Option level_ast.Univ) (ps us : List U32) (l l' : U32) : Prop :=
  ∃ L0 : verified_arena.Arena level_ast.Univ, LevelArenaWF L0 ∧
    (∀ i x, arenaCell L0 i = some x → levels i = some x) ∧ l.val < arenaLen L0 ∧
    (∀ u ∈ us, u.val < arenaLen L0) ∧
    ∀ (qs : List U32) (hqs : qs.Nodup) (hps : ps.Nodup) (σ : Param ps.length → Level qs.length),
      (∀ (i : Fin ps.length) (hi : i.val < us.length),
        UnivDenotes (arenaCell L0) qs hqs (us[i.val]'hi) (σ i)) →
      ∀ lv, UnivDenotes (arenaCell L0) ps hps l lv → UnivDenotes levels qs hqs l' (lv{σ})

/-- Level handle `l'` is `l` with the parameters `ps` substituted by the levels `us`, which evaluate as
`vals`: semantically (`LevelSubst`) and as readings over parameter lists (`LevelInst`). -/
def LevelMapped (levels : Nat → Option level_ast.Univ) (ps us : List U32) (vals : List Lvl)
    (l l' : U32) : Prop :=
  LevelSubst levels ps vals l l' ∧ LevelInst levels ps us l l'

/-- Two raw terms equal up to the level-handle relation `R`. -/
inductive RawLvlMap (R : U32 → U32 → Prop) : RawTerm → RawTerm → Prop where
  | bound {i : Nat} : RawLvlMap R (.bound i) (.bound i)
  | free {v : U32} : RawLvlMap R (.free v) (.free v)
  | sort {l l' : U32} : R l l' → RawLvlMap R (.sort l) (.sort l')
  | const {n : U32} {ls ls' : List U32} : List.Forall₂ R ls ls' → RawLvlMap R (.const n ls) (.const n ls')
  | app {f a f' a' : RawTerm} : RawLvlMap R f f' → RawLvlMap R a a' → RawLvlMap R (.app f a) (.app f' a')
  | lam {t b t' b' : RawTerm} : RawLvlMap R t t' → RawLvlMap R b b' →
      RawLvlMap R (.lam t b) (.lam t' b')
  | pi {t b t' b' : RawTerm} : RawLvlMap R t t' → RawLvlMap R b b' → RawLvlMap R (.pi t b) (.pi t' b')
  | letE {t v b t' v' b' : RawTerm} : RawLvlMap R t t' → RawLvlMap R v v' → RawLvlMap R b b' →
      RawLvlMap R (.letE t v b) (.letE t' v' b')
  | proj {n i : U32} {s s' : RawTerm} : RawLvlMap R s s' → RawLvlMap R (.proj n i s) (.proj n i s')
  | natLit {n : Nat} : RawLvlMap R (.natLit n) (.natLit n)
  | strLit {s : String} : RawLvlMap R (.strLit s) (.strLit s)
  | byteArrayLit {bs : List UInt8} : RawLvlMap R (.byteArrayLit bs) (.byteArrayLit bs)

/-- The memo map of `instantiate_levels`. -/
abbrev InstMap := std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

/-- Each memo entry substitutes the levels of its key's term. -/
def CacheInst (t : term.Terms) (ps us : List U32) (vals : List Lvl) (cache : InstMap) : Prop :=
  ∀ e r, cache.contents.lookup e = some r → ∃ raw raw',
    RawTermDenotes (termCell t.scope) e raw ∧ RawTermDenotes (termCell t.scope) r raw' ∧
    RawLvlMap (LevelMapped (arenaCell t.u.levels) ps us vals) raw raw'

/-- The terms' instantiation memo substitutes the levels of its keys for the recorded instance. -/
def InstOK (t : term.Terms) : Prop :=
  ∃ vals, List.Forall₂ (LvlEval (arenaCell t.u.levels)) t.instance_levels.val vals ∧
    CacheInst t t.instance_params.val t.instance_levels.val vals t.instantiated

end Layered.Check
