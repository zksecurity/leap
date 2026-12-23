import Layered.Check.AddTyped
import Layered.Check.CtorRecFields
import Layered.Check.CtorWorld
import Layered.Check.InductiveBridge
import Layered.Check.ParseSoundness
import Layered.Check.ValidateAllDeps
import Layered.Check.RecursorRowBind
import Layered.Check.ShapeRead
import Layered.Check.GenerateInnerOk
import Layered.Check.MetaStore
import Layered.Check.DeclareFrames
import Layered.Check.VerifyRecsOk
import Layered.Check.NdjsonDeps
import Layered.Check.InstallFrame
import Layered.Check.DropRecs

/-!
# Inductive Admission Obligations

The recursor certificates a block's recursor rows are read from (`RecDeclCerts`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes UnivDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell arenaLen
    publicRuleRedexCtx publicRuleRedexRet publicRuleRedexPiType publicRuleSaturatedRedex
    recrHeadSpecWithPerm termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv)

namespace Layered.Check

/-- The recursor declarations' certificates a block's recursor rows are read from: the parameter walk of the first
former, each family's motive certificate and its `InfoIn` locals, the order of all the opened locals, the minor premise
locals among them, the number of minor premises, the gadgets' invariant over the block's rows, the output arenas
`NOut`/`LOut` the checkers' arenas embed into, and the cells of the levels and of `Zero` there. -/
def RecDeclCerts (scope : CheckScope) (rows : U32 → Option env.Decl) (ds : List env.Decl) (ck5 ck7 ck8 : check.Checker)
    (selfRec : inductive.Recursors)
    (NOut : scope_backend.Storage) (LOut : verified_arena.Arena level_ast.Univ) (Δ : Ctx)
    (inds : List inductive.Ind) (ctors : List inductive.Ctor) (i0 : inductive.Ind) (levels : Slice U32) (elim : U32)
    (Pv Mv Miv : List (U32 × RawTerm)) (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) : Prop :=
  ∃ (T : LocalTable) (infos : List inductive.Info) (e0 : U32) (params : List U32)
    (opens : List (List (U32 × RawTerm))),
    PiPeel (scopedEngineWorld scope ck8.en) T Δ (termCell ck8.en.t.scope) ck8.gadgets i0.d.ty Pv e0 ∧
    Pv.length = i0.params.val ∧
    List.Forall₂ (VarOK ck8.en.t.scope ck8.en.locals) params Pv ∧
    List.Forall₂ (fun i info => ∃ n, MotiveCert (scopedEngineWorld scope ck8.en) T Δ ck8.en ck8.gadgets n Pv levels elim i info)
      inds infos ∧
    List.Forall₂ (InfoIn ck8.en.t.scope ck8.en.locals) infos Is ∧
    Mv = Is.map (·.2.2) ∧
    (Pv ++ Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2]) ++ opens.flatten).Pairwise
      (fun a b => a.1.val < b.1.val) ∧
    Miv.Sublist opens.flatten ∧ List.Forall₂ (VarOK ck8.en.t.scope ck8.en.locals) selfRec.minors.val Miv ∧
    Miv.length = ctors.length ∧ Rs.length = ctors.length ∧ selfRec.minors.val.length = ctors.length ∧
    GadgetsInv ck8.en.t (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
        Function.update r c.d.name (some (ctorRow i0.params c)))
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
      ck8.gadgets ∧
    TermArenasExtend ck5.en.t.scope NOut ∧ ArenaExtends ck5.en.t.u.levels LOut ∧
    TermArenasExtend ck8.en.t.scope NOut ∧ ArenaExtends ck8.en.t.u.levels LOut ∧
    ArenaExtends ck7.en.t.u.levels LOut ∧ arenaCell LOut 0 = some .Zero ∧
    List.Forall₂ (fun l p => arenaCell LOut l.val = some (.Param p)) levels.val i0.d.params.val

end Layered.Check
