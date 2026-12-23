import Layered.Check.FlushFrames
import Layered.Check.NativeVerdicts
import Layered.Check.GenerateStages
import Layered.Check.Transaction
import Layered.Check.ValidateAllDeps
import Layered.Check.QuoteInv
import Layered.Check.HolderTransport

/-! # The verdict-map writeback between two worker attempts -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

private theorem EnvOK.closed_root {t ev ctx rows m d root} (env : EnvOK t ev ctx rows)
    (row : lookupDeclInMap ev.decls m = Result.ok (some d)) (member : root ∈ declRoots d) : TermClosed t root := by
  have indexed := Result.ok_injective ((env.table.map m).symm.trans row)
  rcases List.mem_cons.mp member with rfl | body
  · exact env.tyClosed m d indexed
  · cases kind : d.kind <;> simp only [kind] at body
    case Definition v hints =>
      obtain rfl := List.mem_singleton.mp body
      exact (env.valueClosed m d _ hints indexed kind).toTermClosed
    case Recursor np ni nm nmin rules k ind =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp body
      exact env.rhsClosed m d np ni nm nmin rules k ind r indexed kind hr
    all_goals contradiction

private theorem NodeBelow.back {a b : scope_backend.Storage} {root e : U32}
    (growth : TermArenasExtend a b) {raw} (decoded : RawTermDenotes (termCell a) root raw)
    (below : NodeBelow (termCell b) root e) :
    NodeBelow (termCell a) root e ∧ ∃ x, termCell a e.val = some x := by
  suffices NodeBelow (termCell a) root e ∧ ∃ r, RawTermDenotes (termCell a) e r by
    obtain ⟨path, _, denotes⟩ := this
    exact ⟨path, rawTermDenotes_cell denotes⟩
  induction below with
  | root => exact ⟨.root, _, decoded⟩
  | child _ cell child ih =>
    obtain ⟨path, _, parent⟩ := ih
    obtain ⟨x, old⟩ := rawTermDenotes_cell parent
    have eq := Option.some.inj ((growth.cells _ _ old).symm.trans cell)
    subst x
    exact ⟨.child path old child, decode_child parent old child⟩
/-- Diagnostic readback can append nodes between attempts. Every declaration root already
decodes before the append, so the appended nodes introduce no new literal or constant dependency. -/
theorem DeclsClosed.grow {t t' ev ctx rows} (closed : DeclsClosed t ev) (env : EnvOK t ev ctx rows)
    (growth : TermArenasExtend t.scope t'.scope) : DeclsClosed t' ev where
  partialShape := closed.partialShape
  blockMeta := closed.blockMeta
  consts := by
    intro m d row root member n h
    obtain ⟨_, denotes, _⟩ := env.closed_root row member
    exact closed.consts m d row root member n (constReach_back growth h denotes)
  nat := by
    intro m d row root member e k below cell
    obtain ⟨_, denotes, _⟩ := env.closed_root row member
    obtain ⟨path, x, old⟩ := below.back growth denotes
    exact closed.nat m d row root member e k path (old.trans ((growth.cells _ _ old).symm.trans cell))
  str := by
    intro m d row root member e x below cell
    obtain ⟨_, denotes, _⟩ := env.closed_root row member
    obtain ⟨path, _, old⟩ := below.back growth denotes
    exact closed.str m d row root member e x path (old.trans ((growth.cells _ _ old).symm.trans cell))
  byteArray := by
    intro m d row root member e x below cell
    obtain ⟨_, denotes, _⟩ := env.closed_root row member
    obtain ⟨path, _, old⟩ := below.back growth denotes
    exact closed.byteArray m d row root member e x path (old.trans ((growth.cells _ _ old).symm.trans cell))

/-- The state handed to authorization after diagnostic readback carries the actual
verdicts and the value invariant of the same ghost that witnesses empty locals. -/
theorem worker_readback_store {rows G Δ G'} {en out : nbe.Engine}
    (outer : OuterOK rows en) (post : QuotePost .full rows G Δ en out G') (empty : out.locals.val = [])
    (closed : DeclsClosed en.t en.env) (holder : HolderOK en.t en.env en.s.verdict_known en.s.native) :
    DeclsClosed out.t out.env ∧ HolderOK out.t out.env out.s.verdict_known out.s.native ∧
    StoreInv (engineWorld out) G' out.s out.env ∧ ∀ lid, G'.locals out.s.context.val lid = none := by
  refine ⟨?_, ?_, post.inv.toStoreInv, ?_⟩
  · rw [post.env]
    exact closed.grow outer.env post.xN
  · rw [post.env, post.verdictKnown, post.native]
    exact holder.grow post.xN post.xL (.refl _) (.refl _) (fun _ d hd => ⟨d, hd, RowKept.refl d⟩)
  · intro lid
    rw [post.inv.frame.context]
    cases h : G'.locals Δ.context lid with
    | none => rfl
    | some l =>
      obtain ⟨_, lookup, _⟩ := post.inv.extra.openLocals _ _ h
      rw [empty] at lookup
      cases lookup

end Layered.Check
