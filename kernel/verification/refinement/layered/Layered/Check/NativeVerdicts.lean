import Layered.Check.TermArenasEq
import Layered.Check.VerifierOpFrameP

/-! # Provenance of the native verifier's positive cache entries -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe.Physical
open Leap.Host Leap.Host.PureRun Leap.Statement

namespace Layered.Check

theorem NativeMatch.of_equal_cells {t t' : term.Terms} {ev ctx n}
    (hx : TermArenasEq t'.scope t.scope) (hw : TermStoreWF t.scope) (hw' : TermStoreWF t'.scope)
    (hl : arenaCell t'.u.levels = arenaCell t.u.levels)
    (h : NativeMatch t ev ctx n) : NativeMatch t' ev ctx n :=
  h.grow (hx.symm.extends hw hw') (fun _ _ hy => hl ▸ hy)
    (.refl _) (.refl _) (fun _ _ _ p => p) (fun _ d hd => ⟨d, hd, RowKept.refl d⟩)

/-- A returning verifier or recorder preserves its entry cells and carries its output verdicts. -/
structure NativeRecordPost (t out : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (rows : U32 → Option env.Decl) (after : NativeVerdicts) : Prop where
  store : StoreOK out.u.levels out.scope
  levels : LevelArenaWF out.u.levels
  inst : InstOK out
  env : EnvOK out ev ctx rows
  closed : DeclsClosed out ev
  nodes : termCell out.scope = termCell t.scope
  levelCells : arenaCell out.u.levels = arenaCell t.u.levels
  arenas : TermArenasEq out.scope t.scope
  packing : PackingKeep t out
  bounds : out.scope.free_bounds = t.scope.free_bounds
  verdicts : VerdictsOK out ev ctx after

theorem NativeRecordPost.refl {t ev ctx rows vs} (store : StoreOK t.u.levels t.scope)
    (levels : LevelArenaWF t.u.levels) (inst : InstOK t) (env : EnvOK t ev ctx rows)
    (closed : DeclsClosed t ev) (verdicts : VerdictsOK t ev ctx vs) :
    NativeRecordPost t t ev ctx rows vs :=
  ⟨store, levels, inst, env, closed, rfl, rfl, .refl _, .refl _, rfl, verdicts⟩

theorem NativeRecordPost.trans {t mid out ev ctx rows before after}
    (first : NativeRecordPost t mid ev ctx rows before) (last : NativeRecordPost mid out ev ctx rows after) :
    NativeRecordPost t out ev ctx rows after :=
  ⟨last.store, last.levels, last.inst, last.env, last.closed, last.nodes.trans first.nodes,
    last.levelCells.trans first.levelCells, last.arenas.trans first.arenas, first.packing.trans last.packing,
    last.bounds.trans first.bounds, last.verdicts⟩

/-- The verifier's actual rewind preserves the entry cells and the verdicts created by its dependency subruns. -/
theorem native_verify_frameP {rules : limits.Rules} {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {kn : nbe.Known} {vs after : NativeVerdicts} {n : U32} {accepted : Bool}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (env : EnvOK t ev ctx rows)
    (keysBase : FlatBaseOK Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (known : nbe.Known.new ev ctx = .ok kn) (resolved : KnownResolutions ev ctx kn)
    (closed : DeclsClosed t ev) (prior : VerdictsOK t ev ctx vs)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.verify rules t ev ctx vs n
      body.eval body.entry q = .ok ((accepted, out, after), rest)) :
    NativeRecordPost t out ev ctx rows after := by
  let Pre (u : term.Terms) (v : NativeVerdicts) : Prop :=
    StoreOK u.u.levels u.scope ∧ LevelArenaWF u.u.levels ∧ InstOK u ∧
      EnvOK u ev ctx rows ∧ DeclsClosed u ev ∧ VerdictsOK u ev ctx v
  refine native_verify_indP
    (Pre := Pre)
    (P := fun u _ u' v' => NativeRecordPost u u' ev ctx rows v')
    (refl := fun ⟨hs, hl, hi, he, hc, hv⟩ => .refl hs hl hi he hc hv)
    (preOf := fun _ post => ⟨post.store, post.levels, post.inst, post.env, post.closed, post.verdicts⟩)
    (trans := fun _ first last => first.trans last)
    (insert := fun ⟨hs, hl, hi, he, hc, hv⟩ legalStep verRun post hIns => by
      refine { post with verdicts := ?_ }
      intro m member
      rcases hashmap_insert_mem_u32 hIns m true member with ⟨rfl, yes⟩ | old
      · obtain ⟨used, _, receipt⟩ := NativeVerifierRun.of_run legalStep (yes.symm ▸ verRun)
        exact NativeMatch.of_equal_cells post.arenas hs.terms.store post.store.terms.store post.levelCells
          (.run hs hl hi he keysBase known resolved hc hv receipt)
      · exact post.verdicts _ old)
    (tail := fun {u v _ _ _ _ out' _ _} ⟨hs, hl, hi, he, hc, hv⟩ legalTail hTail => by
      obtain ⟨hs', hl', hi', heq, hvals, hpack, hfb⟩ :=
        verifier_op_step_frameP hs hl hi he known resolved legalTail hTail
      have hnodes : termCell out'.scope = termCell u.scope := heq.cells_eq hs'.terms.store hs.terms.store
      have hlc : arenaCell out'.u.levels = arenaCell u.u.levels := by
        funext i
        rw [arenaCell_eq_vals hl'.mem, arenaCell_eq_vals hl.mem, hvals]
      have hll : arenaLen out'.u.levels = arenaLen u.u.levels := by
        rw [← arenaVals_length hl'.mem, ← arenaVals_length hl.mem, hvals]
      have he' : EnvOK _ ev ctx rows := EnvOK.agree he hnodes hll (EnvAgrees.refl _) (.inr rfl) he.namesWF
      have hc' : DeclsClosed out' ev :=
        ⟨hc.partialShape, hnodes ▸ hc.consts, hc.blockMeta, hnodes ▸ hc.nat, hnodes ▸ hc.str⟩
      have hv' : VerdictsOK _ ev ctx _ := fun m hm =>
        NativeMatch.of_equal_cells heq hs.terms.store hs'.terms.store hlc (hv m hm)
      exact ⟨hs', hl', hi', he', hc', hnodes, hlc, heq, hpack, hfb, hv'⟩)
    ⟨store, levels, inst, env, closed, prior⟩ legal run

/-- A cached authorization reuses its receipt, and a successful miss records its generated verifier subrun. -/
theorem authorized_verdictsP {rules : limits.Rules} {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {kn : nbe.Known} {vs after : NativeVerdicts} {n : U32} {accepted : Bool}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (env : EnvOK t ev ctx rows)
    (keysBase : FlatBaseOK Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (known : nbe.Known.new ev ctx = .ok kn) (resolved : KnownResolutions ev ctx kn)
    (closed : DeclsClosed t ev) (prior : VerdictsOK t ev ctx vs)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.authorized rules t ev ctx vs n
      body.eval body.entry q = .ok ((accepted, out, after), rest)) :
    NativeRecordPost t out ev ctx rows after ∧ (accepted = true → NativeMatch out ev ctx n) := by
  rcases nativeAuthorized_callsP run with ⟨found, rfl, rfl, _⟩ | ⟨_, next, previous, verified, insert⟩
  · exact ⟨.refl store levels inst env closed prior, fun yes => prior n (yes ▸ hashmap_get_mem_u32 found)⟩
  · have post := native_verify_frameP store levels inst env keysBase known resolved closed prior legal verified
    have root (yes : accepted = true) : NativeMatch out ev ctx n := by
      obtain ⟨used, _, receipt⟩ := NativeVerifierRun.of_run legal (yes ▸ verified)
      exact NativeMatch.of_equal_cells post.arenas store.terms.store post.store.terms.store post.levelCells
        (.run store levels inst env keysBase known resolved closed prior receipt)
    refine ⟨{ post with verdicts := ?_ }, root⟩
    intro m member
    rcases hashmap_insert_mem_u32 insert m true member with ⟨rfl, yes⟩ | old
    · exact root yes.symm
    · exact post.verdicts _ old

/-- The generated recording loop preserves the entry cells and supplies provenance for its entire output map. -/
theorem record_frame_verdictsP {rules : limits.Rules} {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {kn : nbe.Known} {vs after : NativeVerdicts} {ops : Slice U32}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (env : EnvOK t ev ctx rows)
    (keysBase : FlatBaseOK Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (known : nbe.Known.new ev ctx = .ok kn) (resolved : KnownResolutions ev ctx kn)
    (closed : DeclsClosed t ev) (prior : VerdictsOK t ev ctx vs)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.record rules t ev ctx vs ops
      body.eval body.entry q = .ok ((out, after), rest)) :
    NativeRecordPost t out ev ctx rows after := by
  refine nativeRecord_frameP (P := fun next verdicts => NativeRecordPost t next ev ctx rows verdicts)
    (fun first legal step => ?_) (.refl store levels inst env closed prior) legal run
  exact first.trans (authorized_verdictsP first.store first.levels first.inst first.env keysBase known resolved
    first.closed first.verdicts legal step).1

end Layered.Check
