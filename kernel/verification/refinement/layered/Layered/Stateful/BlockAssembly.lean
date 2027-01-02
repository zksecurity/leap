import Layered.Stateful.Inductive

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.Transfer
open Leap.Host.PureRun (LegalReply)
open Leap.Statement (pureClosures)
open Layered.Terms Layered.Check Layered.Session Layered.Sim
open Model

namespace Layered.Stateful

/-- The source call on the successful attempt. Only the inner borrow is a function
of the environment. The enclosing save has its own observed reply. -/
def GenerationSource (s₀ : parse.Input) (g : RepGhost) (rows : List Model.Row)
    (s : parse.Input) (cfg : limits.Config) (checks : nbe.Store)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (names : alloc.vec.Vec U32)
    (pkg : BlockGenerated) (out : parse.Input) (store : nbe.Store) : Prop :=
  ∃ reply : env.Environment → DeclMapReply, (∀ ev, Leap.Host.Transfer.ArcReplyOK ev.decls (reply ev)) ∧
    ((∃ search saved ev after committed outer,
      limits.Config.impl.scoped cfg = .ok search ∧ Leap.Host.Transfer.ArcReplyOK s.env.decls outer ∧
      saveDeclsReply s.env outer = .ok (saved, ev) ∧
      generateNestedReply reply { s with env := ev, transaction_failed := true } search checks
        inds.deref ctors.deref names.deref .Generated = .ok (.Ok pkg, after, store) ∧
      env.Environment.discard_decls after.env saved = .ok committed ∧
      out = { after with env := committed, transaction_failed := s.transaction_failed }) ∨
    (∃ ready taken retry fresh, ArenasExtend s taken ∧ ArenasExtend taken s ∧
      PackageStoreSplit g rows g.rows ready taken fresh ∧ ready.package_verdicts.2.contents.entries = [] ∧
      ContextProgress ready s ∧ savedBlockFields ready = savedBlockFields s ∧
      DeclCountGrowth s.env ready.env 0 ∧ BlockStageCore s₀ g rows List.nil taken fresh ∧
      EnvOK taken.t taken.env synthetic.Context.LIVE g.rows ∧
      generateNestedReply reply taken retry fresh inds.deref ctors.deref names.deref .Generated =
        .ok (.Ok pkg, out, store)))

/-- The source equations consumed by block assembly, retaining the actual generation path. -/
def AcceptedBlockSteps (g : RepGhost) (rows : List Model.Row) (s : parse.Input) (cfg : limits.Config)
    (checks : nbe.Store) (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
    (header : inductive.BlockHeader) (s' : parse.Input) (checks' : nbe.Store) : Prop :=
    ∃ (first : inductive.Ind) (recs : Slice inductive.Rec) (input1 input3 input4 input5 : parse.Input)
      (used used' : NameSet) (recnames : alloc.vec.Vec U32) (generated : alloc.vec.Vec env.Decl)
      (recursive reflexive : Bool) (nested : Usize) (result : U32) (idx : alloc.vec.Vec U32),
      inds.val[0]? = some first ∧ recs.val = List.nil ∧
      inductive.check_block_closed s (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
        .ok (.Ok ()) ∧
      inductive.check_block_literals s (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
        .ok (.Ok (), input1) ∧
      inductive.reserve_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recs = .ok (.Ok used) ∧
      inductive.check_ind_metadata (alloc.vec.Vec.deref inds) header.np (alloc.vec.Vec.deref header.ps)
        (alloc.vec.Vec.deref header.names) first.d.unsafe_ = .ok (.Ok ()) ∧
      inductive.check_ctor_params input1 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref header.ps) header.np
        (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref header.levels) first.d.unsafe_ = .ok (.Ok ()) ∧
      inductive.reject_block_nested_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
        .ok (.Ok ()) ∧
      inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = .ok (recnames, input3) ∧
      inductive.check_recursor_names input3 (alloc.vec.Vec.deref recnames) (alloc.vec.Vec.deref header.names)
        (alloc.vec.Vec.deref ctors) = .ok (.Ok ()) ∧
      ArenasExtend input3 input4 ∧
      GenerationSource s g rows input3 cfg checks inds ctors recnames
        (generated, recursive, reflexive, nested, result, idx) input4 checks' ∧
      (∀ n, used'.Mem n ↔ used.Mem n ∨ ∃ d ∈ generated.val, d.«name» = n) ∧
      inductive.install_inductive_metadata input4 (alloc.vec.Vec.deref inds) recursive reflexive nested result
        (alloc.vec.Vec.deref idx) = .ok input5 ∧
      inductive.validate_all input5 used' = .ok (.Ok (), s')

theorem GenerationSource.identity_none {s₀ s out : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {cfg : limits.Config} {checks store : nbe.Store}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {names : alloc.vec.Vec U32} {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool}
    {nested : Usize} {result : U32} {idx : alloc.vec.Vec U32}
    (h : GenerationSource s₀ g rows s cfg checks inds ctors names
      (generated, recursive, reflexive, nested, result, idx) out store) :
    ∀ d ∈ generated.val, d.identity = none := by
  obtain ⟨_, _, paths⟩ := h
  rcases paths with ⟨_, _, _, _, _, _, _, _, _, gen, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, gen⟩
  · exact generate_nested_reply_identity_none gen
  · exact generate_nested_reply_identity_none gen

/-- The guarded call commits its context, or the successful retry advances the
context refreshed by rollback and rewind. Taking the new store preserves the tag. -/
theorem GenerationSource.progress {s₀ s out : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {cfg : limits.Config} {checks store : nbe.Store}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {names : alloc.vec.Vec U32} {pkg : BlockGenerated}
    (h : GenerationSource s₀ g rows s cfg checks inds ctors names pkg out store) :
    ContextProgress out s := by
  obtain ⟨_, _, paths⟩ := h
  rcases paths with ⟨_, _, _, _, _, _, _, _, _, gen, _, rfl⟩ |
    ⟨ready, taken, _, _, _, _, split, _, progress, _, _, _, _, gen⟩
  · have step := generate_nested_reply_progress gen
    exact step
  · obtain ⟨_, shape⟩ := split.shape
    have same : ContextProgress taken ready := ContextProgress.of_eq (by rw [shape]) (by rw [shape])
    exact ((generate_nested_reply_progress gen).trans same).trans progress

/-- The retry uses the recorded store's invariant and holder. Its stage is anchored
at the original block input so the physical frame includes both package takes. -/
theorem retry_neutral {s original ready taken : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {splitRows : U32 → Option env.Decl} {checks fresh : nbe.Store}
    (initial : PackageStoreSplit g rows splitRows s original checks)
    (recorded : PackageStoreSplit g rows g.rows ready taken fresh)
    (stage : BlockStageCore original g rows List.nil taken fresh)
    (live : EnvOK taken.t taken.env synthetic.Context.LIVE g.rows)
    (progress : ContextProgress ready s) :
    BlockStageNeutral s g rows List.nil taken fresh := by
  obtain ⟨_, shape⟩ := recorded.shape
  have same : ContextProgress taken ready := ContextProgress.of_eq (by rw [shape]) (by rw [shape])
  have frame := stage.frame
  have before := initial.core.frame
  have core : BlockStageCore s g rows List.nil taken fresh :=
    { stage with
      arenas := initial.core.grow.trans stage.arenas
      packed := initial.packed.trans stage.packed
      frame := ⟨frame.1.trans before.1, frame.2.1.trans before.2.1, frame.2.2.1.trans before.2.2.1,
        frame.2.2.2.1.trans before.2.2.2.1, frame.2.2.2.2.trans before.2.2.2.2⟩
      kept := ⟨stage.kept.1.trans initial.core.kept.1, stage.kept.2.trans initial.core.kept.2⟩ }
  refine ⟨core, by simp, by simp, by simp, live, ?_, recorded.storeInv, same.trans progress⟩
  rw [recorded.env_eq]
  exact recorded.holder

/-- A recorder only changes the term backing and the package slot. After the rewind,
old literal checks still refer to the same cells and declarations. -/
theorem retry_front {s a ready z : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {checks fresh : nbe.Store}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl} {first : inductive.Ind} {ps : List Model.Name}
    {names : alloc.vec.Vec U32} {used : NameSet}
    (h : BlockFrontOut s k g rows inds ctors header b first ps names used a checks)
    (stage : BlockStageNeutral s g rows List.nil z fresh)
    (recorded : PackageStoreSplit g rows g.rows ready z fresh)
    (up : ArenasExtend a z) (down : ArenasExtend z a)
    (fields : savedBlockFields ready = savedBlockFields a)
    (count : DeclCountGrowth a.env ready.env 0) :
    BlockFrontOut s k g rows inds ctors header b first ps names used z fresh := by
  obtain ⟨_, take⟩ := recorded.shape
  have shape : z = { a with
      t := z.t, env := z.env, context := z.context, generations := z.generations,
      transaction_failed := z.transaction_failed, package_verdicts := z.package_verdicts } := by
    have eq : ready = savedBlockFields a ready := congrFun fields ready
    rw [take, eq]
    rfl
  have frame : BlockInputFrame a z := by unfold BlockInputFrame; rw [shape]
  have marked : ∀ u, DepMarked z u → DepMarked a u := by rw [shape]; intros; assumption
  have flag : z.string_package = a.string_package := by rw [shape]
  have views : z.views = a.views := by rw [shape]
  have row (n : U32) : lookupDeclInMap z.env.decls n = lookupDeclInMap a.env.decls n :=
    (stage.store.envRows.map n).trans (h.stage.store.envRows.map n).symm
  have spelled : ∀ nm ∈ Layered.Check.strLitNames, Spelled a.env nm → Spelled z.env nm := by
    intro nm mem sp
    obtain ⟨n, d, get, den, present⟩ := sp
    have den' := NameKeyDenotes.mono up.2.2.2.2.2 den
    exact ⟨n, d, stage.store.keys.spelling nm (strLit_fixed _ mem) n _ den'
      (up.2.2.2.2.1 _ _ (h.stage.store.keys.tables.2.2.2.2.2.1 _ _ get)), den', (row n).trans present⟩
  have lit := Layered.Check.LiteralAdmission.grow_cells h.stage.store.terms.store h.entry.1.2.2
    h.literals up.2.2.1 marked flag spelled
  have entry : EntryPhys z := by
    obtain ⟨⟨tables, recording, deps⟩, clique⟩ := h.entry
    have declared : ∀ n, Declared a n → Declared z n := fun _ hit =>
      declared_of_rows stage.store.envRows views hit (declared_rows h.stage.store.envRows hit)
    have closed := deps.grow up.2.2.1 declared (by rw [shape]) (by rw [shape]) (by rw [shape])
    refine ⟨⟨?_, by rw [shape]; exact recording, closed⟩, by rw [shape]; exact clique⟩
    have ns : z.names = a.names := by rw [shape]
    have ls : z.levels = a.levels := by rw [shape]
    have es : z.exprs = a.exprs := by rw [shape]
    exact ⟨ns.symm ▸ tables.1.mono (fun _ hn => hn.mono up.2.2.2.2.2),
      ls.symm ▸ tables.2.1.mono (fun _ ⟨u, hu⟩ => ⟨u, up.2.2.2.1 _ _ hu⟩),
      es.symm ▸ tables.2.2.mono (fun _ ⟨raw, read, closed⟩ => ⟨raw, read.mono up.2.2.1.cells, closed⟩)⟩
  have spk : StringPackageOK z := by
    refine ⟨?_, fun e x dep cell => flag.trans (h.stringPackage.2 e x (marked e dep) (down.2.2.1.cells _ _ cell))⟩
    intro set nm mem
    obtain ⟨text, n, d, fixed, cell, spell, present, safe, part, den⟩ := h.stringPackage.1 (flag ▸ set) nm mem
    have den' := den.mono up
    have cell' := up.2.2.2.2.1 _ _ cell
    have get := stage.store.keys.spelling nm (strLit_fixed _ mem) n text den' cell'
    refine ⟨text, n, d, fixed, cell', ?_, (row n).trans present, safe, part, den'⟩
    rw [spelling_rows stage.store.envRows get]
    rw [spelling_rows h.stage.store.envRows (spelling_some_parts spell).1] at spell
    rw [shape]
    exact spell
  have nat : NatLiteralVisibleOK z :=
    h.natLitVisible.of_transport up.2.2.2.2.2 marked (fun _ _ _ cell => down.2.2.1.cells _ _ cell)
      (fun n d hit => ⟨d, (row n).trans hit⟩) (by intro n d hit; rw [views]; exact id)
  exact h.retry stage up down frame lit entry spk nat (by rw [recorded.env_eq]; exact count) recorded.tag

/-- A retry checks the same submitted block using the restored names and a fresh
store. Its resolution witness uses the successful call's own borrow reply. -/
theorem retry_route {cfg : limits.Config} {reply : env.Environment → DeclMapReply}
    {s original front ready taken cur cur' out s' : parse.Input} {k : Model.K}
    {g : RepGhost} {rows : List Model.Row} {splitRows : U32 → Option env.Decl}
    {checks fresh checksOut : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl} {first : inductive.Ind} {ps sp : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used used' : NameSet} {generated : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {idx : alloc.vec.Vec U32}
    (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k) (hsp : BlockStageSpells s sp)
    (initial : PackageStoreSplit g rows splitRows s original checks)
    (hfront : BlockFrontOut s k g rows inds ctors header b first ps recnames used front checks)
    (hfieldsC : ∀ c ∈ ctors.val, c.fields.val ≤ 2 ^ 32)
    (hrecGood : ∀ rn ∈ recnames.val, RecGood front.env rn)
    (hfrontScope : TermArenasExtend front.t.scope s.t.scope)
    (hNoStrInputs : front.string_package = false →
      (∀ i ∈ inds.val, ¬ Layered.Check.CTermHasStr (fun u => termCell front.t.scope u.val) i.d.ty) ∧
      (∀ c ∈ ctors.val, ¬ Layered.Check.CTermHasStr (fun u => termCell front.t.scope u.val) c.d.ty))
    (hreply : ∀ ev, Leap.Host.Transfer.ArcReplyOK ev.decls (reply ev))
    (up : ArenasExtend front taken) (down : ArenasExtend taken front)
    (recorded : PackageStoreSplit g rows g.rows ready taken fresh)
    (progress : ContextProgress ready s) (fields : savedBlockFields ready = savedBlockFields front)
    (count : DeclCountGrowth front.env ready.env 0)
    (stage : BlockStageCore original g rows List.nil taken fresh)
    (live : EnvOK taken.t taken.env synthetic.Context.LIVE g.rows)
    (gen : generateNestedReply reply taken cfg fresh inds.deref ctors.deref recnames.deref .Generated =
      .ok (.Ok (generated, recursive, reflexive, nested, result, idx), cur, checksOut))
    (hused : ∀ n, used'.Mem n ↔ used.Mem n ∨ ∃ d ∈ generated.val, d.«name» = n)
    (hinstall : inductive.install_inductive_metadata cur inds.deref recursive reflexive nested result idx.deref = .ok cur')
    (hvalid : inductive.validate_all cur' used' = .ok (.Ok (), out))
    (hreturn : parse.Input.return_package_verdicts out checksOut = .ok s') :
    ∃ rs, BlockStageNeutral s g rows List.nil taken fresh ∧
      BlockFrontOut s k g rows inds ctors header b first ps recnames used taken fresh ∧
      BlockRouteOk s k g rows sp inds ctors header b first fresh generated recursive reflexive nested
        result idx cur checksOut rs ∧
      ((∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r) →
        BlockResolutionWitness s s' g.rows b sp rs) := by
  have neutral := retry_neutral initial recorded stage live progress
  have resumed := retry_front hfront neutral recorded up down fields count
  have good : ∀ rn ∈ recnames.val, RecGood taken.env rn := fun rn mem =>
    (hrecGood rn mem).mono hfront.stage.store.keys.tables.1 stage.store.keys.tables.1 up.2.2.2.2.1
  obtain ⟨rs, route⟩ := block_route_ok resumed neutral hfieldsC good hin hinv hsp hreply gen
  refine ⟨rs, neutral, resumed, route, fun reserved => block_resolution_witness_accepted hin hinv hsp resumed
    hfieldsC good (down.2.2.1.trans hfrontScope) hreply reserved ?_ gen route hused hinstall hvalid hreturn⟩
  have cells : termCell taken.t.scope = termCell front.t.scope := by
    funext j
    cases cell : termCell taken.t.scope j with
    | some v => exact (down.2.2.1.cells _ _ cell).symm
    | none =>
      cases prior : termCell front.t.scope j with
      | none => rfl
      | some v => exact absurd (up.2.2.1.cells _ _ prior) (by rw [cell]; simp)
  have same : taken.string_package = front.string_package := by
    obtain ⟨_, shape⟩ := recorded.shape
    rw [shape]
    have eq := congrArg parse.Input.string_package (congrFun fields ready)
    exact eq
  rw [cells, same]
  exact hNoStrInputs

/-- Neutral public composition of the front, route and finish stages for an accepted
inductive block (safe or unsafe) over caller rows `rows`. -/
theorem check_block_split_route {cfg : limits.Config}
    {s taken checked s' : parse.Input} {checks checks' : nbe.Store} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {splitRows : U32 → Option env.Decl}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hnp : b.params < 2 ^ 32)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none) (hfieldsC : ∀ c ∈ ctors.val, c.fields.val ≤ 2 ^ 32)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsplit : PackageStoreSplit g rows splitRows s taken checks)
    (hcheck : AcceptedBlockSteps g rows taken cfg checks inds ctors header checked checks')
    (hreturn : parse.Input.return_package_verdicts checked checks' = .ok s') :
    ∃ (first : inductive.Ind) (recursive reflexive : Bool) (nested : Usize) (result : U32)
      (idx : alloc.vec.Vec U32) (generated : alloc.vec.Vec env.Decl) (sp : List Model.Name) (rs : List Model.Row),
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      (blockSafeB b = true → Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
      BlockResolutionWitness s s' g.rows b sp rs ∧
      DeclCountGrowth s.env s'.env
        (blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
          blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val).length ∧
      ∃ rows' : U32 → Option env.Decl,
        List.Forall₂ (DenotesRow s')
          (blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
            blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) rs ∧
        (∀ d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
            blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val, g.rows d.«name» = none) ∧
        (∀ h d, rows' h = some d ↔ g.rows h = some d ∨
          (d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
            blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val ∧ d.«name» = h)) ∧
        ((blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
            blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val).map (·.«name»)).Nodup ∧
        Model.BlockFresh (Model.logical k.entries) (Model.flaggedNames k.entries) rs ∧
        (∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r) ∧
        SafeRowRefs (Model.logical (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩])) ∧
        (∀ d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
            blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val,
          d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
          ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) ∧
        RepStoreCore s' rows' ∧ PartialShape s'.env ∧ EnvOK s'.t s'.env synthetic.Context.LIVE rows' ∧
        RepCaches s' { g with rows := rows' } ∧
        RepJobs s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
          { g with rows := rows' } ∧
        DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows' ∧
        (RepPhys s g.rows → RepPhys s' rows') := by
  classical
  let sp := (Model.spelledNames.filter fun nm => decide (nm ∈ fixedNames)).filter fun nm =>
    decide (∃ text h, SpellingText text ∧ synthetic.resolve s.env s.context text = .ok (some h) ∧ DenotesName s h nm)
  have hsp : BlockStageSpells s sp := by
    intro nm
    simp only [sp, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨⟨hs, hf⟩, hr⟩ => ⟨hf, hs, hr⟩, fun ⟨hf, hs, hr⟩ => ⟨⟨hs, hf⟩, hr⟩⟩
  have hspSub : sp ⊆ Model.spelledNames := fun nm hnm => ((hsp nm).mp hnm).2.1
  obtain ⟨first, recs, input1, input3, input4, input5, used, used', recnames, generated, recursive, reflexive,
    nested, resLevel, idx, hfirst, hrecs, hclosed, hlit, hreserve, hmeta, hctorp, hnested, hrecn, hcheckrec,
    growth, hgen, hused, hinstall, hvalid⟩ := hcheck
  obtain ⟨ps, hfront⟩ := block_stage_front hin hinv hsplit hwf hhdr hden hnp hidC hord hfirst hrecs hclosed hlit
    hreserve hmeta hctorp hnested hrecn hcheckrec
  have hlitShape : input1 = { taken with string_package := input1.string_package } := by
    obtain ⟨_, rfl⟩ := check_block_literals_spk hlit
    rfl
  obtain ⟨_, hsplitShape⟩ := hsplit.shape
  have hrecCached : input3 = { input1 with env := input3.env } ∧
      ∀ rn ∈ recnames.val, RecGood input3.env rn := by
    have h1Env : input1.env = s.env := by rw [hlitShape, hsplitShape]
    have hrecUnfold := hrecn
    unfold inductive.reserved_recursor_names at hrecUnfold
    obtain ⟨iter, hiter, hloop⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrecUnfold
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
    cases Result.ok_injective hiter
    have hnt1 : NameTablesOK input1.env := by rw [h1Env]; exact hin.store.keys.tables
    have hcn1 : input1.env.compact_name_intern = none := by rw [h1Env]; exact hin.store.compactNone
    obtain ⟨-, hout, -, -, -, -⟩ := reserved_recursor_names_loop_ok _ input1 _ (recnames, input3) hloop
    obtain ⟨-, -, -, hgood⟩ := reserved_recursor_names_loop_tables _ input1 _ (recnames, input3) hloop hnt1 hcn1
    exact ⟨hout, hgood fun _ hrn => by cases hrn⟩
  have hrecShape : input3 = { input1 with env := input3.env } := hrecCached.1
  have hrecGood : ∀ rn ∈ recnames.val, RecGood input3.env rn := hrecCached.2
  have hfrontNeutral := front_neutral hin hsplit hfront.stage hlitShape hrecn hrecShape hfront.decls.2
  have hfrontCtx : input3.context = s.context := by rw [hrecShape, hlitShape, hsplitShape]
  have hfrontGen : input3.generations = s.generations := by rw [hrecShape, hlitShape, hsplitShape]
  have hfrontScope : TermArenasExtend input3.t.scope s.t.scope := by
    rw [hrecShape, hlitShape]; exact hsplit.rewind.2.2.1
  have hprogCur : ContextProgress input4 s :=
    hgen.progress.trans (ContextProgress.of_eq hfrontCtx hfrontGen)
  have hidGen : ∀ d ∈ generated.val, d.identity = none := hgen.identity_none
  have hNoStrInputs : input3.string_package = false →
      (∀ i ∈ inds.val, ¬ Layered.Check.CTermHasStr (fun u => termCell input3.t.scope u.val) i.d.ty) ∧
      (∀ c ∈ ctors.val, ¬ Layered.Check.CTermHasStr (fun u => termCell input3.t.scope u.val) c.d.ty) := by
    have takenCore := BlockStageCore.at_entry hin hsplit
    obtain ⟨lit0, sp0⟩ := front_literals_taken hin hsplit
    obtain ⟨-, -, hNoStr0⟩ := front_literals takenCore.store.keys.tables takenCore.store.terms.store.terms lit0 sp0 hlit
    intro hsp3
    have hsp1 : input1.string_package = false := by rw [hrecShape] at hsp3; exact hsp3
    have ht3 : input3.t = taken.t := by rw [hrecShape, hlitShape]
    rw [ht3]
    simpa only [vec_deref_val] using hNoStr0 hsp1
  obtain ⟨start, store, rs, neutral, front, extendsOut, scope, hroute, witness⟩ :
      ∃ start store rs, BlockStageNeutral s g rows List.nil start store ∧
        BlockFrontOut s k g rows inds ctors header b first ps recnames used start store ∧
        ArenasExtend start input4 ∧ TermArenasExtend start.t.scope s.t.scope ∧
        BlockRouteOk s k g rows sp inds ctors header b first store generated recursive reflexive nested
          resLevel idx input4 checks' rs ∧
        ((∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r) →
          BlockResolutionWitness s s' g.rows b sp rs) := by
    obtain ⟨reply, valid, paths⟩ := hgen
    rcases paths with ⟨search, saved, ev, after, committed, outer, _, arc, save, gen, discard, shape⟩ |
      ⟨ready, again, retry, fresh, up, down, recorded, _, progress, fields, count, stage, live, gen⟩
    · obtain ⟨rs, route, witness⟩ := block_route_committed hin hinv hsp hfront hfrontNeutral hfieldsC
        hrecGood hfrontScope hNoStrInputs valid arc save gen discard shape hprogCur hused hinstall hvalid hreturn
      exact ⟨input3, checks, rs, hfrontNeutral, hfront, growth, hfrontScope, route, witness⟩
    · obtain ⟨rs, neutral, front, route, witness⟩ := retry_route hin hinv hsp hsplit hfront
        hfieldsC hrecGood hfrontScope hNoStrInputs valid up down recorded
        (progress.trans (ContextProgress.of_eq hfrontCtx hfrontGen)) fields count stage live gen
        hused hinstall hvalid hreturn
      exact ⟨again, fresh, rs, neutral, front, down.trans growth, down.2.2.1.trans hfrontScope, route, witness⟩
  have hacc := block_stage_finish hin neutral extendsOut front hroute hfieldsC hprogCur hidGen scope
    hused hinstall hvalid hreturn
  obtain ⟨rows', hdenR, hfreshG, htable, hnodup, hfreshM, hresM, hsafeRefs, hmentions, hstore, hpartial,
    hlive, hcaches, hjobs, hident, hphys⟩ := hacc
  have hwit := witness hresM
  have hcnt := block_accepted_decl_count hroute hinstall hvalid hreturn
  obtain ⟨recStage, hcore, -, -, -, -, -, -, hres, hidx, -, -, -, -, -, -, -, -, hsafeR, hunsafeR⟩ := hroute
  have hrc : Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs := by
    cases hs : blockSafeB b with
    | true =>
      obtain ⟨-, syn, -, -, -, hpos, -, -, hev, -⟩ := hsafeR hs
      have wf := hwf.extend hin.store hcore.store hcore.arenas
      obtain ⟨_, ext, _, store, -⟩ := install_inductive_metadata_frame hcore.store
        (inds := alloc.vec.Vec.deref inds) (indexLevels := alloc.vec.Vec.deref idx)
        (by simpa only [vec_deref_val] using wf.1) hres (by simpa only [vec_deref_val] using hidx) hinstall
      have validEnv := (validate_all_safe hvalid store.envRows store.keys.tables.1).1
      have support := block_predecessor_support hin hinv hsp hwit hfreshM (by
        intro h n den
        rw [return_package_verdicts_eq hreturn]
        change NameKeyDenotes (arenaCell checked.env.name_keys) h n
        rw [validEnv]
        exact den.mono (hcore.arenas.trans ext))
      exact safe_block_rows_checks hs hfreshM hresM hpos (fun closed => hev hresM closed support)
    | false =>
      exact unsafe_block_rows_checks hfreshM hresM (hunsafeR hs).1
  have hcone : blockSafeB b = true → Model.RefsInCone sp k.entries (.inductive b.params b.types) rs := by
    intro hs
    exact (hsafeR hs).2.choose_spec.2.2.2.2.2.2.2
  exact ⟨first, recursive, reflexive, nested, resLevel, idx, generated, sp, rs, hspSub, hrc.1, hrc.2, hcone,
    hwit, hcnt, rows', hdenR, hfreshG, htable, hnodup, hfreshM, hresM, hsafeRefs, hmentions, hstore, hpartial,
    hlive, hcaches, hjobs, hident, hphys⟩

end Layered.Stateful
