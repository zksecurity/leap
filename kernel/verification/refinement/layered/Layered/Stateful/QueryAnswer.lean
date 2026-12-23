import Layered.Stateful.Query
import Layered.Stateful.Native.Spelling
import Layered.Stateful.Native.StringReceipt

/-! Interpretation of successful query answers in the model. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Sim Layered.Stateful.HostBridge

namespace Layered.Stateful

section AnswerSoundness

open Layered.Nbe Layered.Session Layered.Stateful.Native Model.Native
open Metalean CategoryTheory
open Metalean.Checker.Value (punitEnv)

private theorem queryParamHandlesNodup {s : parse.Input} {handles : List U32} {names : List Model.Name}
    (aligned : List.Forall₂ (DenotesName s) handles names) (distinct : names.Nodup) : handles.Nodup := by
  induction aligned with
  | nil => exact List.nodup_nil
  | @cons a nm tail names den rest ih =>
    obtain ⟨avoid, unique⟩ := List.nodup_cons.mp distinct
    refine List.nodup_cons.mpr ⟨?_, ih unique⟩
    intro duplicate
    obtain ⟨other, mem, named⟩ := List.Forall₂.mem_left rest duplicate
    exact avoid (DenotesName.functional named den ▸ mem)

private theorem queryOperandBound {s : parse.Input} {t : term.Terms} {e : U32} {tm : Model.Term}
    (store : StoreOK t.u.levels t.scope) (ext : TermArenasExtend s.t.scope t.scope)
    (denotes : DenotesTerm s e tm) : e.val < termLen t.scope := by
  have root : ∃ nd, termCell s.t.scope e.val = some nd := by
    cases denotes <;> exact ⟨_, by assumption⟩
  obtain ⟨nd, read⟩ := root
  exact termCell_some_lt store.terms.store.packed (ext.cells _ nd read)

private noncomputable def queryResolve (ev : env.Environment) (nm : Model.Name) : Option U32 := by
  classical
  exact if nm ∈ fixedSpellings then
    if h : ∃ o, nameGet ev (toStr (nm.toStringWithSep "." false)) = .ok o then h.choose else none
  else none

private theorem queryResolve_some {ev : env.Environment} {nm : Model.Name} {h : U32}
    (read : queryResolve ev nm = some h) :
    nm ∈ fixedSpellings ∧ nameGet ev (toStr (nm.toStringWithSep "." false)) = .ok (some h) := by
  classical
  unfold queryResolve at read
  split at read
  · rename_i fixed
    split at read
    · rename_i hex
      exact ⟨fixed, hex.choose_spec.trans (congrArg Result.ok read)⟩
    · cases read
  · cases read

private theorem querySpellingBytes {nm : Model.Name} (fixed : nm ∈ fixedSpellings) :
    bv (toStr (nm.toStringWithSep "." false)) = joinBytes nm := by
  have short : ∀ n ∈ fixedSpellings, (joinBytes n).length ≤ 1000 := by decide
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  have bytes := plain_text_bytes plain nonempty
  have len : (nm.toStringWithSep "." false).length ≤ 1000 := by
    have eq := congrArg List.length bytes
    rw [List.length_map, String.length_toList] at eq
    rw [eq]
    exact short nm fixed
  have ascii : ∀ c ∈ (nm.toStringWithSep "." false).toList, c.toNat < 128 := fun c hc =>
    joinBytes_lt plain _ (bytes ▸ List.mem_map_of_mem (f := Char.toNat) hc)
  unfold bv
  rw [toStr_ascii (lit_fits _ len) ascii, bytes]

private theorem querySpellingDenotes {s : parse.Input} (keys : NameKeysOK s.env)
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) {h : U32}
    (read : nameGet s.env (toStr (nm.toStringWithSep "." false)) = .ok (some h)) : DenotesName s h nm := by
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  exact display_denotes keys.tables plain nonempty (keys.tables.2.2.2.2.2.1 _ _ read) (querySpellingBytes fixed)

private noncomputable def queryGen (s : parse.Input) (keys : NameKeysOK s.env) : Layered.Nbe.GenContextC where
  resolve := queryResolve s.env
  domainOnly _ missing := by classical simp [queryResolve, missing]
  injective _ _ _ a b := by
    obtain ⟨fa, ra⟩ := queryResolve_some a
    obtain ⟨fb, rb⟩ := queryResolve_some b
    exact (querySpellingDenotes keys fa ra).functional (querySpellingDenotes keys fb rb)

private theorem queryTermsGrow {s : parse.Input} {t : term.Terms}
    (store : StoreOK s.t.u.levels s.t.scope) (store' : StoreOK t.u.levels t.scope)
    (ext : TermArenasExtend s.t.scope t.scope) (lev : ArenaExtends s.t.u.levels t.u.levels) :
    ArenasExtend s { s with t := t } := by
  have a := store.terms.store
  have b := store'.terms.store
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨List.prefix_refl _, List.prefix_refl _⟩,
    ext, lev, ArenaExtends.refl _, ArenaExtends.refl _⟩
  · exact arenaVals_prefix_of_extends a.packed b.packed ext.packed
  · exact arenaVals_prefix_of_extends a.extra b.extra ext.extra
  · exact arenaVals_prefix_of_extends a.level_args b.level_args ext.level_args
  · exact arenaVals_prefix_of_extends a.wide_masks b.wide_masks ext.wide_masks
  · exact arenaVals_prefix_of_extends a.nats b.nats ext.nats
  · exact arenaVals_prefix_of_extends a.strs b.strs ext.strs
  · exact arenaVals_prefix_of_extends a.byte_arrays b.byte_arrays ext.byte_arrays
  · exact arenaVals_prefix_of_extends store.terms.levelsWF store'.terms.levelsWF lev

private theorem queryResolve_eq {ev : env.Environment} {nm : Model.Name} (fixed : nm ∈ fixedSpellings)
    {o : Option U32} (read : nameGet ev (toStr (nm.toStringWithSep "." false)) = .ok o) :
    queryResolve ev nm = o := by
  classical
  unfold queryResolve
  simp only [fixed, ↓reduceIte]
  split
  · rename_i hex
    exact Result.ok_injective (hex.choose_spec.symm.trans read)
  · rename_i missing
    exact (missing ⟨o, read⟩).elim

private theorem queryGen_known {s : parse.Input} (keys : NameKeysOK s.env)
    {W : Layered.Nbe.World} (known : KnownResolutions s.env synthetic.Context.LIVE W.known) :
    Layered.Nbe.GenKnownMatch W (queryGen s keys) := by
  have atSlot (i : Nat) (nm : Model.Name) (v : Option U32)
      (fixed : nm ∈ fixedSpellings)
      (ht : (knownTexts.map toStr)[i]? = some (toStr (nm.toStringWithSep "." false)))
      (hv : (knownOptions W.known)[i]? = some v) : v = (queryGen s keys).resolve nm := by
    have read := known i _ _ ht hv
    rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at read
    obtain ⟨o, ho, read⟩ := bind_eq_ok read
    cases Result.ok_injective read
    exact (queryResolve_eq fixed ho).symm
  exact ⟨atSlot 0 _ _ (by decide) rfl rfl, atSlot 1 _ _ (by decide) rfl rfl,
    atSlot 2 _ _ (by decide) rfl rfl, atSlot 3 _ _ (by decide) rfl rfl,
    atSlot 4 _ _ (by decide) rfl rfl, atSlot 5 _ _ (by decide) rfl rfl,
    atSlot 6 _ _ (by decide) rfl rfl, atSlot 7 _ _ (by decide) rfl rfl,
    atSlot 8 _ _ (by decide) rfl rfl, atSlot 9 _ _ (by decide) rfl rfl,
    atSlot 14 _ _ (by decide) rfl rfl, atSlot 15 _ _ (by decide) rfl rfl,
    atSlot 16 _ _ (by decide) rfl rfl, atSlot 17 _ _ (by decide) rfl rfl,
    atSlot 18 _ _ (by decide) rfl rfl, atSlot 19 _ _ (by decide) rfl rfl,
    atSlot 10 _ _ (by decide) rfl rfl, atSlot 11 _ _ (by decide) rfl rfl,
    atSlot 12 _ _ (by decide) rfl rfl, atSlot 13 _ _ (by decide) rfl rfl⟩

private theorem QuerySafeRows.of_arenasExtend {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    (grow : ArenasExtend s s') (envRows' : EnvRows s'.env g.rows)
    (rows : QuerySafeRows s k g) : QuerySafeRows s' k g where
  envRows := envRows'
  complete r hr := by
    obtain ⟨h, raw, hit, den⟩ := rows.complete r hr
    exact ⟨h, raw, hit, den.mono grow⟩
  sound h raw hit hu hp := by
    obtain ⟨r, mem, den⟩ := rows.sound h raw hit hu hp
    exact ⟨r, mem, den.mono grow⟩

private theorem querySafeRowInCone {s : parse.Input} {k : Model.K} {g : RepGhost} {en : nbe.Engine}
    (rows : QuerySafeRows s k g) (envEq : en.env = s.env) {h : U32} {d : Layered.Nbe.DeclInfo}
    (present : (engineWorld en).decl h = some d) (safe : d.Safe) :
    ∃ r ∈ Model.logical k.entries, queryDecodeName s h = some r.name := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  obtain ⟨raw, hit, rfl⟩ := engineWorld_decl_some table present
  obtain ⟨r, mem, den⟩ := rows.sound h raw hit safe.1 safe.2
  exact ⟨r, mem, queryDecodeName_of (rows.envRows.names h raw hit ▸ den.name)⟩

private theorem queryHeadMem {P : Model.Pred} {sp : Model.Name} {e : Metalean.Expr P.ζ 0 0}
    (head : P.ρ.head sp List.nil = some e) : sp ∈ P.rows.map (·.name) := by
  apply (P.denotes.dom sp).mp
  cases h : P.ρ.coord sp with
  | none => simp [Model.Roles.head, h] at head
  | some _ => exact ⟨_, rfl⟩

private theorem querySpellingLookup {s : parse.Input} (keys : NameKeysOK s.env)
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) {h : U32} (den : DenotesName s h nm) :
    nameGet s.env (toStr (nm.toStringWithSep "." false)) = .ok (some h) := by
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  obtain ⟨q, cell, bytes⟩ := denotes_display keys.tables den plain nonempty
  have text : q = toStr (nm.toStringWithSep "." false) := by
    apply Slice.ext
    exact List.map_injective_iff.mpr (fun a b hab => UScalar.eq_of_val_eq hab) (bytes.trans (querySpellingBytes fixed).symm)
  exact text ▸ keys.spelling nm fixed h q den cell

private theorem querySafeSpelling {s : parse.Input} {k : Model.K} {g : RepGhost} {en : nbe.Engine}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) (mem : nm ∈ (Model.logical k.entries).map (·.name)) :
    ∃ h d, (queryGen s keys).resolve nm = some h ∧ (engineWorld en).decl h = some d ∧ d.Safe ∧
      keepOfCone (Model.logical k.entries) (queryDecodeName s) h = true := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  obtain ⟨r, inCone, rfl⟩ := List.mem_map.mp mem
  obtain ⟨_, safe⟩ := List.mem_filter.mp inCone
  obtain ⟨h, raw, hit, den⟩ := rows.complete r inCone
  have named : DenotesName s h r.name := rows.envRows.names h raw hit ▸ den.name
  have hs : r.unsafeFlag = false ∧ r.partialFlag = false := by
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using safe
  refine ⟨h, declInfo raw, queryResolve_eq fixed (querySpellingLookup keys fixed named), ?_,
    ⟨den.unsafeEq.trans hs.1, den.partialEq.trans hs.2⟩, keepOfCone_eq_true_iff.mpr ⟨r, inCone, queryDecodeName_of named⟩⟩
  rw [engineWorld_decl_rows table, hit]
  rfl

private theorem queryReservedSound {s : parse.Input} {en : nbe.Engine} {rows : U32 → Option env.Decl}
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (ctx : en.context = liveContext mask) (envEq : en.env = s.env)
    (envOK : EnvOK en.t en.env en.context rows) {sp : Model.Name}
    (reserved : toStr (sp.toStringWithSep "." false) ∈ reservedTexts)
    {h : U32} {d : Layered.Nbe.DeclInfo}
    (resolved : queryResolve s.env sp = some h) (declared : (engineWorld en).decl h = some d) : d.Safe := by
  obtain ⟨_, lookup⟩ := queryResolve_some resolved
  obtain ⟨raw, present, rfl⟩ := engineWorld_decl_some envOK.table declared
  have named := envOK.reservedNamed _ h reserved (by
    rw [ctx, envEq, resolve_live_get _ _ _ (by simp [liveContext, synthetic.Context.LIVE]), lookup]
    simp only [bind_ok])
  exact envOK.reservedSafe h raw _ present named reserved

private theorem queryConeRow {s : parse.Input} {k : Model.K} {g : RepGhost} {en : nbe.Engine}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (grow : ArenasExtend s { s with t := en.t }) {h : U32} {r : Model.Row}
    (mem : r ∈ Model.logical k.entries) (dec : queryDecodeName s h = some r.name) :
    ∃ d, (engineWorld en).decl h = some d ∧ PhysRowCoupled (nodesOfWorld (engineWorld en))
      (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) d r := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  obtain ⟨j, raw, present, denotes⟩ := rows.complete r mem
  have denJ : DenotesName s j r.name := rows.envRows.names j raw present ▸ denotes.name
  have same := DenotesName.inj keys denJ (queryDecodeName_denotes dec)
  subst j
  refine ⟨declInfo raw, ?_, ?_⟩
  · rw [engineWorld_decl_rows table, present]
    rfl
  · exact queryRowCoupled (s := { s with t := en.t }) (en := en) rfl (denotes.mono grow)

private theorem queryLevelParams {ps : List Lean.Name} {u : Model.ULevel} {lv : Level ps.length}
    (read : Model.ULevel.Denotes ps u lv) : u.ParamsIn ps := by
  induction read with
  | zero => trivial
  | param i => exact List.getElem_mem i.isLt
  | succ _ ih => exact ih
  | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

private theorem queryReadLevels {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {R : HeadRuleSet ζ}
    {ρ : Model.Roles E pre} {ps : List Lean.Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Model.Term} {e : Expr ζ ps.length n} (read : Model.Reads E R ρ ps hnd Ξ φ t e) : t.LevelsIn ps := by
  induction read with
  | bound _ | free _ | natLit _ | strLit _ | byteArrayLit _ => trivial
  | sort hl => exact queryLevelParams hl
  | const hls hhead =>
    clear hhead
    intro l mem
    induction hls with
    | nil => cases mem
    | cons h _ ih =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact queryLevelParams h
      · exact ih mem
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | proj _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem queryRowLevels {P : Model.Pred} {r : Model.Row} (row : r ∈ P.rows) :
    r.type.LevelsIn r.params ∧
      (∀ v hs, r.kind = .definition v hs → v.LevelsIn r.params) ∧
      (∀ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind →
        ∀ rl ∈ rules, rl.rhs.LevelsIn r.params) := by
  obtain ⟨_, _, _, _, _, ty, _, _, _, defn, _, _, recur, _⟩ := P.denotes.reads r row
  refine ⟨queryReadLevels ty, ?_, ?_⟩
  · intro v hs kind
    obtain ⟨hu, hp⟩ := P.denotes.safe r row
    obtain ⟨_, read, _⟩ := defn v hs kind hu hp
    exact queryReadLevels read
  · intro np ni nm nmin rules k ind kind rule mem
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, reads⟩ := recur np ni nm nmin rules k ind kind
    obtain ⟨_, _, _, _, read, _⟩ := reads rule mem
    exact queryReadLevels read

private theorem queryNatBelow {s : parse.Input} {e : U32} {t : Model.Term}
    (den : DenotesTerm s e t) (nat : TermHasNatTree t) :
    ∃ leaf k, NodeBelow (termCell s.t.scope) e leaf ∧ termCell s.t.scope leaf.val = some (.Nat k) := by
  induction den with
  | natLit cell => exact ⟨_, _, .root, cell⟩
  | bound _ | free _ | sort _ _ | const _ _ _ | strLit _ | byteArrayLit _ => exact nat.elim
  | app cell _ _ ih1 ih2 | lam cell _ _ ih1 ih2 | pi cell _ _ ih1 ih2 =>
    rcases nat with h | h
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih1 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih2 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
  | letE cell _ _ _ ih1 ih2 ih3 =>
    rcases nat with h | h | h
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih1 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih2 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih3 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
  | proj cell _ _ ih =>
    obtain ⟨leaf, k, below, atLeaf⟩ := ih nat
    exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩

private theorem queryRowNatSpelled {s : parse.Input} {rows : U32 → Option env.Decl}
    {h : U32} {raw : env.Decl} {r : Model.Row}
    (table : EnvRows s.env rows) (closed : DeclsClosed s.t s.env)
    (present : rows h = some raw) (den : DenotesRow s raw r) (hasNat : RowHasNatTree r)
    {sp : Model.Name} (member : sp ∈ natLitNames) : Spelled s.env sp := by
  have support {e : U32} {t : Model.Term} (root : e ∈ declRoots raw)
      (td : DenotesTerm s e t) (nat : TermHasNatTree t) : Spelled s.env sp := by
    obtain ⟨leaf, k, below, hit⟩ := queryNatBelow td nat
    exact closed.nat h raw ((table.map h).trans (congrArg Result.ok present)) e root leaf k below hit sp member
  rcases hasNat with ty | kind
  · exact support (by simp [declRoots]) den.type ty
  · have kindDen := den.kind
    generalize hk : raw.kind = tag at kindDen
    cases tag <;> cases modelKind : r.kind <;>
      simp only [DenotesKind, modelKind] at kindDen kind
    case Definition.definition =>
      exact support (by simp [declRoots, hk]) kindDen.1 kind
    case Recursor.recursor =>
      obtain ⟨rule, mem, hasNat⟩ := kind
      have rules := kindDen.2.2.2.2.1
      obtain ⟨rawRule, rawMember, ruleDen⟩ := List.Forall₂.mem_right rules _ mem
      exact support (by
        simp only [declRoots, hk, List.mem_cons, List.mem_map]
        exact .inr ⟨rawRule, rawMember, rfl⟩) ruleDen.2.2 hasNat

private theorem queryWorldCoupled {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g)
    (envEq : en.env = s.env) {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (ctx : en.context = liveContext mask)
    (envOK : EnvOK en.t en.env en.context g.rows)
    (closed : DeclsClosed en.t s.env)
    (known : KnownResolutions s.env synthetic.Context.LIVE (engineWorld en).known)
    (grow : ArenasExtend s { s with t := en.t })
    (pred : P.rows = Model.logical k.entries) :
    PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) := by
  let W := engineWorld en
  let C := Model.logical k.entries
  let gen := queryGen s keys
  have knownEq : Layered.Nbe.GenKnownMatch W gen := queryGen_known keys known
  have spells {sp : Model.Name} {h : U32} (hr : gen.resolve sp = some h) : queryDecodeName s h = some sp := by
    obtain ⟨fixed, lookup⟩ := queryResolve_some hr
    exact queryDecodeName_of (querySpellingDenotes keys fixed lookup)
  have coneName {sp : Model.Name} {h : U32} {d : Layered.Nbe.DeclInfo}
      (hr : gen.resolve sp = some h) (hd : W.decl h = some d) (safe : d.Safe) :
      ∃ r ∈ C, r.name = sp := by
    obtain ⟨r, mem, dec⟩ := querySafeRowInCone rows envEq hd safe
    exact ⟨r, mem, Option.some.inj (dec.symm.trans (spells hr))⟩
  have headMem {sp : Model.Name} {e : Expr P.ζ 0 0}
      (read : P.ρ.head sp List.nil = some e) : sp ∈ C.map (·.name) := by
    rw [show C = Model.logical k.entries from rfl, ← pred]
    exact queryHeadMem read
  have resolved {sp : Model.Name} (fixed : sp ∈ fixedSpellings) (mem : sp ∈ C.map (·.name)) :
      ∃ h d, gen.resolve sp = some h ∧ W.decl h = some d ∧ d.Safe := by
    obtain ⟨h, d, hr, hd, safe, _⟩ := querySafeSpelling (en := en) keys rows envEq fixed mem
    exact ⟨h, d, hr, hd, safe⟩
  have reserved {sp : Model.Name} {h : U32} {d : Layered.Nbe.DeclInfo}
      (res : toStr (sp.toStringWithSep "." false) ∈ reservedTexts)
      (hr : gen.resolve sp = some h) (hd : W.decl h = some d) : d.Safe :=
    queryReservedSound ctx envEq envOK res hr hd
  refine
    { decodeInj := fun a b nm ha hb =>
        DenotesName.inj keys (queryDecodeName_denotes ha) (queryDecodeName_denotes hb)
      coneSafe := fun r mem => P.denotes.safe r (pred.symm ▸ mem)
      coneRow := fun h r mem dec => queryConeRow keys rows envEq grow mem dec
      coneNoFree := fun _ _ _ _ _ hit => queryRowsNoFree envOK hit
      knownMatch := knownEq
      spellingsDecode := fun _ _ _ hr => spells hr
      spellingsInCone := fun _ _ _ _ _ hr hd safe => coneName hr hd safe
      levelsAgree := fun _ _ => queryLevelsAgree
      knownReservedSafe := knownReservedSafe knownEq (fun _ res _ _ hr hd => reserved res hr hd)
      natCtorsResolved := ?_
      boolCtorsResolved := ?_
      coneLevelsScoped := fun r mem => queryRowLevels (P := P) (pred.symm ▸ mem)
      natLitInCone := ?_
      strLitInCone := ?_
      byteLitInCone := ?_ }
  · intro _ _ hr hd safe
    obtain ⟨r, mem, spelling⟩ := coneName hr hd safe
    have inPred : `Nat ∈ P.rows.map (·.name) := pred.symm ▸ List.mem_map.mpr ⟨r, mem, spelling⟩
    obtain ⟨_, _, _, _, zero, succ, _, _⟩ := P.denotes.reserved.nat inPred
    exact ⟨resolved (by decide) (headMem zero), resolved (by decide) (headMem succ)⟩
  · intro _ _ hr hd safe
    obtain ⟨r, mem, spelling⟩ := coneName hr hd safe
    have inPred : `Bool ∈ P.rows.map (·.name) := pred.symm ▸ List.mem_map.mpr ⟨r, mem, spelling⟩
    obtain ⟨_, _, _, _, tru, fals, _, _⟩ := P.denotes.reserved.bool inPred
    exact ⟨resolved (by decide) (headMem tru), resolved (by decide) (headMem fals)⟩
  · rintro ⟨r, mem, nat⟩ sp member
    have rows := QuerySafeRows.of_arenasExtend grow rows.envRows rows
    obtain ⟨h, raw, present, den⟩ := rows.complete r mem
    obtain ⟨i, lit, lookup, named, installed⟩ := queryRowNatSpelled rows.envRows closed present den nat member
    have fixed : sp ∈ fixedSpellings := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide
    have res : toStr (sp.toStringWithSep "." false) ∈ reservedTexts := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · change toStr "Nat" ∈ reservedTexts
        simp [reservedTexts]
      · change toStr "Nat.zero" ∈ reservedTexts
        simp [reservedTexts]
      · change toStr "Nat.succ" ∈ reservedTexts
        simp [reservedTexts]
    have hr : gen.resolve sp = some i := queryResolve_eq fixed lookup
    have row : g.rows i = some lit := Result.ok_injective ((rows.envRows.map i).symm.trans installed)
    have hd : W.decl i = some (declInfo lit) := by
      rw [engineWorld_decl_rows envOK.table, row]
      rfl
    have safe := reserved res hr hd
    obtain ⟨r', mem', dec⟩ := querySafeRowInCone rows envEq hd safe
    exact ⟨i, declInfo lit, hr, hd, safe, keepOfCone_eq_true_iff.mpr ⟨r', mem', dec⟩⟩

  · rintro text ⟨r, mem, contains⟩ sp head
    have coord := row_stringCoord (P := P) (pred.symm ▸ mem) contains sp head
    have inCone : sp ∈ C.map (·.name) := by
      simpa only [C, ← pred] using (P.denotes.dom sp).mp coord
    have fixed := (strLit_mem_fixedSpellings (stringLiteralHeads_mem_strLit head)).1
    exact querySafeSpelling (en := en) keys rows envEq fixed inCone

  · rintro text ⟨r, mem, contains⟩ sp head
    have coord := row_bytesCoord (P := P) (pred.symm ▸ mem) contains sp head
    have inCone : sp ∈ C.map (·.name) := by
      simpa only [C, ← pred] using (P.denotes.dom sp).mp coord
    have fixed := (byteLit_mem_fixedSpellings (byteLiteralHeads_mem_byteLit head)).1
    exact querySafeSpelling (en := en) keys rows envEq fixed inCone

private theorem queryPassCoupled_of_rows {s : parse.Input} {k : Model.K} {g : RepGhost}
    {kn : nbe.Known} {t : term.Terms} {st : nbe.Store} {en : nbe.Engine} {P : Model.Pred}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = Result.ok kn)
    (initial : QueryState g.rows s.env kn t st)
    (toPass : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    (envEq : en.env = s.env) {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (ctx : en.context = liveContext mask) (known : en.known = kn)
    (store : StoreOK en.t.u.levels en.t.scope)
    (nodes : TermArenasExtend t.scope en.t.scope) (levels : ArenaExtends t.u.levels en.t.u.levels)
    (pred : P.rows = Model.logical k.entries) :
    ArenasExtend s { s with t := en.t } ∧
      EnvOK en.t en.env en.context g.rows ∧
      PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) := by
  have envOK : EnvOK en.t en.env en.context g.rows := by
    rw [envEq, ctx]
    have grown := initial.env.grow nodes initial.store.terms.levelsWF store.terms.levelsWF levels
    exact { grown with reservedNamed := grown.reservedNamed }
  have resolve : KnownResolutions s.env synthetic.Context.LIVE (engineWorld en).known := by
    change KnownResolutions s.env synthetic.Context.LIVE en.known
    rw [known]
    exact knownResolutions_of_live_known hkn
  have ext := queryTermsGrow store0 store (toPass.1.trans nodes) (toPass.2.trans levels)
  exact ⟨ext, envOK, queryWorldCoupled keys rows envEq ctx envOK
    (initial.closed.grow initial.env nodes) resolve ext pred⟩

private theorem stringTypeSchema_restrict {W : Layered.Nbe.World} {keep : U32 → Bool} {e : U32}
    (safeKept : ∀ n d, W.decl n = some d → d.Safe → keep n = true)
    (schema : W.StringTypeSchema e) : (restrictWorld W keep).StringTypeSchema e := by
  have safe (n : U32) (d : Layered.Nbe.DeclInfo) (P : Prop) :
      ((restrictWorld W keep).decl n = some d ∧ d.Safe ∧ P) ↔
        (W.decl n = some d ∧ d.Safe ∧ P) := by
    constructor
    · rintro ⟨hit, rest⟩
      cases h : keep n <;> simp only [restrictWorld, h, Bool.false_eq_true, ↓reduceIte] at hit
      · cases hit
      exact ⟨hit, rest⟩
    · rintro ⟨hit, hs, rest⟩
      exact ⟨by simp [restrictWorld, safeKept n d hit hs, hit], hs, rest⟩
  simp only [Layered.Nbe.World.StringTypeSchema, Layered.Nbe.World.ByteArrayTypeSchema, Layered.Nbe.World.SchemaStructure, safe]
  exact schema

private theorem queryAgreement_unmask {W : Layered.Nbe.World} {g : Layered.Nbe.GenContextC}
    {L : Layered.Nbe.LogicalWorld} {K : U32 → Prop} {keep : U32 → Bool}
    (agree : Layered.Nbe.WorldAgreesC (restrictWorld W keep) g K L)
    (safeKept : ∀ n d, W.decl n = some d → d.Safe → keep n = true)
    (keptResolves : ∀ n, keep n = true → ∃ occ, L.B.resolve n = some occ) :
    Layered.Nbe.WorldAgreesC W g K L := by

  let Wm := restrictWorld W keep
  have knownMatch : Layered.Nbe.GenKnownMatch W g := by
    rcases agree.knownMatch with ⟨a, b, c, d, e, f, h, i, j, k, l, m, n, o, p, q, r, u, v, w⟩
    exact ⟨a, b, c, d, e, f, h, i, j, k, l, m, n, o, p, q, r, u, v, w⟩
  have keptRead {n : U32} {d : Layered.Nbe.DeclInfo} (read : W.decl n = some d)
      (safe : d.Safe) : Wm.decl n = some d := by
    simp [Wm, restrictWorld, safeKept n d read safe, read]
  have readUnmasked {n : U32} {d : Layered.Nbe.DeclInfo} (read : Wm.decl n = some d) :
      W.decl n = some d := by
    simpa [Wm, restrictWorld, show keep n = true from by
      cases h : keep n <;> simp [Wm, restrictWorld, h] at read ⊢] using read
  have resolvedDecl {n : U32} {d : Layered.Nbe.DeclInfo} {occ : Leap.EndStatement.Occurrence}
      (read : W.decl n = some d) (res : L.B.resolve n = some occ) : Wm.decl n = some d := by
    obtain ⟨d', named, _⟩ := agree.resolveSafe n occ res
    rw [readUnmasked named] at read
    cases Option.some.inj read
    exact named
  have sameClass {n : U32} {occ : Leap.EndStatement.Occurrence} (res : L.B.resolve n = some occ) :
      Wm.cls n = W.cls n := by
    obtain ⟨d, read, _⟩ := agree.resolveSafe n occ res
    unfold Layered.Nbe.World.cls
    rw [read, readUnmasked read]
  have nativeResult {op : native.Op} {x y : Nat} {r : Layered.Nbe.CVal}
      (returned : Layered.Nbe.NativeResult W op x y r) : Layered.Nbe.NativeResult Wm op x y r := by
    have boolResult {k : Option U32}
        (h : ∃ b, W.ReservedSafe k b ∧ W.Named b List.nil r) :
        ∃ b, Wm.ReservedSafe k b ∧ Wm.Named b List.nil r := by
      obtain ⟨b, ⟨resolved, d, read, safe⟩, c, fits, result⟩ := h
      have η : Wm.cls b = W.cls b := by
        unfold Layered.Nbe.World.cls
        rw [keptRead read safe, read]
      exact ⟨b, ⟨resolved, d, keptRead read safe, safe⟩, c,
        by simpa only [Layered.Nbe.World.ClassFits, η] using fits, result⟩
    cases op <;> simp only [Layered.Nbe.NativeResult] at returned ⊢
    all_goals first
      | exact returned
      | (split at returned <;> rename_i condition <;>
          simpa only [condition, Bool.false_eq_true, ↓reduceIte, show Wm.known = W.known from rfl]
            using boolResult returned)
  refine
    { declSound := fun n d occ read res => agree.declSound n d occ (resolvedDecl read res) res
      resolveSafe := fun n occ res => by
        obtain ⟨d, read, safe⟩ := agree.resolveSafe n occ res
        exact ⟨d, readUnmasked read, safe⟩
      resolvesSafeFoot := fun n d _ read safe => keptResolves n (safeKept n d read safe)
      spellingsAgree := ?_
      knownMatch := knownMatch
      nodesAgree := agree.nodesAgree
      nodesAgreeInv := agree.nodesAgreeInv
      ctorCoordKind := fun n d occ {_} η s c read res coord =>
        agree.ctorCoordKind n d occ η s c (resolvedDecl read res) res coord
      srcLevelsAgree := agree.srcLevelsAgree
      levelsAgree := agree.levelsAgree
      reservedBuiltins := ⟨fun n d hr hd hs => agree.reservedBuiltins.1 n d hr (keptRead hd hs) hs,
        fun n d hr hd hs => agree.reservedBuiltins.2.1 n d hr (keptRead hd hs) hs,
        fun n d hr hd hs => agree.reservedBuiltins.2.2.1 n d hr (keptRead hd hs) hs,
        fun n d hr hd hs => agree.reservedBuiltins.2.2.2 n d hr (keptRead hd hs) hs⟩
      nativeSound := ?_
      byteOpSound := ?_
      strProjSound := ?_
      propProjMotiveOK := agree.propProjMotiveOK }
  · intro sp fixed
    have h := agree.spellingsAgree sp fixed
    cases hr : g.resolve sp with
    | none => simpa only [hr] using h
    | some n =>
      cases hd : W.decl n with
      | none => simpa [hr, restrictWorld, hd] using h
      | some d =>
        by_cases safe : d.Safe
        · have hm : (restrictWorld W keep).decl n = some d := keptRead hd safe
          simpa only [hr, hd, hm] using h
        · cases hk : keep n
          · simpa [hr, hd, restrictWorld, hk, show ¬ (d.unsafe_ = false ∧ d.partial_ = false) from safe] using h
          · simpa [hr, hd, restrictWorld, hk] using h
  · intro n op x y r occ rc cls nop auth result res coord
    exact agree.nativeSound n op x y r occ rc
      ⟨(sameClass res).trans cls.1, cls.2⟩
      nop auth (nativeResult result) res coord
  · constructor
    · intro n bs occ rc cls op auth res coord
      exact agree.byteOpSound.1 n bs occ rc
        ⟨(sameClass res).trans cls.1, cls.2⟩ op auth res coord
    · intro n bs i occ rc cls op auth res coord
      exact agree.byteOpSound.2 n bs i occ rc
        ⟨(sameClass res).trans cls.1, cls.2⟩ op auth res coord
  · intro e s n ol occ ι η ss c hi dec levels params lt cell known schema slot auth
    exact agree.strProjSound e s n ol occ η ss c hi dec levels params lt cell known
      (stringTypeSchema_restrict safeKept schema) slot auth

private theorem queryAgree {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {ps : List U32} {nd : ps.Nodup}
    (phys : QuerySafeRows s k g) (envEq : en.env = s.env) {gen : Layered.Nbe.GenContextC}
    (coupled : PhysWorldCoupled (engineWorld en) gen (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (nativeVerified : ConeNativeVerified P .id (engineWorld en) gen (queryDecodeName s)
      (Model.logical k.entries) coupled) :
    Layered.Nbe.WorldAgreesC (engineWorld en) gen (fun _ => True)
      (predLogicalWorld P .id (engineWorld en) gen (queryDecodeName s) (Model.logical k.entries)
        coupled.decodeInj ps nd false false) := by
  apply queryAgreement_unmask (query_worldAgreesC_of_pred pred coupled (Model.rowRefsClosed_of_pred P pred inv.rows)
    nativeVerified)
  · intro h d hit safe
    exact keepOfCone_eq_true_iff.mpr (querySafeRowInCone phys envEq hit safe)
  · intro h kept
    refine ⟨handleOcc h, ?_⟩
    change (if keepOfCone (Model.logical k.entries) (queryDecodeName s) h = true
      then some (handleOcc h) else none) = some (handleOcc h)
    simp only [kept, ↓reduceIte]

private theorem queryCoordInCone {k : Model.K} {P : Model.Pred}
    (pred : P.rows = Model.logical k.entries) {nm : Model.Name}
    (coord : ∃ rc, P.ρ.coord nm = some rc) : ∃ r ∈ Model.logical k.entries, r.name = nm :=
  List.mem_map.mp (pred ▸ (P.denotes.dom nm).mp coord)

private theorem queryReadsMentions {k : Model.K} {P : Model.Pred}
    (pred : P.rows = Model.logical k.entries) {ps : List Model.Name} {nd : ps.Nodup}
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ ps.length n m} {t : Model.Term} {x : Expr P.ζ ps.length n}
    (read : Model.Reads P.E .all P.ρ ps nd Ξ (fun _ => none) t x) :
    ∀ nm ∈ t.mentions, ∃ r ∈ Model.logical k.entries, r.name = nm :=
  fun nm mem => queryCoordInCone pred (Model.reads_mentions_in_dom read nm mem)

private theorem queryRowReserved {k : Model.K} (inv : Model.Inv k) {r : Model.Row}
    (mem : r ∈ Model.logical k.entries) : ∃ rows, Model.ReservedOK rows r := by
  obtain ⟨entry, entryMem, rowMem⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp entryMem
  exact Model.rowsOf_reservedOK (inv.rows i entry atEntry) r rowMem

private theorem queryNatOfZero {k : Model.K} {P : Model.Pred} (inv : Model.Inv k)
    (pred : P.rows = Model.logical k.entries) (zero : `Nat.zero ∈ P.rows.map (·.name)) :
    `Nat ∈ P.rows.map (·.name) := by
  have closed := Model.rowRefsClosed_of_pred P pred inv.rows
  obtain ⟨r, mem, named⟩ := List.mem_map.mp zero
  have inCone : r ∈ Model.logical k.entries := pred ▸ mem
  obtain ⟨before, schema⟩ := queryRowReserved inv inCone
  have shape : r.kind = .ctor `Nat 0 0 := by
    simp [Model.ReservedOK, named] at schema
    exact schema.2.2.2.1
  obtain ⟨parent, parentMem, nameEq⟩ := closed r inCone `Nat (by simp [Model.Row.refs, shape, Model.Kind.refs])
  exact List.mem_map.mpr ⟨parent, pred.symm ▸ parentMem, nameEq⟩

private theorem queryLitNZero {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Model.Roles E pre} {ℓ : Nat} :
    ∀ {k : Nat} {e : Expr ζ ℓ 0}, ρ.litN k = some e → ∃ rc, ρ.coord `Nat.zero = some rc
  | 0, e, read => by
    simp only [Model.Roles.litN, Model.Roles.head, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨rc, coord, _⟩ := read
    exact ⟨rc, coord⟩
  | k + 1, e, read => by
    simp only [Model.Roles.litN, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨succ, _, prev, readPrev, _⟩ := read
    exact queryLitNZero readPrev

private theorem queryReadsNatZero {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {R : HeadRuleSet ζ}
    {ρ : Model.Roles E pre} {ps : List Lean.Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Model.Term} {e : Expr ζ ps.length n} (read : Model.Reads E R ρ ps hnd Ξ φ t e) :
    TermHasNatTree t → ∃ rc, ρ.coord `Nat.zero = some rc := by
  induction read with
  | bound _ | free _ | sort _ | const _ _ | strLit _ | byteArrayLit _ => exact False.elim
  | natLit read => intro _; exact queryLitNZero read
  | app _ _ f a | lam _ _ f a | pi _ _ f a => intro h; exact h.elim f a
  | letE _ _ _ t v b => intro h; exact h.elim t (fun h => h.elim v b)
  | proj _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem queryReadsToDAG {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (read : Model.Reads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t (params.length_eq ▸ x)) :
    ExprDenotes P.E .all (predBindingTable P .id (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x := by
  refine reads_to_exprDenotes (hndN := nd) hc
    params Ξ tree (queryReadsMentions pred read) (queryReadLevels read) ?_ ?_ ?_ ?_
  · intro nativeLiteral nm member
    have natMem := queryNatOfZero inv pred ((P.denotes.dom _).mp (queryReadsNatZero read nativeLiteral))
    obtain ⟨_, _, _, nat, zero, succ, _, _⟩ := P.denotes.reserved.nat natMem
    have all : ∀ sp ∈ natLitNames, sp ∈ P.rows.map (·.name) := by
      intro sp mem
      change sp ∈ [`Nat, `Nat.zero, `Nat.succ] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact queryHeadMem nat
      · exact queryHeadMem zero
      · exact queryHeadMem succ
    have fixed : nm ∈ fixedSpellings := by
      change nm ∈ [`Nat, `Nat.zero, `Nat.succ] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide
    exact querySafeSpelling keys rows envEq fixed (pred ▸ all nm member)
  · intro str contains nm member
    have inCone := (P.denotes.dom nm).mp (reads_stringCoord read contains nm member)
    have fixed := (strLit_mem_fixedSpellings (stringLiteralHeads_mem_strLit member)).1
    exact querySafeSpelling keys rows envEq fixed (pred ▸ inCone)
  · intro bs contains nm member
    have inCone := (P.denotes.dom nm).mp (reads_bytesCoord read contains nm member)
    have fixed := (byteLit_mem_fixedSpellings (byteLiteralHeads_mem_byteLit member)).1
    exact querySafeSpelling keys rows envEq fixed (pred ▸ inCone)
  · simpa only [Model.Term.rename_id] using read

private theorem queryReadWithProj {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (read : Model.Reads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t (params.length_eq ▸ x)) :
    let B := predBindingTable P .id (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) hc.decodeInj
    ExprDenotes P.E .all B (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x ∧
    Layered.Nbe.ExprProjTeleOK P.E B (nodesOfWorld (engineWorld en)) e x := by
  refine ⟨queryReadsToDAG keys rows envEq hc pred inv params tree read, ?_⟩
  apply (exprProjTeleOK_iff_projTeleOK hc
    tree (queryReadsMentions pred read)).2
  rw [Model.Term.rename_id]
  have transfer {a b : Nat} (h : a = b) {z : Expr P.ζ a n}
      (pr : Model.ProjTeleOK P.E P.ρ t (h ▸ z)) : Model.ProjTeleOK P.E P.ρ t z := by
    subst b
    exact pr
  exact transfer params.length_eq read.projTeleOK

private theorem queryTypingCast {ζ : Sigs} {E : Env ζ} {a b n m : Nat} (h : a = b)
    {Ξ : Leap.EndStatement.LocalContext ζ a n m} {x : Expr ζ a n} {T : Expr ζ a m}
    (typing : E[Ξ.toCtx] ⊢ x.subst Ξ.letSubst : T) :
    E[(h ▸ Ξ).toCtx] ⊢ (h ▸ x).subst (h ▸ Ξ).letSubst : (h ▸ T) := by
  subst b
  exact typing

private theorem querySubstNil {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) :
    e.subst (LocalContext.nil : Leap.EndStatement.LocalContext ζ ℓ 0 0).letSubst = e := by
  have eq : (LocalContext.nil : Leap.EndStatement.LocalContext ζ ℓ 0 0).letSubst = Subst.id := funext fun v => v.elim0
  rw [eq, Expr.subst_id]

private theorem queryDAGToReads {s : parse.Input} {k : Model.K}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup} {gen : Layered.Nbe.GenContextC}
    (hc : PhysWorldCoupled (engineWorld en) gen (queryDecodeName s) (Model.logical k.entries))
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (read : ExprDenotes P.E .all (predBindingTable P .id gen (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x) :
    Model.Reads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t (params.length_eq ▸ x) := by
  simpa only [Model.Term.rename_id] using exprDenotes_to_reads (P := P) (ν := .id) (hndN := nd) hc
    params Ξ tree read

private theorem queryDefeqCast {ζ : Sigs} {E : Env ζ} {a b n m : Nat} (h : a = b)
    {Ξ : Leap.EndStatement.LocalContext ζ a n m} {x y : Expr ζ a n} {T : Expr ζ a m}
    (eq : E[Ξ.toCtx] ⊢ x.subst Ξ.letSubst ≡ y.subst Ξ.letSubst : T) :
    E[(h ▸ Ξ).toCtx] ⊢ (h ▸ x).subst (h ▸ Ξ).letSubst ≡ (h ▸ y).subst (h ▸ Ξ).letSubst : (h ▸ T) := by
  subst b
  exact eq

private theorem queryTypedToModel {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n} {T : Expr P.ζ psH.length m}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (typed : TypedRead P.E .all (predBindingTable P .id (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x T) :
    Model.TypedReads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t
      (params.length_eq ▸ x) (params.length_eq ▸ T) := by
  refine ⟨queryDAGToReads (nd := nd) hc params tree typed.1, queryTypingCast params.length_eq typed.2.1, ?_⟩
  intro y read
  let eq := params.length_eq
  have hy : Model.Reads P.E .all P.ρ ps nd (eq ▸ Ξ) (fun _ => none) t (eq ▸ (eq.symm ▸ y)) := by
    rwa [expr_cast_cancel eq y]
  have dag := queryReadsToDAG (ndH := ndH) keys rows envEq hc pred inv params tree hy
  have converted := queryDefeqCast eq (typed.2.2 _ dag)
  rw [expr_cast_cancel eq y] at converted
  exact converted

private def QueryBinderTree (nodes : Nat → Option expr_ast.Node)
    (levels : Nat → Option level_ast.Univ) (nameOf : U32 → Option Model.Name) :
    (U32 ⊕ (U32 × U32)) → (Model.Term ⊕ (Model.Term × Model.Term)) → Prop
  | .inl raw, .inl model => PhysTermTree nodes levels nameOf raw model
  | .inr (ty, value), .inr (modelTy, modelValue) =>
    PhysTermTree nodes levels nameOf ty modelTy ∧ PhysTermTree nodes levels nameOf value modelValue
  | _, _ => False

private theorem queryPeelBinders {nodes : Nat → Option expr_ast.Node}
    {levels : Nat → Option level_ast.Univ} {nameOf : U32 → Option Model.Name} :
    ∀ (n : Nat) {root : U32} {t rest : Model.Term} {bs : List (Model.Term ⊕ (Model.Term × Model.Term))},
      PhysTermTree nodes levels nameOf root t →
      Model.peelBinders n t = some (bs, rest) →
      ∃ rawBs rawRest, peelWrittenBinders nodes n root = some (rawBs, rawRest) ∧
        List.Forall₂ (QueryBinderTree nodes levels nameOf) rawBs bs ∧
        PhysTermTree nodes levels nameOf rawRest rest
  | 0, root, t, rest, bs, tree, peel => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
    exact ⟨List.nil, root, rfl, .nil, tree⟩
  | n + 1, root, t, rest, bs, tree, peel => by
    cases tree <;> simp only [Model.peelBinders, Option.map_eq_some_iff] at peel <;> try contradiction
    case lam dom body cell =>
      rename_i d b td tb
      obtain ⟨⟨tail, tailBody⟩, step, eq⟩ := peel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨rawBs, rawRest, physPeel, denBs, denBody⟩ := queryPeelBinders n body step
      refine ⟨.inl d :: rawBs, rawRest, ?_, ?_, denBody⟩
      · rw [peelWrittenBinders, cell]
        dsimp only
        rw [physPeel]
        rfl
      · exact .cons dom denBs
    case letE ty value body cell =>
      rename_i rt rv rb mt mv mb
      obtain ⟨⟨tail, tailBody⟩, step, eq⟩ := peel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨rawBs, rawRest, physPeel, denBs, denBody⟩ := queryPeelBinders n body step
      refine ⟨.inr (rt, rv) :: rawBs, rawRest, ?_, ?_, denBody⟩
      · rw [peelWrittenBinders, cell]
        dsimp only
        rw [physPeel]
        rfl
      · exact .cons ⟨ty, value⟩ denBs

private theorem queryForall₂Snoc {α β : Type} {R : α → β → Prop} {y : β} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs (ys ++ [y]) →
      ∃ (xs₀ : List α) (x : α), xs = xs₀ ++ [x] ∧ List.Forall₂ R xs₀ ys ∧ R x y
  | xs, [], rel => by
    change List.Forall₂ R xs ([y]) at rel
    cases rel with
    | cons h ht => cases ht; exact ⟨[], _, rfl, .nil, h⟩
  | xs, a :: ys, rel => by
    change List.Forall₂ R xs (a :: (ys ++ [y])) at rel
    cases rel with
    | cons h ht =>
      obtain ⟨xs₀, x, rfl, rel, last⟩ := queryForall₂Snoc ht
      exact ⟨_ :: xs₀, x, rfl, .cons h rel, last⟩

private theorem queryTeleCastVar {ζ : Sigs} {a b n m : Nat} (h : a = b)
    (Ξ : Leap.EndStatement.LocalContext ζ a n m) (A : Expr ζ a n) :
    (h ▸ Ξ.snocVar A : Leap.EndStatement.LocalContext ζ b (n + 1) (m + 1)) = (h ▸ Ξ).snocVar (h ▸ A) := by
  subst b
  rfl

private theorem queryTeleCastCancel {ζ : Sigs} {a b n m : Nat} (h : a = b) (Ξ : Leap.EndStatement.LocalContext ζ b n m) :
    (h ▸ (h.symm ▸ Ξ : Leap.EndStatement.LocalContext ζ a n m) : Leap.EndStatement.LocalContext ζ b n m) = Ξ := by
  subst b
  rfl

private theorem queryTeleCastLet {ζ : Sigs} {a b n m : Nat} (h : a = b)
    (Ξ : Leap.EndStatement.LocalContext ζ a n m) (A v : Expr ζ a n) :
    (h ▸ Ξ.snocLet A v : Leap.EndStatement.LocalContext ζ b (n + 1) m) = (h ▸ Ξ).snocLet (h ▸ A) (h ▸ v) := by
  subst b
  rfl

private theorem queryPeelToDAG {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {bs : List (Model.Term ⊕ (Model.Term × Model.Term))} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ ps.length n m}
    (read : Model.PeelTeleReads P ps nd bs Ξ)
    {raw : List (U32 ⊕ (U32 × U32))}
    (rel : List.Forall₂ (QueryBinderTree (nodesOfWorld (engineWorld en))
      (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s)) raw bs) :
    PeelTeleReads (predLogicalWorld P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj psH ndH false false) raw (params.length_eq.symm ▸ Ξ) := by
  let eq := params.length_eq
  induction read generalizing raw with
  | nil =>
    cases rel
    rw [tele_nil_cast]
    exact .nil
  | snocVar _ ty ih =>
    obtain ⟨raw₀, top, rfl, pre, tree⟩ := queryForall₂Snoc rel
    cases top with
    | inr _ => exact False.elim tree
    | inl t =>
      rw [queryTeleCastVar]
      have converted := queryReadWithProj (ndH := ndH) keys rows envEq hc pred inv params tree
        (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
      exact .snocVar (ih pre) converted.1 converted.2
  | snocLet _ ty val ih =>
    obtain ⟨raw₀, top, rfl, pre, tree⟩ := queryForall₂Snoc rel
    cases top with
    | inl _ => exact False.elim tree
    | inr tv =>
      obtain ⟨t, v⟩ := tv
      rw [queryTeleCastLet]
      have d := queryReadWithProj (ndH := ndH) keys rows envEq hc pred inv params tree.1
        (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
      have w := queryReadWithProj (ndH := ndH) keys rows envEq hc pred inv params tree.2
        (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
      exact .snocLet (ih pre) d.1 d.2 w.1 w.2

private theorem queryTeleWF {ζ : Sigs} {E : Env ζ} {a b n m : Nat} (h : a = b)
    {Ξ : Leap.EndStatement.LocalContext ζ a n m} (wf : Model.LocalTeleWF E Ξ) : LocalContextWF E (h ▸ Ξ) := by
  subst b
  induction wf with
  | nil => exact .nil
  | snocVar _ ty ih =>
    obtain ⟨u, hu⟩ := ty
    exact .snocVar ih hu
  | snocLet _ ty val ih =>
    obtain ⟨u, hu⟩ := ty
    exact .snocLet ih hu val

private theorem queryPeelResult {nodes : Nat → Option expr_ast.Node}
    {levels : Nat → Option level_ast.Univ} {nameOf : U32 → Option Model.Name} (lam : Bool) :
    ∀ (n : Nat) {root : U32} {t : Model.Term} {bs : List U32} {rest : U32},
      PhysTermTree nodes levels nameOf root t →
      (if lam then peelWrittenLams nodes else peelWrittenPis nodes) n root = some (bs, rest) →
      ∃ modelBs modelRest,
        (if lam then Model.peelLams else Model.peelPis) n t = some (modelBs, modelRest) ∧
        List.Forall₂ (PhysTermTree nodes levels nameOf) bs modelBs ∧
        PhysTermTree nodes levels nameOf rest modelRest
  | 0, root, t, bs, rest, tree, peel => by
    cases lam <;> simp only [Bool.false_eq_true, ↓reduceIte, peelWrittenLams, peelWrittenPis] at peel
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
      exact ⟨List.nil, t, rfl, .nil, tree⟩
  | n + 1, root, t, bs, rest, tree, peel => by
    cases lam <;> cases tree <;>
      rename_i cell <;>
      simp only [Bool.false_eq_true, ↓reduceIte, peelWrittenLams, peelWrittenPis, cell, Option.map_eq_some_iff] at peel <;>
      try contradiction
    all_goals
      rename_i rawDom rawBody modelDom modelBody domTree bodyTree
      obtain ⟨⟨tail, tailBody⟩, step, eq⟩ := peel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have sub := by
        first
        | exact queryPeelResult false n (by assumption) step
        | exact queryPeelResult true n (by assumption) step
      obtain ⟨modelBs, modelRest, modelPeel, denBs, denBody⟩ := sub
      exact ⟨modelDom :: modelBs, modelRest, by simp_all only [Bool.false_eq_true, ↓reduceIte, Model.peelLams, Model.peelPis, Option.map_some],
        .cons domTree denBs, denBody⟩

private theorem queryForall₂SnocLeft {α β : Type} {R : α → β → Prop} {x : α}
    {xs : List α} {ys : List β} (rel : List.Forall₂ R (xs ++ [x]) ys) :
    ∃ (ys₀ : List β) (y : β), ys = ys₀ ++ [y] ∧ List.Forall₂ R xs ys₀ ∧ R x y := by
  obtain ⟨ys₀, y, eq, pre, last⟩ := queryForall₂Snoc rel.flip
  exact ⟨ys₀, y, eq, pre.flip, last⟩

private theorem querySortCast {ζ : Sigs} {a b n : Nat} (h : a = b) (u : Level a) :
    (h ▸ (Expr.sort u : Expr ζ a n) : Expr ζ b n) = .sort (h ▸ u) := by
  subst b
  rfl

private theorem queryReturnedDomainsToModel {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {A : CapturedArenas} (nodesEq : A.nodes = nodesOfWorld (engineWorld en))
    (levelsEq : A.levels = srcLevelsOfWorld (engineWorld en))
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m} {handles : List U32} {ts : List Model.Term}
    (domains : ReturnedDomainsMatch P.E (predBindingTable P .id (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) A psH ndH Ξ handles)
    (rel : List.Forall₂ (PhysTermTree (nodesOfWorld (engineWorld en))
      (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s)) handles ts) :
    Model.ReturnedDomainsMatch P ps nd (params.length_eq ▸ Ξ) ts := by
  let eq := params.length_eq
  induction domains generalizing ts with
  | nil =>
    cases rel
    rw [tele_nil_cast]
    exact .nil
  | snocVar _ typed same ih =>
    obtain ⟨ts₀, t, rfl, pre, tree⟩ := queryForall₂SnocLeft rel
    rw [queryTeleCastVar]
    rw [TypedRead, nodesEq, levelsEq] at typed
    have read := queryTypedToModel (nd := nd) keys rows envEq hc pred inv params tree typed
    have converted := queryDefeqCast eq same
    rw [querySortCast] at read converted
    exact .snocVar (ih pre) read converted
  | snocLet _ typed same ih =>
    obtain ⟨ts₀, t, rfl, pre, tree⟩ := queryForall₂SnocLeft rel
    rw [queryTeleCastLet]
    rw [TypedRead, nodesEq, levelsEq] at typed
    have read := queryTypedToModel (nd := nd) keys rows envEq hc pred inv params tree typed
    have converted := queryDefeqCast eq same
    rw [querySortCast] at read converted
    exact .snocLet (ih pre) read converted

private theorem queryGuardNoFree {s : scope_backend.Storage} {L : verified_arena.Arena level_ast.Univ}
    {e : U32} {raw : RawTerm} (store : TermStoreOK L s)
    (guard : scope_backend.Storage.has_free_at s e = .ok false)
    (read : RawTermDenotes (termCell s) e raw) : raw.freeBound = 0 := by
  unfold scope_backend.Storage.has_free_at at guard
  simp only [lift, bind_ok] at guard
  obtain ⟨p, readP, noFree⟩ := bind_eq_ok guard
  have cell := store.store.packed.arenaCell_of_packed_uncached readP
  rw [cast_usize_val] at cell
  simp only [scope_backend.PackedNode.has_free, lift, bind_ok] at noFree
  change Result.ok (inlineFree p != 0#u8) = Result.ok false at noFree
  have zero : inlineFree p = 0#u8 := by simpa using Result.ok_injective noFree
  have inline : inlineFree p < scope_backend.FREE_SAT := by rw [zero, free_sat_val]; decide
  rw [← (store.cells e p raw cell read).freeInline inline, zero]
  rfl

private theorem queryPeeledNoFrees {nodes : Nat → Option expr_ast.Node} :
    ∀ (n : Nat) {e body : U32} {bs : List (U32 ⊕ (U32 × U32))},
      peelWrittenBinders nodes n e = some (bs, body) →
      ∀ i, CTermFrees (fun u => nodes u.val) body i → CTermFrees (fun u => nodes u.val) e i
  | 0, e, body, bs, peel, i, free => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
    exact free
  | n + 1, e, body, bs, peel, i, free => by
    simp only [peelWrittenBinders] at peel
    split at peel <;> try contradiction
    · rename_i cell
      obtain ⟨⟨tail, root⟩, step, eq⟩ := Option.map_eq_some_iff.mp peel
      obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact .lamBody cell (queryPeeledNoFrees n step i free)
    · rename_i cell
      obtain ⟨⟨tail, root⟩, step, eq⟩ := Option.map_eq_some_iff.mp peel
      obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact .letBody cell (queryPeeledNoFrees n step i free)

private theorem querySubstCast {ζ : Sigs} {a b n m : Nat} (h : a = b)
    (Ξ : Leap.EndStatement.LocalContext ζ a n m) (x : Expr ζ a n) :
    (h ▸ x.subst Ξ.letSubst : Expr ζ b m) = (h ▸ x).subst (h ▸ Ξ).letSubst := by
  subst b
  rfl

private theorem queryAgreementNoNative {P : Model.Pred} {W : Layered.Nbe.World} {gen : GenContextC}
    {decodeName : U32 → Option Model.Name} {es : List Model.Entry}
    (hc : PhysWorldCoupled W gen decodeName (Model.logical es))
    (pred : P.rows = Model.logical es) (closed : ConeRefsClosed (Model.logical es))
    (safe : ∀ n d, W.decl n = some d → d.Safe → keepOfCone (Model.logical es) decodeName n = true) :
    WorldAgreesC { W with authorized := fun _ => False } gen (fun _ => True)
      (predLogicalWorld P .id W gen decodeName (Model.logical es) hc.decodeInj List.nil List.nodup_nil false false) := by
  let W₀ : Layered.Nbe.World := { W with authorized := fun _ => False }
  have coupled : PhysWorldCoupled W₀ gen decodeName (Model.logical es) := by
    obtain ⟨a, b, d, e, f, g, h, i, j, l, m, n, o, p, q⟩ := hc
    rcases f with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20⟩
    exact ⟨a, b, d, e, ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
      f18, f19, f20⟩, g, h, i, j, l, m, n, o, p, q⟩
  apply queryAgreement_unmask (query_worldAgreesC_of_pred pred coupled closed (by
    rintro ⟨n, auth⟩
    exact auth.elim)) safe
  intro h keep
  refine ⟨handleOcc h, ?_⟩
  change (if keepOfCone (Model.logical es) decodeName h = true then some (handleOcc h) else none) = some (handleOcc h)
  simp only [keep, ↓reduceIte]

private theorem queryViewNameCell {en : nbe.Engine} (n : U32) (s : Str) :
    nbe.View.name (engineView en) n = .ok s ↔ arenaCell en.env.names n.val = some s := by
  unfold nbe.View.name env.Environment.impl.names
  simp only [engineView, bind_ok, lift, alloc.sync.Arc.deref]
  constructor
  · intro h
    obtain ⟨nm, read, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simpa only [cast_usize_val] using arenaCell_of_index read
  · intro h
    have read := Terms.arena_index_of_cell (i := UScalar.cast .Usize n) (by rwa [cast_usize_val])
    change (do
      let a ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record
        en.env.names (UScalar.cast .Usize n)
      Result.ok a) = Result.ok s
    rw [read, bind_ok]

private theorem queryNatFreeEq {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (table : EnvRows en.env rows) :
    natFreeWorld en.t en.env en.known = { engineWorld en with authorized := fun _ => False } := by
  have decl (n : U32) (d : env.Decl) : env.Environment.get en.env n = Result.ok (.Ok d) ↔
      nbe.View.decl (engineView en) n = Result.ok (some d) :=
    (env_get_rows table n d).trans (view_decl_rows table n d).symm
  unfold natFreeWorld engineWorld
  congr 1
  · funext n
    dsimp only
    split <;> rename_i left <;> split <;> rename_i right
    · have eq := Result.ok_injective (((decl n _).mp left.choose_spec).symm.trans right.choose_spec)
      exact congrArg (fun d => some (declInfo d)) (Option.some.inj eq)
    · exact (right ⟨_, (decl n _).mp left.choose_spec⟩).elim
    · exact (left ⟨_, (decl n _).mpr right.choose_spec⟩).elim
    · rfl
  · funext n
    dsimp only
    split <;> rename_i left <;> split <;> rename_i right
    · obtain ⟨sl, readl, opl⟩ := left.choose_spec
      obtain ⟨sr, readr, opr⟩ := right.choose_spec
      have eq := Result.ok_injective (((queryViewNameCell n _).mpr readl).symm.trans readr)
      cases eq
      exact congrArg some (Option.some.inj (Result.ok_injective (opl.symm.trans opr)))
    · obtain ⟨s, read, spell⟩ := left.choose_spec
      exact (right ⟨_, s, (queryViewNameCell n _).mpr read, spell⟩).elim
    · obtain ⟨s, read, spell⟩ := right.choose_spec
      exact (left ⟨_, s, (queryViewNameCell n _).mp read, spell⟩).elim
    · rfl

private theorem queryHeadAt {P : Model.Pred} {W : Layered.Nbe.World} {gen : GenContextC}
    {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W gen decodeName C) {sp : Model.Name}
    (fixed : sp ∈ fixedSpellings) (fixedModel : sp ∈ Model.fixedNames)
    {h : U32} {d : DeclInfo} (resolve : gen.resolve sp = some h)
    (decl : W.decl h = some d) (safe : d.Safe) {x : Expr P.ζ 0 0}
    (head : P.ρ.head sp List.nil = some x) :
    DenotesHead (predLogicalWorld P .id W gen decodeName C hc.decodeInj List.nil List.nodup_nil false false) h 0 x := by
  obtain ⟨r, mem, named⟩ := hc.spellingsInCone sp fixed fixedModel h d resolve decl safe
  have dec : decodeName h = some r.name := named ▸ hc.spellingsDecode sp fixed h resolve
  have keep := keepOfCone_eq_true_iff.mpr ⟨r, mem, dec⟩
  have hLit := (predBindingTable_litC_eq (P := P) (ν := .id) hc fixed fixedModel resolve decl safe List.nil).trans head
  let B := predBindingTable P .id gen decodeName C hc.decodeInj
  have hr : B.resolve h = some (handleOcc h) := by simp [B, predBindingTable, keep]
  have hs : B.support sp = some (handleOcc h) := by simp [B, predBindingTable, resolve, keep]
  change litC P.E B sp List.nil = some x at hLit
  unfold litC at hLit
  rw [hs] at hLit
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hLit
  obtain ⟨rc, coord, reading⟩ := hLit
  exact ⟨handleOcc h, rc, hr, coord, reading⟩

private theorem queryPeano {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (natMem : `Nat ∈ P.rows.map (·.name)) :
    let L := predLogicalWorld P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj List.nil List.nodup_nil false false
    ∃ Pe : Peano P.E, (∀ j, litN P.E L.B j = some (Pe.lit j)) ∧
      (∀ h, en.known.nat = some h → DenotesHead L h 0 Pe.nat) ∧
      (∀ h, en.known.nat_zero = some h → DenotesHead L h 0 Pe.zero) ∧
      (∀ h, en.known.nat_succ = some h → DenotesHead L h 0 Pe.succ) := by
  obtain ⟨N, Z, S, nat, zero, succ, zeroTy, succTy⟩ := P.denotes.reserved.nat natMem
  obtain ⟨hNat, dNat, rNat, dN, safeN, _⟩ := querySafeSpelling keys rows envEq (by decide : `Nat ∈ fixedSpellings)
    (pred ▸ natMem)
  obtain ⟨hZero, dZero, rZero, dZ, safeZ, _⟩ := querySafeSpelling keys rows envEq
    (by decide : `Nat.zero ∈ fixedSpellings) (pred ▸ queryHeadMem zero)
  obtain ⟨hSucc, dSucc, rSucc, dS, safeS, _⟩ := querySafeSpelling keys rows envEq
    (by decide : `Nat.succ ∈ fixedSpellings) (pred ▸ queryHeadMem succ)
  let Pe : Peano P.E := ⟨N, Z, S, peano_of_typing P.wf zeroTy succTy⟩
  refine ⟨Pe, ?_, ?_, ?_, ?_⟩
  · intro j
    have eq : Nat.rec Z (fun _ acc => .app S acc) j = Pe.lit j := by
      induction j with
      | zero => rfl
      | succ j ih => exact congrArg (Expr.app S) ih
    have read := predBindingTable_litN_eq (P := P) (ν := .id) hc rZero dZ safeZ rSucc dS safeS zero succ j
    exact read.trans (congrArg some eq)
  · intro h eq
    have same := Option.some.inj (eq.symm.trans (hc.knownMatch.nat.trans rNat))
    exact same ▸ queryHeadAt hc (by decide) (by decide) rNat dN safeN nat
  · intro h eq
    have same := Option.some.inj (eq.symm.trans (hc.knownMatch.nat_zero.trans rZero))
    exact same ▸ queryHeadAt hc (by decide) (by decide) rZero dZ safeZ zero
  · intro h eq
    have same := Option.some.inj (eq.symm.trans (hc.knownMatch.nat_succ.trans rSucc))
    exact same ▸ queryHeadAt hc (by decide) (by decide) rSucc dS safeS succ

private theorem queryBooleanSlots {ev : env.Environment} {kn : nbe.Known} {b ff tt : U32}
    (map : DeclsMapAgree ev) (run : native.boolean ev kn = .ok (some (b, ff, tt))) :
    kn.bool_false = some ff ∧ kn.bool_true = some tt ∧
      ∃ (d : env.Decl) (np nf : Usize), env.Environment.get ev tt = .ok (.Ok d) ∧
        d.kind = .Constructor b np nf := by
  unfold native.boolean at run
  cases hF : kn.bool_false with
  | none => rw [hF] at run; cases Result.ok_injective run
  | some f =>
    cases hT : kn.bool_true with
    | none => rw [hF, hT] at run; cases Result.ok_injective run
    | some t =>
      rw [hF, hT] at run
      peel run as ⟨ds, dsRead⟩
      peel run as ⟨ot, lookupT⟩
      cases ot with
      | none => cases Result.ok_injective run
      | some d =>
        simp only [alloc.sync.Arc.deref] at run
        split at run
        · rename_i parent np nf kind
          peel run as ⟨ds', dsRead'⟩
          peel run as ⟨of_, lookupF⟩
          cases of_ with
          | none => cases Result.ok_injective run
          | some fDecl =>
            simp only at run
            split at run
            · rename_i other np' nf' kind'
              by_cases eq : (parent != other) = true
              · rw [ite_eq_left eq] at run; cases Result.ok_injective run
              · rw [ite_eq_right eq] at run
                obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj (Result.ok_injective run)
                refine ⟨rfl, rfl, d, np, nf, (map _ _).mp ?_, kind⟩
                rw [dsRead, bind_ok]
                exact lookupT
            · cases Result.ok_injective run
        · cases Result.ok_injective run

private theorem queryBoolOfCtor {k : Model.K} {P : Model.Pred} (inv : Model.Inv k)
    (pred : P.rows = Model.logical k.entries) {nm : Model.Name}
    (ctor : nm = `Bool.true ∨ nm = `Bool.false) (mem : nm ∈ P.rows.map (·.name)) :
    `Bool ∈ P.rows.map (·.name) := by
  have closed := Model.rowRefsClosed_of_pred P pred inv.rows
  obtain ⟨r, mem, named⟩ := List.mem_map.mp mem
  have inCone : r ∈ Model.logical k.entries := pred ▸ mem
  obtain ⟨before, schema⟩ := queryRowReserved inv inCone
  have shape : r.kind = .ctor `Bool 0 0 := by
    rcases ctor with rfl | rfl <;> simp [Model.ReservedOK, named] at schema
    all_goals exact schema.2.2.2.1
  obtain ⟨parent, parentMem, nameEq⟩ := closed r inCone `Bool (by simp [Model.Row.refs, shape, Model.Kind.refs])
  exact List.mem_map.mpr ⟨parent, pred.symm ▸ parentMem, nameEq⟩

private theorem queryBoolCtor {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {rowsKeys : NameKeysOK s.env} (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s rowsKeys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k) {sp : Model.Name}
    (which : sp = `Bool.true ∨ sp = `Bool.false) {h : U32} {d : DeclInfo}
    (resolved : (queryGen s rowsKeys).resolve sp = some h) (read : (engineWorld en).decl h = some d) (safe : d.Safe) :
    `Bool ∈ P.rows.map (·.name) ∧
      ∃ parent np nf, d.kind = .Constructor parent np nf ∧ queryDecodeName s parent = some `Bool := by
  have fixed : sp ∈ fixedSpellings := by rcases which with rfl | rfl <;> decide
  obtain ⟨r, mem, dec⟩ := querySafeRowInCone rows envEq read safe
  have head : r.name = sp := Option.some.inj (dec.symm.trans (hc.spellingsDecode sp fixed h resolved))
  have spMem : sp ∈ P.rows.map (·.name) := List.mem_map.mpr ⟨r, pred.symm ▸ mem, head⟩
  have boolMem := queryBoolOfCtor inv pred which spMem
  obtain ⟨before, schema⟩ := queryRowReserved inv mem
  have shape : r.kind = .ctor `Bool 0 0 := by
    rcases which with rfl | rfl <;> simp [Model.ReservedOK, head] at schema
    all_goals exact schema.2.2.2.1
  obtain ⟨d', read', phys⟩ := hc.coneRow h r mem dec
  rw [read] at read'
  cases read'
  obtain ⟨parent, np, nf, kind, parentDec, _, _⟩ := phys.kindCtorRev `Bool 0 0 shape
  exact ⟨boolMem, parent, np, nf, kind, parentDec⟩

private theorem queryBools {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g)
    (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k) :
    let L := predLogicalWorld P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj List.nil List.nodup_nil false false
    let Wm := restrictWorld (engineWorld en) (keepOfCone (Model.logical k.entries) (queryDecodeName s))
    ∃ Bl : Option (Bools P.E),
      (∀ h, Wm.ReservedSafe en.known.bool_true h →
        ∃ B, Bl = some B ∧ DenotesHead L h 0 B.tt) ∧
      (∀ h, Wm.ReservedSafe en.known.bool_false h →
        ∃ B, Bl = some B ∧ DenotesHead L h 0 B.ff) ∧
      (∀ b ff tt, native.boolean en.env en.known = .ok (some (b, ff, tt)) →
        ∃ B, Bl = some B ∧ DenotesHead L b 0 B.bool ∧ DenotesHead L ff 0 B.ff ∧ DenotesHead L tt 0 B.tt) := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  have witness {b ff tt : U32} (run : native.boolean en.env en.known = .ok (some (b, ff, tt))) :
      `Bool ∈ P.rows.map (·.name) ∧ queryDecodeName s b = some `Bool ∧
        en.known.bool_false = some ff ∧ en.known.bool_true = some tt := by
    obtain ⟨eqF, eqT, d, np, nf, get, kind⟩ := queryBooleanSlots (declsMapAgree_of_envRows table) run
    have read : (engineWorld en).decl tt = some (declInfo d) := by
      rw [engineWorld_decl_rows table, (env_get_rows table _ _).mp get]
      rfl
    obtain ⟨mem, parent, np', nf', shape, dec⟩ := queryBoolCtor rows envEq hc pred inv (.inl rfl)
      (hc.knownMatch.bool_true.symm.trans eqT) read (hc.knownReservedSafe.2.2.2.1 tt _ eqT read)
    change d.kind = .Constructor parent np' nf' at shape
    rw [kind] at shape
    cases shape
    exact ⟨mem, dec, eqF, eqT⟩
  by_cases mem : `Bool ∈ P.rows.map (·.name)
  · obtain ⟨B, T, F, hb, ht, hf, _, _⟩ := P.denotes.reserved.bool mem
    let bools : Bools P.E := ⟨B, F, T⟩
    obtain ⟨b, db, rb, readB, safeB, _⟩ := querySafeSpelling keys rows envEq (by decide : `Bool ∈ fixedSpellings) (pred ▸ mem)
    obtain ⟨tt, dtt, rt, readT, safeT, _⟩ := querySafeSpelling keys rows envEq (by decide : `Bool.true ∈ fixedSpellings) (pred ▸ queryHeadMem ht)
    obtain ⟨ff, dff, rf, readF, safeF, _⟩ := querySafeSpelling keys rows envEq (by decide : `Bool.false ∈ fixedSpellings) (pred ▸ queryHeadMem hf)
    have ttDen := queryHeadAt hc (by decide) (by decide) rt readT safeT ht
    have ffDen := queryHeadAt hc (by decide) (by decide) rf readF safeF hf
    have bDen := queryHeadAt hc (by decide) (by decide) rb readB safeB hb
    have trueAt {h : U32} (hk : en.known.bool_true = some h) : h = tt :=
      Option.some.inj (hk.symm.trans (hc.knownMatch.bool_true.trans rt))
    have falseAt {h : U32} (hk : en.known.bool_false = some h) : h = ff :=
      Option.some.inj (hk.symm.trans (hc.knownMatch.bool_false.trans rf))
    refine ⟨some bools, ?_, ?_, ?_⟩
    · intro h safe
      have eq := trueAt safe.1
      subst h
      exact ⟨bools, rfl, ttDen⟩
    · intro h safe
      have eq := falseAt safe.1
      subst h
      exact ⟨bools, rfl, ffDen⟩
    · intro b' ff' tt' run
      obtain ⟨_, decode, ht', hf'⟩ := witness run
      have eq := hc.decodeInj b' b `Bool decode (hc.spellingsDecode _ (by decide) _ rb)
      subst b'
      rw [falseAt ht', trueAt hf']
      exact ⟨bools, rfl, bDen, ffDen, ttDen⟩
  · refine ⟨none, ?_, ?_, ?_⟩
    · rintro h ⟨resolved, d, read, safe⟩
      exact (mem (queryBoolCtor rows envEq hc pred inv (.inl rfl)
        (hc.knownMatch.bool_true.symm.trans resolved) (restrict_decl_some read).2 safe).1).elim
    · rintro h ⟨resolved, d, read, safe⟩
      exact (mem (queryBoolCtor rows envEq hc pred inv (.inr rfl)
        (hc.knownMatch.bool_false.symm.trans resolved) (restrict_decl_some read).2 safe).1).elim
    · intro _ _ _ run
      exact (mem (witness run).1).elim

private theorem queryConeNative {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (ctx : en.context = liveContext mask) (known : nbe.Known.new en.env en.context = .ok en.known)
    (store : StoreOK en.t.u.levels en.t.scope) (levels : LevelArenaWF en.t.u.levels) (inst : InstOK en.t)
    (envOK : EnvOK en.t en.env en.context g.rows)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (spell : ∀ n op, (engineWorld en).natOp n = some op →
      NativeMatch en.t en.env en.context n → opOfSpelling en.env n op) :
    ConeNativeVerified P .id (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) hc := by
  let W := engineWorld en
  let world := natFreeWorld en.t en.env en.known
  let gen := queryGen s keys
  let C := Model.logical k.entries
  let L := predLogicalWorld P .id W gen (queryDecodeName s) C hc.decodeInj List.nil List.nodup_nil false false
  let N := { L with srcLevels := arenaCell en.t.u.levels }
  have keepSafe : ∀ n d, W.decl n = some d → d.Safe → keepOfCone C (queryDecodeName s) n = true :=
    fun _ _ h safe => keepOfCone_eq_true_iff.mpr (querySafeRowInCone rows envEq h safe)
  have noNative := queryAgreementNoNative hc pred (Model.rowRefsClosed_of_pred P pred inv.rows) keepSafe
  rw [← queryNatFreeEq envOK.table] at noNative
  have agrees : WorldAgreesC world gen (fun _ => True) (withTerms N en.t) :=
    queryAgreeWithCells (L := L) (nodes := termCell en.t.scope) (src := arenaCell en.t.u.levels) noNative
      (fun e => (nodesOfWorld_u32 W e).symm)
      (fun i nd read => by
        change nodesOfWorld W i = some nd at read
        unfold nodesOfWorld at read
        split at read
        · rename_i hi
          change termCell en.t.scope (⟨BitVec.ofNat 32 i⟩ : U32).val = some nd at read
          have bound : i < 4294967296 := hi
          rwa [show (⟨BitVec.ofNat 32 i⟩ : U32).val = i from by
            simp [UScalar.val, Nat.mod_eq_of_lt bound]] at read
        · contradiction)
      (fun u => (srcLevelsOfWorld_u32 W u).symm)
  have liveKnown : nbe.Known.new en.env synthetic.Context.LIVE = .ok en.known := by rw [ctx] at known; exact known
  have kres : KnownResolutions en.env en.context en.known := by
    rw [ctx]
    exact knownResolutions_of_live_known (inp := { s with env := en.env }) liveKnown
  have vf : VerifyPhysOK en.t en.env en.context en.known :=
    ⟨store, levels, inst, ⟨g.rows, envOK⟩, envEq ▸ keys.tables.2.1.base, kres, declsMapAgree_of_envRows envOK.table⟩
  rintro ⟨witness, auth⟩
  obtain ⟨z, resolve⟩ := auth.natZero
  have zKnown : en.known.nat_zero = some z :=
    Result.ok_injective ((kres 1 (toStr "Nat.zero") en.known.nat_zero rfl rfl).symm.trans resolve)
  have natSafe := auth.natReservedOK envOK kres.knownOK
  obtain ⟨_, d, read, safe⟩ := natSafe.1 z zKnown
  have zeroMem := hc.spellingsInCone `Nat.zero (by decide) (by decide) z d (hc.knownMatch.nat_zero.symm.trans zKnown) read safe
  obtain ⟨r, hr, hname⟩ := zeroMem
  have natMem := queryNatOfZero inv pred (List.mem_map.mpr ⟨r, pred.symm ▸ hr, hname⟩)
  obtain ⟨Pe, literals, natHead, zeroHead, succHead⟩ := queryPeano keys rows envEq hc pred natMem
  obtain ⟨Bl, trueHead, falseHead, boolHeads⟩ := queryBools keys rows envEq hc pred inv
  have hsubW : Layered.Check.WorldSubClosed
      (Layered.Check.maskWorld world (fun _ => false)) world (fun _ => false) := by
    rw [Layered.Check.maskWorld_false]
    have hEng := Layered.Check.worldSubClosed_engine envOK
    have hEq : world = { engineWorld en with authorized := fun _ => False } :=
      queryNatFreeEq envOK.table
    exact {
      node_eq := rfl
      srcLevel_eq := rfl
      level_eq := rfl
      known_eq := rfl
      natOp_eq := rfl
      byteOp_eq := rfl
      authorized_clean := fun _ _ => Iff.rfl
      decl_clean := fun _ _ => rfl
      decl_new := fun _ h => by cases h
      row_closed := fun _ _ _ _ _ => rfl
      decl_ty_clean := fun m dm hdm => by
        rw [hEq] at hdm ⊢
        exact hEng.decl_ty_clean m dm hdm
      decl_def_clean := fun m dm val hints hdm hsf hkd => by
        rw [hEq] at hdm ⊢
        exact hEng.decl_def_clean m dm val hints hdm hsf hkd
      decl_rec_clean := fun m dm np ni nm nmin rules k ind rl hdm hkd hmem => by
        rw [hEq] at hdm ⊢
        exact hEng.decl_rec_clean m dm np ni nm nmin rules k ind rl hdm hkd hmem }
  have keyInj : ∀ sp ∈ strLitNames, ∀ m₁ m₂,
      NameKeyDenotes (arenaCell en.env.name_keys) m₁ sp → gen.resolve sp = some m₂ → m₁ = m₂ := by
    intro sp hsp m₁ m₂ hden hres
    rw [envEq] at hden
    exact hc.decodeInj m₁ m₂ sp (queryDecodeName_of hden)
      (hc.spellingsDecode sp (Layered.Session.strLit_fixed sp hsp) m₂ hres)
  have readings : LiteralWorld en.t en.env en.context en.known en.known
      (fun _ => false) gen (fun _ => True) N Pe Bl := by
    refine ⟨vf, known, .refl _, rfl, rfl, rfl, hsubW, Layered.Check.knownClean_none _,
      (by rw [Layered.Check.maskWorld_false]; exact agrees), ?_, ?_⟩
    · intro na ze su hn hz hs
      rw [Layered.Check.maskWorld_false]
      exact ⟨.ofKey trivial, .ofKey trivial, .ofKey trivial, natHead na hn, zeroHead ze hz, succHead su hs, literals⟩
    · intro b ff tt run
      obtain ⟨B, eq, hb, hf, ht⟩ := boolHeads b ff tt run
      rw [Layered.Check.maskWorld_false]
      exact ⟨B, eq, .ofKey trivial, .ofKey trivial, .ofKey trivial, hb, hf, ht⟩

  refine ⟨Pe, Bl, literals, ?_, ?_, ?_, ?_⟩
  · intro j safe
    obtain ⟨B, eq, o, coord, res, rc, den⟩ := trueHead j safe
    exact ⟨B, o, coord, eq, res, rc, den⟩
  · intro j safe
    obtain ⟨B, eq, o, coord, res, rc, den⟩ := falseHead j safe
    exact ⟨B, o, coord, eq, res, rc, den⟩
  · intro n op occ rc cls opRead auth res co
    obtain ⟨d, read, arity, safe⟩ := auth.queryRow
    have hrow : g.rows n = some d := Result.ok_injective ((envOK.table.map n).symm.trans read)
    have readW : W.decl n = some (declInfo d) := by
      rw [engineWorld_decl_rows envOK.table, hrow]
      rfl
    have readN : world.decl n = some (declInfo d) := by
      dsimp only [world]
      rw [queryNatFreeEq envOK.table]
      exact readW
    obtain ⟨coord, nd, ty, u, coordRead, rd, proj, typed, head, rest⟩ := agrees.declSound n _ occ readN res
    have eq : rc = coord := Option.some.inj (co.symm.trans coordRead)
    subst rc
    obtain ⟨hOp, hden, htype⟩ := head (ℓ := 0) List.nil (by simp [declInfo, arity])
    have atHead : DenotesHead N n 0 hOp := ⟨occ, coord, res, co, hden⟩
    refine ⟨hOp, hden, nativeMatch_verifiedClosed (S_drop := fun _ => false) (L := N) (P := Pe) (Bl := Bl)
      auth vf known keyInj rfl rfl rfl hsubW readings.clean rfl readings.agree
      (spell n op opRead auth) (.ofKey trivial) ?_ atHead readings.peano readings.bools⟩
    intro d' read'
    rw [Layered.Check.maskWorld_false, readN] at read'
    cases read'
    exact safe
  · constructor
    · apply readings.byteSound (W := restrictWorld W (keepOfCone C (queryDecodeName s))) keyInj
      intro n size occ _ op auth _
      have tables : NameTablesOK en.env := envEq.symm ▸ keys.tables
      refine ⟨auth, ?_, rfl, .ofKey trivial, ?_⟩
      · cases size <;> exact byteOp_spelling tables op
      · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
          fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · apply readings.stringSound (W := restrictWorld W (keepOfCone C (queryDecodeName s))) keyInj
      · rw [queryNatFreeEq envOK.table]
        exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => (restrict_decl_some h).2, rfl,
          fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
      · intro ol slot auth
        have decoded := hc.spellingsDecode `String.ofList (by decide) ol
          (hc.knownMatch.string_of_list.symm.trans slot)
        refine ⟨auth, stringOfList_spelling (envEq.symm ▸ queryDecodeName_denotes decoded), .ofKey trivial, ?_⟩
        exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
          fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private def queryOpSuffix : native.Op → String
  | .Add => "add"
  | .Sub => "sub"
  | .Mul => "mul"
  | .Pow => "pow"
  | .Div => "div"
  | .Mod => "mod"
  | .Gcd => "gcd"
  | .Beq => "beq"
  | .Ble => "ble"
  | .Land => "land"
  | .Lor => "lor"
  | .Xor => "xor"
  | .ShiftLeft => "shiftLeft"
  | .ShiftRight => "shiftRight"

private theorem queryOpPrefix {s : Slice U8}
    (run : core.slice.Slice.starts_with core.cmp.PartialEqU8 s
      (Array.to_slice (Array.make 4#usize ([78#u8, 97#u8, 116#u8, 46#u8]))) = .ok true) :
    s.val.take 4 = [78#u8, 97#u8, 116#u8, 46#u8] := by
  simp only [core.slice.Slice.starts_with, to_slice_make_val, List.length_cons, List.length_nil] at run
  generalize hs : s.val = data at run ⊢
  match data with
  | a :: b :: c :: d :: rest =>
    simp [List.allM, pure] at run
    aesop
  | [] | [_] | [_, _] | [_, _, _] => simp at run

private theorem queryOpPrinted (op : native.Op) : (toStr ("Nat." ++ queryOpSuffix op)).val =
    [78#u8, 97#u8, 116#u8, 46#u8] ++ (toStr (queryOpSuffix op)).val := by
  have short : (queryOpSuffix op).length ≤ 990 := by cases op <;> decide
  have full : ("Nat." ++ queryOpSuffix op).length ≤ 1000 := by
    rw [String.length_append]
    change 4 + (queryOpSuffix op).length ≤ 1000
    omega
  rw [toStr_eq _ (lit_fits _ full), toStr_eq _ (lit_fits _ (by omega))]
  simp only [toStrOfLe, Slice.from_val, String.toByteArray_append, byteArray_toList,
    ByteArray.toList_data_append, List.map_append]
  rfl

private theorem queryOpRecognize {text : Str} {op : native.Op} (call : native.Op.of text = .ok (some op)) :
    text = toStr ("Nat." ++ queryOpSuffix op) := by
  unfold native.Op.of at call
  peel call as ⟨bytes, getBytes⟩
  peel call as ⟨started, starts⟩
  by_cases pre : started = true
  · rw [ite_eq_left pre] at call
    peel call as ⟨i, len⟩
    peel call as ⟨tail, slice⟩
    have take := queryOpPrefix (pre ▸ starts)
    have bytesEq : bytes = text := by
      simpa only [core.str.Str.as_bytes] using (Result.ok_injective getBytes).symm
    have dropBytes : tail.val = text.val.drop 4 := by
      have iEq : i = 4#usize := by
        have litLen : core.str.Str.len (toStr "Nat.") = .ok 4#usize := by
          apply congrArg Result.ok
          apply UScalar.eq_of_val_eq
          have bytes := toStr_ascii (s := "Nat.") (lit_fits _ (by decide)) (by simp)
          simpa [Slice.len] using congrArg List.length bytes
        exact Result.ok_injective (len.symm.trans litLen)
      subst i
      change (do
        let res ← StdModel.strGet { start := 4#usize, «end» := text.len } text
        match res with | none => Result.fail .panic | some sub => Result.ok sub) = Result.ok tail at slice
      unfold StdModel.strGet at slice
      split at slice <;> simp only [bind_ok] at slice
      · cases Result.ok_injective slice
        simp [Slice.len, Slice.from_val]
      · simp at slice
    simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at call
    have finish {found : native.Op} (ret : Result.ok (some found) = Result.ok (some op))
        (eq : tail = toStr (queryOpSuffix found)) : text = toStr ("Nat." ++ queryOpSuffix op) := by
      cases Option.some.inj (Result.ok_injective ret)
      apply Slice.ext
      have orig := List.take_append_drop 4 text.val
      rw [← bytesEq] at orig dropBytes
      rw [take, ← dropBytes, eq] at orig
      exact (congrArg Slice.val bytesEq).symm.trans (orig.symm.trans (queryOpPrinted _).symm)
    by_cases same : tail = toStr "add"
    · exact finish (found := .Add) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "sub"
    · exact finish (found := .Sub) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "mul"
    · exact finish (found := .Mul) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "pow"
    · exact finish (found := .Pow) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "div"
    · exact finish (found := .Div) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "mod"
    · exact finish (found := .Mod) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "gcd"
    · exact finish (found := .Gcd) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "beq"
    · exact finish (found := .Beq) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "ble"
    · exact finish (found := .Ble) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "land"
    · exact finish (found := .Land) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "lor"
    · exact finish (found := .Lor) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "xor"
    · exact finish (found := .Xor) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "shiftLeft"
    · exact finish (found := .ShiftLeft) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "shiftRight"
    · exact finish (found := .ShiftRight) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    cases Result.ok_injective call
  · rw [ite_eq_right pre] at call
    cases Result.ok_injective call

private theorem engineWorld_natOp_to_opOfSpelling {en : nbe.Engine} (keys : NameKeysOK en.env)
    {n : U32} {op : native.Op} (read : (engineWorld en).natOp n = some op) :
    opOfSpelling en.env n op := by
  classical
  simp only [engineWorld] at read
  split at read
  · rename_i h
    cases Option.some.inj read
    obtain ⟨text, readName, readOp⟩ := h.choose_spec
    have nameAt : arenaCell en.env.names n.val = some text := by
      simp only [nbe.View.name, engineView, env.Environment.impl.names, bind_ok, lift] at readName
      peel readName as ⟨entry, getEntry⟩
      change Result.ok entry = Result.ok text at readName
      cases Result.ok_injective readName
      have cell := arenaCell_of_index (α := alloc.sync.Arc Str) getEntry
      rwa [cast_usize_val] at cell
    have txt := queryOpRecognize readOp
    have plain : PlainName (.str (.str .anonymous "Nat") (queryOpSuffix h.choose)) := by
      generalize h.choose = op
      apply (plainName_of ?_).1
      cases op <;> rfl
    have bytes : bv text = joinBytes (.str (.str .anonymous "Nat") (queryOpSuffix h.choose)) := by
      rw [txt]
      generalize h.choose = op
      cases op <;> simp only [queryOpSuffix, bv] <;>
        rw [toStr_ascii (lit_fits _ (by decide)) (by simp)] <;> rfl
    have den := display_denotes keys.tables plain (by simp) nameAt bytes
    exact ⟨_, spellingTwoStrings (base := "Nat") (lit_fits _ (by decide)) (by decide) den, txt ▸ readOp⟩
  · cases read

private theorem queryPassNative {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {kn : nbe.Known}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g)
    (envEq : en.env = s.env) {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (ctx : en.context = liveContext mask) (knownEq : en.known = kn)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (store : StoreOK en.t.u.levels en.t.scope) (levels : LevelArenaWF en.t.u.levels) (inst : InstOK en.t)
    (envOK : EnvOK en.t en.env en.context g.rows)
    (coupled : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k) :
    ConeNativeVerified P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) coupled := by
  have known : nbe.Known.new en.env en.context = .ok en.known := by
    rw [envEq, ctx, knownEq]
    exact hkn
  have nameKeys : NameKeysOK en.env := envEq.symm ▸ keys
  exact queryConeNative keys rows envEq ctx known store levels inst envOK coupled pred inv
    (fun _ _ read _ => engineWorld_natOp_to_opOfSpelling nameKeys read)

/-- Zero-binder `whnf` model soundness from `Check.whnf_zero_of_reduce` semantics. -/
theorem query_answer_whnf_zero_of_sem {s : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hinv : Model.Inv k)
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hn : n.val = 0)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hsem : ck'.en.env = s.env ∧ ck'.en.context = liveContext mask ∧ ck'.en.known = kn ∧
      TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
        WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun c => CTermNames (engineWorld ck'.en).node e c ∨
          CCtxNames (engineWorld ck'.en).node Δfin c) L →
        L.ps = params.val → L.unsafe_ = false →
        ∀ (e₀ T : Expr L.ζ L.ps.length 0),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ →
          ExprProjTeleOK L.E L.B L.nodes e e₀ → (L.E[.nil] ⊢ e₀ : T) →
          ∃ w' : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ansE w' ∧
            ExprProjTeleOK L.E L.B L.nodes ansE w' ∧ (L.E[.nil] ⊢ w' : T) ∧ (L.E[.nil] ⊢ e₀ ≡ w' : T) ∧
            ∀ w₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ansE w₂ →
              L.E[.nil] ⊢ w' ≡ w₂ : T)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.whnf ps eTm n.val) (.term ansTm) := by
  let ndH := queryParamHandlesNodup hps hnd
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  rw [hn]
  unfold Model.Answers
  intro P pred
  refine ⟨hnd, ?_⟩
  simp only [Model.Query.params, Model.Query.n, Model.Query.arg1, Model.peelBinders]
  intro bs body peel m Ξ readTele wf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
  cases Ξ
  intro x T read ty
  obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ := hsem
  obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled_of_rows keys store0 rows hkn hstate hext envEq ctx known store nodes levels pred
  let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
    (Model.logical k.entries) coupled.decodeInj params.val ndH false false
  have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
    queryAgree rows envEq coupled pred hinv
      (queryPassNative keys rows envEq ctx known hkn store levelWF inst envOK coupled pred hinv)
  have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
  have den := queryReadWithProj (ndH := ndH) keys rows envEq coupled pred hinv aligned tree
    (Ξ := .nil) (x := eq.symm ▸ x) (by rwa [tele_nil_cast, expr_cast_cancel eq])
  have tyH := queryTypingCast eq.symm ty
  rw [tele_nil_cast, querySubstNil] at tyH
  obtain ⟨w, dw, pw, wt, converts, unique⟩ := sound L (agrees.of_sub (fun _ _ => trivial)) rfl rfl
    (eq.symm ▸ x) (eq.symm ▸ T) den.1 den.2 tyH
  dsimp only [L, predLogicalWorld] at w wt converts unique
  have treeW := queryTermTree (en := ck'.en) rfl hdenAns
  have wt' : TypedRead P.E .all L.B L.nodes L.srcLevels params.val ndH .nil (fun _ => none) ansE w (eq.symm ▸ T) := by
    refine ⟨dw, ?_, fun y readY => ?_⟩
    · simpa only [querySubstNil, LocalContext.toCtx] using wt
    · simpa only [querySubstNil, LocalContext.toCtx] using unique y readY
  have readW := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned treeW wt'
  rw [tele_nil_cast, expr_cast_cancel eq T] at readW
  have c0 : P.E[(.nil : Ctx P.ζ params.val.length 0 0)] ⊢
      (eq.symm ▸ x : Expr P.ζ params.val.length 0).subst LocalContext.nil.letSubst ≡
      w.subst LocalContext.nil.letSubst : (eq.symm ▸ T) := by
    simpa only [querySubstNil] using converts
  have convert := queryDefeqCast eq (Ξ := .nil) c0
  rw [tele_nil_cast, expr_cast_cancel eq x, expr_cast_cancel eq T] at convert
  exact ⟨List.nil, ansTm, eq ▸ w, rfl, .nil, readW, convert⟩

/-- Positive-binder `whnf` model soundness from `Check.whnf_pos_of_reduce` semantics. -/
theorem query_answer_whnf_pos_of_sem {s : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck' : check.Checker} {e r ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hinv : Model.Inv k)
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hsem : ck'.en.env = s.env ∧ ck'.en.context = liveContext mask ∧ ck'.en.known = kn ∧
      TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
        WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
          CCtxNames (engineWorld ck'.en).node Δfin c) ∨
          ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
        L.ps = params.val → L.unsafe_ = false →
        ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
          peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
        ∀ (m : Nat) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalContextWF L.E Ξ →
        ∀ (e₁ : Expr L.ζ L.ps.length n.val) (T : Expr L.ζ L.ps.length m),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₁ →
          ExprProjTeleOK L.E L.B L.nodes body₁ e₁ → (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) →
          ∃ (lamDoms : List U32) (resBody : U32) (w' : Expr L.ζ L.ps.length n.val),
            peelWrittenLams L.nodes n.val ansE = some (lamDoms, resBody) ∧
            (∀ A : CapturedArenas, A.nodes = L.nodes → A.levels = L.srcLevels →
              ReturnedDomainsMatch L.E L.B A L.ps L.hnodup Ξ lamDoms) ∧
            TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody w' T ∧
            ExprProjTeleOK L.E L.B L.nodes resBody w' ∧
            (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ w'.subst Ξ.letSubst : T))
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.whnf ps eTm n.val) (.term ansTm) := by
  let ndH := queryParamHandlesNodup hps hnd
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  unfold Model.Answers
  intro P pred
  refine ⟨hnd, ?_⟩
  intro bs body peel m Ξ readTele wf x T read ty
  dsimp only [Model.Query.params, Model.Query.n, Model.Query.arg1] at peel Ξ x T read ty ⊢
  obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ := hsem
  obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled_of_rows keys store0 rows hkn hstate hext envEq ctx known store nodes levels pred
  let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
    (Model.logical k.entries) coupled.decodeInj params.val ndH false false
  have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
    queryAgree rows envEq coupled pred hinv
      (queryPassNative keys rows envEq ctx known hkn store levelWF inst envOK coupled pred hinv)
  have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
  obtain ⟨rawBs, rawBody, rawPeel, binderTrees, bodyTree⟩ := queryPeelBinders n.val tree peel
  let ΞH : Leap.EndStatement.LocalContext P.ζ params.val.length n.val m := eq.symm ▸ Ξ
  have tele : PeelTeleReads L rawBs ΞH :=
    queryPeelToDAG keys rows envEq coupled pred hinv aligned readTele binderTrees
  have wfH : LocalContextWF P.E ΞH := queryTeleWF eq.symm wf
  have eH := queryReadWithProj (ndH := ndH) (nd := hnd) keys rows envEq coupled pred hinv aligned bodyTree
    (Ξ := ΞH) (x := eq.symm ▸ x) (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
  obtain ⟨ds, w, wH, peelW, domains, typed, proj, conv⟩ := sound L (agrees.of_sub (fun _ _ => trivial))
    rfl rfl rawBs rawBody rawPeel m ΞH tele wfH (eq.symm ▸ x) (eq.symm ▸ T) eH.1 eH.2 (queryTypingCast eq.symm ty)
  have treeW := queryTermTree (en := ck'.en) rfl hdenAns
  obtain ⟨domainsTm, wTm, peelModel, domainTrees, wTree⟩ := queryPeelResult true n.val treeW peelW
  let A := { captureArenas { s with t := ck'.en.t } with nodes := L.nodes, levels := L.srcLevels }
  have modelDomains := queryReturnedDomainsToModel (nd := hnd) keys rows envEq coupled pred hinv aligned
    (A := A) rfl rfl (domains A rfl rfl) domainTrees
  have readW := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned wTree typed
  have converted := queryDefeqCast eq conv
  rw [queryTeleCastCancel eq] at modelDomains
  dsimp only [L, predLogicalWorld, ΞH] at readW converted
  rw [queryTeleCastCancel eq, expr_cast_cancel eq T] at readW
  rw [queryTeleCastCancel eq, expr_cast_cancel eq x, expr_cast_cancel eq T] at converted
  exact ⟨domainsTm, wTm, eq ▸ wH, peelModel, modelDomains, readW, converted⟩

/-- Zero-binder `infer` model soundness from `Check.infer_zero_of_infer` semantics. -/
theorem query_answer_infer_zero_of_sem {s : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hinv : Model.Inv k)
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hn : n.val = 0)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hsem : ck'.en.env = s.env ∧ ck'.en.context = liveContext mask ∧ ck'.en.known = kn ∧
      TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
        WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun c => CTermNames (engineWorld ck'.en).node e c ∨
          CCtxNames (engineWorld ck'.en).node Δfin c) L →
        L.ps = params.val → L.unsafe_ = false →
        ∃ (e₀ T : Expr L.ζ L.ps.length 0) (u : Level L.ps.length),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ ∧
          ExprProjTeleOK L.E L.B L.nodes e e₀ ∧
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ansE T ∧
          ExprProjTeleOK L.E L.B L.nodes ansE T ∧
          (L.E[.nil] ⊢ e₀ : T) ∧ (L.E[.nil] ⊢ T : .sort u) ∧
          (∀ e₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₂ →
            L.E[.nil] ⊢ e₀ ≡ e₂ : T) ∧
          ∀ T₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ansE T₂ →
            L.E[.nil] ⊢ T ≡ T₂ : .sort u)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.infer ps eTm n.val) (.term ansTm) := by
  let ndH := queryParamHandlesNodup hps hnd
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  rw [hn]
  unfold Model.Answers
  intro P pred
  refine ⟨hnd, ?_⟩
  simp only [Model.Query.params, Model.Query.n, Model.Query.arg1, Model.peelBinders]
  intro bs body peel m Ξ readTele wf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
  cases Ξ
  obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ := hsem
  obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled_of_rows keys store0 rows hkn hstate hext envEq ctx known store nodes levels pred
  let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
    (Model.logical k.entries) coupled.decodeInj params.val ndH false false
  have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
    queryAgree rows envEq coupled pred hinv
      (queryPassNative keys rows envEq ctx known hkn store levelWF inst envOK coupled pred hinv)
  obtain ⟨x, T, u, dx, px, dt, pt, tx, tT, ux, uT⟩ := sound L (agrees.of_sub (fun _ _ => trivial)) rfl rfl
  dsimp only [L, predLogicalWorld] at x T u
  have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
  have treeT := queryTermTree (en := ck'.en) rfl hdenAns
  have typedX : TypedRead P.E .all L.B L.nodes L.srcLevels params.val ndH .nil (fun _ => none) e x T := by
    refine ⟨dx, ?_, fun y readY => ?_⟩
    · rw [querySubstNil]; exact tx
    · rw [querySubstNil, querySubstNil]; exact ux y readY
  have typedT : TypedRead P.E .all L.B L.nodes L.srcLevels params.val ndH .nil (fun _ => none) ansE T (.sort u) := by
    refine ⟨dt, ?_, fun y readY => ?_⟩
    · rw [querySubstNil]; exact tT
    · rw [querySubstNil, querySubstNil]; exact uT y readY
  have readX := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned tree typedX
  have readT := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned treeT typedT
  rw [tele_nil_cast] at readX readT
  rw [querySortCast] at readT
  refine ⟨List.nil, ansTm, eq ▸ x, eq ▸ T, eq ▸ u, rfl, .nil, readT, ?_, readT.2.1, ?_⟩
  · simpa only [querySubstNil] using readX
  · simpa only [querySubstNil] using readX.2.1

/-- Positive-binder `infer` model soundness from `Check.infer_pos_of_infer` semantics. -/
theorem query_answer_infer_pos_of_sem {s : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck' : check.Checker} {e r ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hinv : Model.Inv k)
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hnoFree : scope_backend.Storage.has_free_at s.t.scope e = .ok false)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hsem : ck'.en.env = s.env ∧ ck'.en.context = liveContext mask ∧ ck'.en.known = kn ∧
      TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
        WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
          CCtxNames (engineWorld ck'.en).node Δfin c) ∨
          ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
        L.ps = params.val → L.unsafe_ = false →
        ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
          peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
          (∀ raw, RawTermDenotes L.nodes body₁ raw → ∀ i, ¬ FreeIn i raw) →
        ∀ (m : Nat) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalContextWF L.E Ξ →
          ∃ (piDoms : List U32) (resBody : U32) (e₀ T : Expr L.ζ L.ps.length n.val) (uT : Level L.ps.length),
            peelWrittenPis L.nodes n.val ansE = some (piDoms, resBody) ∧
            (∀ A' : CapturedArenas, A'.nodes = L.nodes → A'.levels = L.srcLevels →
              ReturnedDomainsMatch L.E L.B A' L.ps L.hnodup Ξ piDoms) ∧
            TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody T (.sort uT) ∧
            ExprProjTeleOK L.E L.B L.nodes resBody T ∧
            TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₀
              (T.subst Ξ.letSubst) ∧
            ExprProjTeleOK L.E L.B L.nodes body₁ e₀ ∧
            (L.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT) ∧
            (L.E[Ξ.toCtx] ⊢ e₀.subst Ξ.letSubst : T.subst Ξ.letSubst))
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.infer ps eTm n.val) (.term ansTm) := by
  let ndH := queryParamHandlesNodup hps hnd
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  unfold Model.Answers
  intro P pred
  refine ⟨hnd, ?_⟩
  intro bs body peel m Ξ readTele wf
  dsimp only [Model.Query.params, Model.Query.n, Model.Query.arg1] at peel Ξ ⊢
  obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ := hsem
  obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled_of_rows keys store0 rows hkn hstate hext envEq ctx known store nodes levels pred
  let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
    (Model.logical k.entries) coupled.decodeInj params.val ndH false false
  have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
    queryAgree rows envEq coupled pred hinv
      (queryPassNative keys rows envEq ctx known hkn store levelWF inst envOK coupled pred hinv)
  have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
  obtain ⟨rawBs, rawBody, rawPeel, binderTrees, bodyTree⟩ := queryPeelBinders n.val tree peel
  let ΞH : Leap.EndStatement.LocalContext P.ζ params.val.length n.val m := eq.symm ▸ Ξ
  have tele : PeelTeleReads L rawBs ΞH :=
    queryPeelToDAG keys rows envEq coupled pred hinv aligned readTele binderTrees
  have wfH : LocalContextWF P.E ΞH := queryTeleWF eq.symm wf
  have noFree : ∀ raw, RawTermDenotes L.nodes rawBody raw → ∀ i, ¬ FreeIn i raw := by
    obtain ⟨root, readRoot⟩ := store.terms.decodes e (queryOperandBound store grow.2.2.1 hdenE)
    have guard := has_free_at_of_extends store0.terms.store.packed store.terms.store.packed grow.2.2.1 hnoFree
    have zero := queryGuardNoFree store.terms guard readRoot
    intro raw readRaw i hi
    have r : CTermFrees (fun u => L.nodes u.val) rawBody i.val := cTermFrees_of_freeIn (fun _ => rfl) readRaw hi
    have f := queryPeeledNoFrees n.val rawPeel i.val r
    exact (freeBound_zero_iff_noFrees (nodes := termCell ck'.en.t.scope) (nodesOfWorld_u32 (engineWorld ck'.en)) readRoot).mp zero _ f
  obtain ⟨ds, w, x, T, u, peelW, domains, typedT, projT, typedX, projX, tT, tX⟩ :=
    sound L (agrees.of_sub (fun _ _ => trivial)) rfl rfl rawBs rawBody rawPeel noFree m ΞH tele wfH
  dsimp only [L, predLogicalWorld] at x T u
  have treeW := queryTermTree (en := ck'.en) rfl hdenAns
  obtain ⟨domainsTm, wTm, peelModel, domainTrees, wTree⟩ := queryPeelResult false n.val treeW peelW
  let A := { captureArenas { s with t := ck'.en.t } with nodes := L.nodes, levels := L.srcLevels }
  have modelDomains := queryReturnedDomainsToModel (nd := hnd) keys rows envEq coupled pred hinv aligned
    (A := A) rfl rfl (domains A rfl rfl) domainTrees
  have readT := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned wTree typedT
  have readX := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned bodyTree typedX
  dsimp only [L, predLogicalWorld, ΞH] at modelDomains readT readX
  rw [queryTeleCastCancel eq, querySortCast] at readT
  rw [queryTeleCastCancel eq] at modelDomains
  rw [querySubstCast, queryTeleCastCancel eq] at readX
  exact ⟨domainsTm, wTm, eq ▸ x, eq ▸ T, eq ▸ u, peelModel, modelDomains, readT, readX, readT.2.1, readX.2.1⟩

/-- `defeq = true` model soundness from `Check.defeq_of_true` semantics. -/
theorem query_answer_defeq_true_of_sem {s : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {opened ck' : check.Checker} {a b ra rb : U32} {n : Usize}
    {ps : List Model.Name} {aTm bTm : Model.Term}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hinv : Model.Inv k)
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    (hdenA : DenotesTerm s a aTm) (hdenB : DenotesTerm s b bTm)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hsem : opened.en.env = s.env ∧ opened.en.context = liveContext mask ∧ opened.en.known = kn ∧
      TermArenasExtend t.scope opened.en.t.scope ∧ ArenaExtends t.u.levels opened.en.t.u.levels ∧
      ck'.en.t = opened.en.t ∧ StoreOK opened.en.t.u.levels opened.en.t.scope ∧
      LevelArenaWF opened.en.t.u.levels ∧ InstOK opened.en.t ∧
      ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
        WorldAgreesC (engineWorld opened.en) (queryGen s keys) (fun c => OpenPairNames (engineWorld opened.en) Δfin ra rb c ∨
          ∃ z ∈ opened.en.locals.val, CTermNames (engineWorld opened.en).node z.1 c) L →
        ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
          peelWrittenBinders L.nodes n.val a = some (bs₁, body₁) →
        ∀ (m : Nat) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalContextWF L.E Ξ →
        ∀ (bs₂ : List (U32 ⊕ (U32 × U32))) (body₂ : U32),
          peelWrittenBinders L.nodes n.val b = some (bs₂, body₂) →
        ∀ (e₁ e₂ : Expr L.ζ L.ps.length n.val) (T : Expr L.ζ L.ps.length m),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₁ →
          ExprProjTeleOK L.E L.B L.nodes body₁ e₁ →
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₂ e₂ →
          ExprProjTeleOK L.E L.B L.nodes body₂ e₂ →
          (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) → (L.E[Ξ.toCtx] ⊢ e₂.subst Ξ.letSubst : T) →
          L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T) :
    Model.Answers k.entries (.defEq ps aTm bTm n.val) (.flag true) := by
  unfold Model.Answers
  intro P pred
  refine ⟨hnd, ?_⟩
  intro bindersA bodyA peelA m Ξ readTele wf
  dsimp only [Model.Query.params, Model.Query.n, Model.Query.arg1] at peelA Ξ ⊢
  intro bindersB bodyB peelB x y T readA readB tyA tyB
  obtain ⟨envEq, ctx, known, nodes, levels, _, store, levelWF, inst, Δ, sound⟩ := hsem
  obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled_of_rows keys store0 rows hkn hstate hext envEq ctx known store nodes levels pred
  let ndH := queryParamHandlesNodup hps hnd
  let L := predLogicalWorld P .id (engineWorld opened.en) (queryGen s keys) (queryDecodeName s)
    (Model.logical k.entries) coupled.decodeInj params.val ndH false false
  have agrees : Layered.Nbe.WorldAgreesC (engineWorld opened.en) (queryGen s keys) (fun _ => True) L :=
    queryAgree rows envEq coupled pred hinv
      (queryPassNative keys rows envEq ctx known hkn store levelWF inst envOK coupled pred hinv)
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  let ΞH : Leap.EndStatement.LocalContext P.ζ params.val.length n.val m := eq.symm ▸ Ξ
  have treeA := queryTermTree (en := opened.en) rfl (hdenA.mono grow)
  have treeB := queryTermTree (en := opened.en) rfl (hdenB.mono grow)
  obtain ⟨rawA, rawBodyA, rawPeelA, binderTrees, bodyTreeA⟩ := queryPeelBinders n.val treeA peelA
  obtain ⟨rawB, rawBodyB, rawPeelB, _, bodyTreeB⟩ := queryPeelBinders n.val treeB peelB
  have tele : PeelTeleReads L rawA ΞH :=
    queryPeelToDAG keys rows envEq coupled pred hinv aligned readTele binderTrees
  have wfH : LocalContextWF P.E ΞH := queryTeleWF eq.symm wf
  have rA := queryReadWithProj (ndH := ndH) keys rows envEq coupled pred hinv aligned bodyTreeA
    (Ξ := ΞH) (x := eq.symm ▸ x) (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
  have rB := queryReadWithProj (ndH := ndH) keys rows envEq coupled pred hinv aligned bodyTreeB
    (Ξ := ΞH) (x := eq.symm ▸ y) (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
  have equal := sound L (agrees.of_sub (fun _ _ => trivial)) rawA rawBodyA rawPeelA m ΞH tele wfH
    rawB rawBodyB rawPeelB _ _ _ rA.1 rA.2 rB.1 rB.2
    (queryTypingCast eq.symm tyA) (queryTypingCast eq.symm tyB)
  have castBack := queryDefeqCast eq equal
  dsimp only [ΞH, L, predLogicalWorld] at castBack
  rwa [queryTeleCastCancel eq, expr_cast_cancel eq, expr_cast_cancel eq, expr_cast_cancel eq] at castBack

end AnswerSoundness

end Layered.Stateful
