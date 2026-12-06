import Probe.Decode
import Probe.Contracts

/-!
# Static Footprint Store Invariant, Agreement Relation, and Named Obligations (a)–(e)

Restates `StoreInvStatic`, `Footprint`, `WorldAgrees`, `WorldAgreesStamped`, `EngineWFStatic`,
`CallerPremises`, and the five **Open** obligations (a)–(e) from `ideas/kernel-refinement.md`
lines 18, 46, and 48 at `61f10b1583` (extraction pin `9f5a5d8b4d`), **definitions only**.
`StoreInv W s` and `StoreInv.transport` in `Probe/Contracts.lean` remain intact per line 46
(world-indexed form and reset fallback).
-/

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value
  Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms

namespace Probe

/-! ### 1. Frozen Physical Arenas, Physical Row Map `ρ`, and Generation Context `g` -/

/-- Frozen physical term, metadata, and source-level arenas with frozen fork lengths (no `W`). -/
structure FrozenArenas where
  nodes : Nat → Option Kernel.expr_ast.Node
  «meta» : Nat → Option Kernel.scope_backend.Meta
  srcLevels : Nat → Option Kernel.level_ast.Univ
  nodesLen : Nat
  levelsLen : Nat

noncomputable def FrozenArenas.ofTerms (t : Kernel.term.Terms) : FrozenArenas where
  nodes := arenaCell t.scope.nodes
  «meta» := arenaCell t.scope.meta
  srcLevels := arenaCell t.u.levels
  nodesLen := arenaLen t.scope.nodes
  levelsLen := arenaLen t.u.levels

structure FrozenArenasExtends (a₁ a₂ : FrozenArenas) : Prop where
  nodesExt : ∀ i nd, a₁.nodes i = some nd → a₂.nodes i = some nd
  metaExt : ∀ i md, a₁.meta i = some md → a₂.meta i = some md
  srcLevelsExt : ∀ i lv, a₁.srcLevels i = some lv → a₂.srcLevels i = some lv
  nodesLenLe : a₁.nodesLen ≤ a₂.nodesLen
  levelsLenLe : a₁.levelsLen ≤ a₂.levelsLen

/-- Physical metadata exactness over `FrozenArenas` (world-free counterpart of `MetaWF`). -/
structure MetaWFStatic (t : FrozenArenas) : Prop where
  looseExact : ∀ (e : U32) m, t.meta e.val = some m →
    ∀ k : Nat, (∀ i, LooseIn t.nodes e i → i < k) ↔ metaLoose m ≤ k
  largeBound : ∀ (e : U32) m, t.meta e.val = some m →
    m.short_bound = core.num.U16.MAX → core.num.U16.MAX.val ≤ m.support_or_bound.val
  keySupportEq : ∀ (e : U32) m, t.meta e.val = some m →
    (m.key_support = .Closed ↔ m.short_bound = 0#u16) ∧
    (m.key_support = .Masked ↔
      m.short_bound ≠ 0#u16 ∧ m.short_bound ≠ core.num.U16.MAX ∧ m.support_or_bound ≠ ALL_VARIABLES) ∧
    (m.key_support = .Sparse ↔
      m.short_bound ≠ 0#u16 ∧ (m.short_bound = core.num.U16.MAX ∨ m.support_or_bound = ALL_VARIABLES))
  maskExact : ∀ (e : U32) m, t.meta e.val = some m →
    m.short_bound ≠ core.num.U16.MAX → m.support_or_bound ≠ ALL_VARIABLES →
    (∀ i, LooseIn t.nodes e i → i < 64) ∧
    (∀ i, i < 64 → ((m.support_or_bound.val >>> i) % 2 = 1 ↔ LooseIn t.nodes e i))
  freeSound : ∀ (e : U32) m, t.meta e.val = some m → m.free = 0#u32 → ¬ HasFree t.nodes e
  noParamSound : ∀ (e : U32) m, t.meta e.val = some m →
    m.polymorphic = false → NoLevelParam t.nodes t.srcLevels e

/-- Physical environment row map `ρ : U32 → Option Kernel.env.Decl`. -/
def PhysicalRows := U32 → Option Kernel.env.Decl

noncomputable def PhysicalRows.ofEnv (env : Kernel.env.Environment) : PhysicalRows :=
  fun n =>
    open Classical in
    if h : ∃ d, Kernel.env.Environment.get env n = Result.ok (core.result.Result.Ok d) then
      some (Classical.choose h)
    else none

/-- Row stability: a row once served is neither replaced nor removed while the store is pooled. -/
def RowExtends (ρ₁ ρ₂ : PhysicalRows) : Prop := ∀ n d, ρ₁ n = some d → ρ₂ n = some d

/-- A physical declaration row that is neither `unsafe_` nor `partial`. -/
def RowSafe (d : Kernel.env.Decl) : Prop := d.unsafe_ = false ∧ d.partial = false

/-- Exact `nbe.Class` tag assigned to a physical row (`nbe.rs:1018-1045`). -/
def classOfDecl (d : Kernel.env.Decl) : Kernel.nbe.Class :=
  match d.kind with
  | .Definition _ _ => .Definition
  | .Recursor _ _ _ _ _ _ _ => .Recursor
  | .Constructor _ _ _ => .Constructor
  | .Inductive _ _ _ _ _ _ _ _ _ => .Inductive
  | .Quot "lift" => .QuotLift
  | .Quot "ind" => .QuotInd
  | .Quot "ctor" => .QuotMk
  | _ => .Opaque

/-- The 120 fixed spellings of `synthetic::SPELLINGS` (`synthetic.rs:32-46`), in exact order. -/
def fixedSpellings : List Lean.Name :=
  [ `Acc, `Acc.intro, `Acc.rec, `Add, `Add.mk, `Add.rec, `And, `And.intro, `And.rec, `BEq,
    `BEq.mk, `BEq.rec, `Bool, `Bool.false, `Bool.rec, `Bool.true, `Char, `Char.ofNat, `Decidable,
    `Decidable.intro, `Decidable.isFalse, `Decidable.isTrue, `Decidable.rec, `Div, `Div.mk,
    `Div.rec, `Eq, `Eq.rec, `Eq.refl, `Exists, `Exists.intro, `Exists.rec, `False, `False.rec,
    `HAdd, `HAdd.mk, `HAdd.rec, `HDiv, `HDiv.mk, `HDiv.rec, `HEq, `HEq.rec, `HEq.refl, `HMod,
    `HMod.mk, `HMod.rec, `HMul, `HMul.mk, `HMul.rec, `HSub, `HSub.mk, `HSub.rec, `Iff, `Iff.intro,
    `Iff.rec, `LE, `LE.mk, `LE.rec, `LT, `LT.mk, `LT.rec, `List, `List.cons, `List.nil, `Mod,
    `Mod.mk, `Mod.rec, `Mul, `Mul.mk, `Mul.rec, `Nat, `Nat.le, `Nat.le.below, `Nat.le.below.rec,
    `Nat.le.below.refl, `Nat.le.below.step, `Nat.le.rec, `Nat.le.refl, `Nat.le.step, `Nat.rec,
    `Nat.succ, `Nat.zero, `Nonempty, `OfNat, `OfNat.mk, `OfNat.rec, `Or, `Or.inl, `Or.inr,
    `Or.rec, `PProd, `PProd.mk, `PProd.rec, `PSigma, `PSigma.mk, `PSigma.rec, `PUnit, `PUnit.rec,
    `PUnit.unit, `Quot, `Quot.mk, `String, `String.ofList, `Sub, `Sub.mk, `Sub.rec, `True,
    `True.intro, `True.rec, `WellFounded, `WellFounded.intro, `WellFounded.rec,
    `WellFoundedRelation, `WellFoundedRelation.mk, `WellFoundedRelation.rec, `autoParam,
    `eagerReduce, `optParam, `outParam, `semiOutParam ]

theorem fixedSpellings_length : fixedSpellings.length = 120 := by decide

def fixedSpelling (i : Fin 120) : Lean.Name :=
  fixedSpellings[i.val]'(by rw [fixedSpellings_length]; exact i.isLt)

/-- Captured context generation `g` of a store (`synthetic.rs:76-101`, `Store::for_context` at
`nbe.rs:659-665`). -/
structure GenContext where
  generation : U64
  resolve : Fin 120 → Option U32

def GenContext.ofContext (ctx : Kernel.synthetic.Context) : GenContext where
  generation := ctx.generation
  resolve := fun i => ctx.names.val[i.val]'(by rw [ctx.names.property]; exact i.isLt)

def GenContext.Resolved (g : GenContext) (n : U32) : Prop :=
  ∃ i : Fin 120, g.resolve i = some n

/-! ### 2. Descriptor Names (`TermNames`, `ValNames`, `EnvNames`, `KeyDescriptor`) -/

/-- All declaration names in a term DAG: every `Node::Const` and every `Node::Proj` owner
(`ideas/kernel-refinement.md:48`, `expr_ast.rs:11-23`). Replaces `ConstIn`. -/
inductive TermNames (nodes : Nat → Option Kernel.expr_ast.Node) : U32 → U32 → Prop where
  | const {e cname us} : nodes e.val = some (.Const cname us) → TermNames nodes e cname
  | projOwner {e owner idx recv} : nodes e.val = some (.Proj owner idx recv) → TermNames nodes e owner
  | projRecv {e owner idx recv c} : nodes e.val = some (.Proj owner idx recv) → TermNames nodes recv c → TermNames nodes e c
  | appL {e f a c} : nodes e.val = some (.App f a) → TermNames nodes f c → TermNames nodes e c
  | appR {e f a c} : nodes e.val = some (.App f a) → TermNames nodes a c → TermNames nodes e c
  | lamDom {e d b c} : nodes e.val = some (.Lam d b) → TermNames nodes d c → TermNames nodes e c
  | lamBody {e d b c} : nodes e.val = some (.Lam d b) → TermNames nodes b c → TermNames nodes e c
  | piDom {e d b c} : nodes e.val = some (.Pi d b) → TermNames nodes d c → TermNames nodes e c
  | piBody {e d b c} : nodes e.val = some (.Pi d b) → TermNames nodes b c → TermNames nodes e c
  | letTy {e t v b c} : nodes e.val = some (.Let t v b) → TermNames nodes t c → TermNames nodes e c
  | letVal {e t v b c} : nodes e.val = some (.Let t v b) → TermNames nodes v c → TermNames nodes e c
  | letBody {e t v b c} : nodes e.val = some (.Let t v b) → TermNames nodes b c → TermNames nodes e c

/- Names of a stored value `v` (`ValNames`) and environment `env` (`EnvNames`) per line 48:
`Sort`, `Nat`, `Str`, `Unused`, levels, level lists, and universe substitutions (`nbe.Subst`)
contribute **no** name. -/
mutual
  inductive ValNames (nodes : Nat → Option Kernel.expr_ast.Node) (s : Kernel.nbe.Store) :
      U32 → U32 → Prop where
    | neuConstHead {v cname lsIdx cls sp} :
        slotVal s v = some (.Neutral (.Const cname lsIdx cls) sp) → ValNames nodes s v cname
    | neuProjOwner {v owner idx recv sp} :
        slotVal s v = some (.Neutral (.Proj owner idx recv) sp) → ValNames nodes s v owner
    | neuProjRecv {v owner idx recv sp c} :
        slotVal s v = some (.Neutral (.Proj owner idx recv) sp) → ValNames nodes s recv c → ValNames nodes s v c
    | neuVarTy {v lvl ty sp c} :
        slotVal s v = some (.Neutral (.Var lvl ty) sp) → ValNames nodes s ty c → ValNames nodes s v c
    | neuSpine {v h sp args a c} :
        slotVal s v = some (.Neutral h sp) → spineArgs s sp = some args → a ∈ args →
        ValNames nodes s a c → ValNames nodes s v c
    | lamDom {v dom env body c} :
        slotVal s v = some (.Lam dom env body) → TermNames nodes dom c → ValNames nodes s v c
    | lamBody {v dom env body c} :
        slotVal s v = some (.Lam dom env body) → TermNames nodes body c → ValNames nodes s v c
    | lamEnv {v dom env body c} :
        slotVal s v = some (.Lam dom env body) → EnvNames nodes s env c → ValNames nodes s v c
    | piDom {v dom env body c} :
        slotVal s v = some (.Pi dom env body) → TermNames nodes dom c → ValNames nodes s v c
    | piBody {v dom env body c} :
        slotVal s v = some (.Pi dom env body) → TermNames nodes body c → ValNames nodes s v c
    | piEnv {v dom env body c} :
        slotVal s v = some (.Pi dom env body) → EnvNames nodes s env c → ValNames nodes s v c
    | lamTypeDom {v dv env body c} :
        slotVal s v = some (.LamType dv env body) → ValNames nodes s dv c → ValNames nodes s v c
    | lamTypeBody {v dv env body c} :
        slotVal s v = some (.LamType dv env body) → TermNames nodes body c → ValNames nodes s v c
    | lamTypeEnv {v dv env body c} :
        slotVal s v = some (.LamType dv env body) → EnvNames nodes s env c → ValNames nodes s v c

  inductive EnvNames (nodes : Nat → Option Kernel.expr_ast.Node) (s : Kernel.nbe.Store) :
      U32 → U32 → Prop where
    | bound {env k sub get i u c} :
        EnvDenotes s env k sub get → get i = some u → ValNames nodes s u c → EnvNames nodes s env c
end

/-- Key descriptors across all tables of `Kernel.nbe.Store` (levels, level lists, and `nbe.Subst`
carry no names). -/
inductive KeyDescriptor where
  | none
  | name (n : U32)
  | term (e : U32)
  | val (v : U32)
  | env (envId : U32)
  | valPair (v₁ v₂ : U32)
  | envTerm (envId e : U32)
  | nameTerm (n rhs : U32)
  | valList (vs : List U32)

def KeyNames (nodes : Nat → Option Kernel.expr_ast.Node) (s : Kernel.nbe.Store)
    (K : KeyDescriptor) (c : U32) : Prop :=
  match K with
  | .none => False
  | .name n => c = n
  | .term e => TermNames nodes e c
  | .val v => ValNames nodes s v c
  | .env envId => EnvNames nodes s envId c
  | .valPair v₁ v₂ => ValNames nodes s v₁ c ∨ ValNames nodes s v₂ c
  | .envTerm envId e => EnvNames nodes s envId c ∨ TermNames nodes e c
  | .nameTerm n rhs => c = n ∨ TermNames nodes rhs c
  | .valList vs => ∃ v ∈ vs, ValNames nodes s v c

/-! ### 3. Row Closure and Static Footprint `Footprint` (`foot(K)`) -/

/-- Dependency edge `n ⟶ m` between physical rows (`ideas/kernel-refinement.md:48`):
`d.ty`; `Kind.Definition.value` **only** when `d.unsafe_ = false ∧ d.partial = false` (never
`Opaque` or `d.identity`); `Kind.Recursor.rules` (`ctor` and `rhs`); and block metadata
(`Constructor.induct`, `Recursor.induct`, `Inductive.ctors`, `Inductive.all`). -/
inductive RowEdge (ρ : PhysicalRows) (nodes : Nat → Option Kernel.expr_ast.Node) :
    U32 → U32 → Prop where
  | ty {n d m} : ρ n = some d → TermNames nodes d.ty m → RowEdge ρ nodes n m
  | defVal {n d val hints m} :
      ρ n = some d → d.unsafe_ = false → d.partial = false →
      d.kind = .Definition val hints → TermNames nodes val m → RowEdge ρ nodes n m
  | recRuleCtor {n d p i mot min rules k ind r} :
      ρ n = some d → d.kind = .Recursor p i mot min rules k ind → r ∈ rules.val →
      RowEdge ρ nodes n r.ctor
  | recRuleRhs {n d p i mot min rules k ind r m} :
      ρ n = some d → d.kind = .Recursor p i mot min rules k ind → r ∈ rules.val →
      TermNames nodes r.rhs m → RowEdge ρ nodes n m
  | ctorInduct {n d ind p f} :
      ρ n = some d → d.kind = .Constructor ind p f → RowEdge ρ nodes n ind
  | recInduct {n d p i mot min rules k ind} :
      ρ n = some d → d.kind = .Recursor p i mot min rules k ind → RowEdge ρ nodes n ind
  | indCtor {n d p i ctors rec refl nst all res idx c} :
      ρ n = some d → d.kind = .Inductive p i ctors rec refl nst all res idx → c ∈ ctors.val →
      RowEdge ρ nodes n c
  | indAll {n d p i ctors rec refl nst all res idx m} :
      ρ n = some d → d.kind = .Inductive p i ctors rec refl nst all res idx → m ∈ all.val →
      RowEdge ρ nodes n m

/-- Static footprint `foot(K)` (`ideas/kernel-refinement.md:48`): least set containing `KeyNames`
and `g`'s resolved fixed spellings, closed under `RowEdge`. -/
inductive Footprint (ρ : PhysicalRows) (g : GenContext)
    (nodes : Nat → Option Kernel.expr_ast.Node) (s : Kernel.nbe.Store)
    (K : KeyDescriptor) : U32 → Prop where
  | ofKey {n} : KeyNames nodes s K n → Footprint ρ g nodes s K n
  | ofSpelling {n} : g.Resolved n → Footprint ρ g nodes s K n
  | step {n m} : Footprint ρ g nodes s K n → RowEdge ρ nodes n m → Footprint ρ g nodes s K m

/-! ### 4. World-Scoped Declaration Premise and Agreement (`WorldAgrees`, `WorldAgreesStamped`) -/

/-- Exact reading of a physical row `d` in world `W` at occurrence `occ` (type, unfoldable safe
non-partial definition value, and recursor rule RHSs). -/
def RowReadsAs (W : EvalWorld) (d : Kernel.env.Decl) (occ : Occurrence) : Prop :=
  ∃ (rc : RoleCoord (ζ := W.ζ)) (hnd : d.params.val.Nodup)
    (ty₀ : Expr W.ζ d.params.val.length 0) (u : Level d.params.val.length),
    W.B.coord occ = some rc ∧
    ExprDenotes W.E W.K W.B W.nodes W.srcLevels d.params.val hnd .nil (fun _ => none) d.ty ty₀ ∧
    (W.E[.nil] ⊢[W.K] ty₀ : .sort u) ∧
    (∀ (ls : List (Level W.ps.length)) (hlen : ls.length = d.params.val.length),
      let lsFun : Param d.params.val.length → Level W.ps.length := fun i => ls[i.val]'(by omega)
      ∃ t : Expr W.ζ W.ps.length 0,
        denoteCoord W.E W.B rc ls = some t ∧ (W.E[.nil] ⊢[W.K] t : ty₀{lsFun})) ∧
    (∀ val hints, d.kind = .Definition val hints → RowSafe d →
      ∃ v₀ : Expr W.ζ d.params.val.length 0,
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels d.params.val hnd .nil (fun _ => none) val v₀ ∧
        (W.E[.nil] ⊢[W.K] v₀ : ty₀) ∧
        ∀ (ls : List (Level W.ps.length)) (hlen : ls.length = d.params.val.length)
          (t : Expr W.ζ W.ps.length 0),
          let lsFun : Param d.params.val.length → Level W.ps.length := fun i => ls[i.val]'(by omega)
          denoteCoord W.E W.B rc ls = some t → (W.E[.nil] ⊢[W.K] t ≡ v₀{lsFun} : ty₀{lsFun})) ∧
    (∀ p i mot min rules k ind, d.kind = .Recursor p i mot min rules k ind →
      ∀ r ∈ rules.val,
        ∃ (rhs₀ rhsTy : Expr W.ζ d.params.val.length 0),
          ExprDenotes W.E W.K W.B W.nodes W.srcLevels d.params.val hnd .nil (fun _ => none) r.rhs rhs₀ ∧
          (W.E[.nil] ⊢[W.K] rhs₀ : rhsTy))

/-- World-scoped declaration premise (`ideas/kernel-refinement.md:48`): every physical row `W`
resolves has its declared type and value typed in `W`; nothing is claimed of unresolved rows.
Replaces `EnvDeclSound` on the static-footprint route. -/
def RowDeclSound (W : EvalWorld) (ρ : PhysicalRows) : Prop :=
  ∀ (n : U32) (d : Kernel.env.Decl) (occ : Occurrence),
    ρ n = some d → W.B.resolve n = some occ → RowReadsAs W d occ

/-- Static world agreement at key `K` (`ideas/kernel-refinement.md:48`, `static-footprint-text-fable.md`
§10–§11): replaces `WorldCompat W W'` inside cache facts. `W` resolves every safe non-partial row
of `Footprint`, agrees with `ρ` on every name of `Footprint` it resolves (unsafe/partial rows may
stay unresolved), binds each fixed spelling to `g`'s row iff that row is safe and non-partial
(unbound otherwise), and agrees with `t_base` on the frozen arenas. -/
structure WorldAgrees (ρ : PhysicalRows) (g : GenContext) (t_base : FrozenArenas)
    (s : Kernel.nbe.Store) (K : KeyDescriptor) (W : EvalWorld) : Prop where
  declSound : RowDeclSound W ρ
  resolvesSafeFoot : ∀ n d,
    Footprint ρ g t_base.nodes s K n → ρ n = some d → RowSafe d →
    ∃ occ, W.B.resolve n = some occ
  footAgreed : ∀ n d occ,
    Footprint ρ g t_base.nodes s K n → ρ n = some d → W.B.resolve n = some occ →
    RowReadsAs W d occ
  spellingsAgree : ∀ i : Fin 120,
    let sp := fixedSpelling i
    match g.resolve i with
    | none => W.B.support sp = none
    | some n =>
      match ρ n with
      | some d =>
        if d.unsafe_ = false ∧ d.partial = false then
          ∃ occ, W.B.resolve n = some occ ∧ W.B.support sp = some occ
        else W.B.support sp = none
      | none => W.B.support sp = none
  nodesAgree : ∀ i nd, t_base.nodes i = some nd → W.nodes i = some nd
  metaAgree : ∀ i md, t_base.meta i = some md → W.meta i = some md
  srcLevelsAgree : ∀ i lv, t_base.srcLevels i = some lv → W.srcLevels i = some lv

/-- Agreement at a stamped full-check entry `(K, stamp)` (`ideas/kernel-refinement.md:46,48`). -/
def WorldAgreesStamped (ρ : PhysicalRows) (g : GenContext) (t_base : FrozenArenas)
    (s : Kernel.nbe.Store) (K : KeyDescriptor) (stamp : U32) (W : EvalWorld) : Prop :=
  WorldAgrees ρ g t_base s K W ∧
  ((stamp = ANY_SCOPE ∧ W.unsafe_ = false) ∨
   (stamp ≠ 0#u32 ∧ stamp ≠ ANY_SCOPE ∧ ScopeMatches s stamp W.ps W.unsafe_ W.partial_))

/-! ### 5. Class (i) Static Structural Invariant (`StoreCoreStatic`) -/

/-- Class (i) structural and arena facts (`ideas/kernel-refinement.md:46,48`), with no `W`.
Replaces `StoreCore W s` on the primary path. `locals`/`local_ids` are empty in declaration jobs. -/
structure StoreCoreStatic (t_base : FrozenArenas) (s : Kernel.nbe.Store) : Prop where
  uLevelsWF : LevelArenaWF s.u.levels
  srcZeroLevel : t_base.srcLevels 0 = some .Zero
  valsNonEmpty : ∃ h : 0 < s.vals.val.length, (s.vals.val[0]'h).val = .Unused
  envsNonEmpty : ∃ h : 0 < s.envs.val.length,
    let r := s.envs.val[0]'h
    r.parent = ROOT_ENV ∧ r.value = UNUSED_V ∧ r.len = 0#u32 ∧
    r.subst = NONE_U32 ∧ r.frame_start = NONE_U32 ∧ r.base = ROOT_ENV ∧ r.presence = 0#u64
  listsNonEmpty : ∃ h : 0 < s.lists.val.length, (s.lists.val[0]'h).val = []
  spinesNonEmpty : ∃ h : 0 < s.spines.val.length,
    (s.spines.val[0]'h).start = 0#u32 ∧ (s.spines.val[0]'h).len = 0#u32
  acyclic : StoreAcyclicWF s
  envIndexInv : EnvIndexInv s.extended s
  instsWF : LossyWF s.insts
  scopesInv : ScopesInv s
  sortsInv : TableInv s.sorts fun _ l v =>
    slotVal s v = some (.«Sort» l) ∧ l.val < arenaLen s.u.levels
  varsInv : TableInv s.vars fun lvl ty v =>
    slotVal s v = some (.Neutral (.Var lvl ty) 0#u32) ∧ ty.val < v.val
  importedInv : TableInv s.imported fun _ srcL dstL =>
    dstL.val < arenaLen s.u.levels ∧
    ∀ (ps' : List U32) (hnd' : ps'.Nodup) (r : RawLevel ps'.length),
      RawUnivDenotes t_base.srcLevels ps' hnd' srcL r ↔
      RawUnivDenotes (arenaCell s.u.levels) ps' hnd' dstL r
  propValInv : s.prop_val ≠ UNUSED_V → slotVal s s.prop_val = some (.«Sort» 0#u32)
  substIdsInv : TableInv s.subst_ids fun _ lsIdx subIdx =>
    ∃ (h : subIdx.val < s.substs.val.length),
      (s.substs.val[subIdx.val]'h).levels = lsIdx ∧
      (s.substs.val[subIdx.val]'h).root.val < s.envs.val.length
  list1Inv : TableInv s.list1 fun _ l lsIdx =>
    ∃ (h : lsIdx.val < s.lists.val.length), (s.lists.val[lsIdx.val]'h).val = [l]
  list2Inv : TableInv s.list2 fun l₁ l₂ lsIdx =>
    ∃ (h : lsIdx.val < s.lists.val.length), (s.lists.val[lsIdx.val]'h).val = [l₁, l₂]
  listIdsInv : HashMapInv s.list_ids fun ls lsIdx =>
    ∃ (h : lsIdx.val < s.lists.val.length), (s.lists.val[lsIdx.val]'h).val = ls.val
  constListsInv : TableInv s.const_lists fun _ e lsIdx =>
    ∃ cname us, t_base.nodes e.val = some (.Const cname us) ∧
      ∃ (h : lsIdx.val < s.lists.val.length)
        (hlen : (s.lists.val[lsIdx.val]'h).val.length = (UniverseArgs.toList us).length),
        ∀ (j : Nat) (hj : j < (UniverseArgs.toList us).length)
          (ps' : List U32) (hnd' : ps'.Nodup) (r : RawLevel ps'.length),
          RawUnivDenotes t_base.srcLevels ps' hnd' ((UniverseArgs.toList us)[j]'hj) r ↔
          RawUnivDenotes (arenaCell s.u.levels) ps' hnd'
            (((s.lists.val[lsIdx.val]'h).val)[j]'(by omega)) r
  completeEnvsInv : TableInv s.complete_envs fun _ env _ =>
    ∃ k sub get, EnvDenotes s env k sub get ∧ ∀ i, i < k → (get i).isSome
  exactVarsInv : HashMapInv s.exact_vars fun e vs =>
    vs.val.Pairwise (·.val < ·.val) ∧ ∀ i : U32, i ∈ vs.val ↔ LooseIn t_base.nodes e i.val
  noLocals : s.locals.val = [] ∧ s.local_ids.contents.entries = []

/-! ### 6. Single-World Cell Facts (Classes (ii)–(iv) and False `props`) -/

def CellEvalFact (W : EvalWorld) (s : Kernel.nbe.Store) (env e v : U32) : Prop :=
  v.val < s.vals.val.length ∧ (∀ d, EnvRigidsBelow s d env → ValRigidsBelow s d v) ∧
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
    (ls : Param ps₀.length → Level W.ps.length) (σ : Subst W.ζ W.ps.length k n)
    (e' : Expr W.ζ ps₀.length k),
    CtxWFR W.E W.K Γ →
    ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' →
    EnvRepOn W s Γ β env ps₀ hnd₀ k ls σ (LooseIn W.nodes e) →
    ∃ r : Expr W.ζ W.ps.length n, RepR W s Γ β v r ∧
      ∀ T, (W.E[Γ] ⊢[W.K] (e'{ls}).subst σ : T) → (W.E[Γ] ⊢[W.K] (e'{ls}).subst σ ≡ r : T)

def CellWhnfFact (W : EvalWorld) (s : Kernel.nbe.Store) (v w : U32) : Prop :=
  w.val < s.vals.val.length ∧ (∀ d, ValRigidsBelow s d v → ValRigidsBelow s d w) ∧
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (e : Expr W.ζ W.ps.length n),
    CtxWFR W.E W.K Γ → RepR W s Γ β v e → (∃ T, W.E[Γ] ⊢[W.K] e : T) →
    ∃ r : Expr W.ζ W.ps.length n, RepR W s Γ β w r ∧
      ∀ T, (W.E[Γ] ⊢[W.K] e : T) → (W.E[Γ] ⊢[W.K] e ≡ r : T)

def CellDomainFact (W : EvalWorld) (s : Kernel.nbe.Store) (v dv : U32) : Prop :=
  dv.val < s.vals.val.length ∧ (∀ d, ValRigidsBelow s d v → ValRigidsBelow s d dv) ∧
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (D : Expr W.ζ W.ps.length n) (B : Expr W.ζ W.ps.length (n + 1)),
    CtxWFR W.E W.K Γ → (RepR W s Γ β v (.forallE D B) ∨ RepR W s Γ β v (.lam D B)) →
    ∃ D' : Expr W.ζ W.ps.length n, RepR W s Γ β dv D' ∧
      ∀ u, (W.E[Γ] ⊢[W.K] D : .sort u) → (W.E[Γ] ⊢[W.K] D ≡ D' : .sort u)

def CellInstFact (W : EvalWorld) (s : Kernel.nbe.Store) (p a res : U32) : Prop :=
  res.val < s.vals.val.length ∧
  (∀ d, ValRigidsBelow s d p → ValRigidsBelow s d a → ValRigidsBelow s d res) ∧
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (D a' : Expr W.ζ W.ps.length n) (B : Expr W.ζ W.ps.length (n + 1)) (u : Level W.ps.length),
    CtxWFR W.E W.K Γ → RepR W s Γ β p (.forallE D B) →
    (W.E[Γ] ⊢[W.K] .forallE D B : .sort u) → (W.E[Γ] ⊢[W.K] a' : D) →
    (RepR W s Γ β a a' ∨
      (a = UNUSED_V ∧
        ((∀ b₁ b₂ : Expr W.ζ W.ps.length n,
          B.subst (Subst.id.extend b₁) = B.subst (Subst.id.extend b₂)) ∨
         ∃ dv env body, slotVal s p = some (.LamType dv env body) ∧ ¬ LooseIn W.nodes body 0))) →
    ∃ R : Expr W.ζ W.ps.length n, RepR W s Γ β res R ∧
      ∀ u', (W.E[Γ] ⊢[W.K] B.subst (Subst.id.extend a') : .sort u') →
        (W.E[Γ] ⊢[W.K] B.subst (Subst.id.extend a') ≡ R : .sort u')

def CellStrongConvFact (W : EvalWorld) (s : Kernel.nbe.Store) (x y : U32) : Prop :=
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (e₁ e₂ T₁ T₂ : Expr W.ζ W.ps.length n),
    CtxWFR W.E W.K Γ → RepR W s Γ β x e₁ → RepR W s Γ β y e₂ →
    (W.E[Γ] ⊢[W.K] e₁ : T₁) → (W.E[Γ] ⊢[W.K] e₂ : T₂) → (W.E[Γ] ⊢[W.K] e₁ ≡ e₂ : T₁)

def CellInferValFact (W : EvalWorld) (s : Kernel.nbe.Store) (v vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧ (∀ d, ValRigidsBelow s d v → ValRigidsBelow s d vt) ∧
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (e T : Expr W.ζ W.ps.length n),
    CtxWFR W.E W.K Γ → RepR W s Γ β v e → (W.E[Γ] ⊢[W.K] e : T) →
    ∃ T' : Expr W.ζ W.ps.length n, RepR W s Γ β vt T' ∧ (W.E[Γ] ⊢[W.K] e : T')

def CellCheckedFact (W : EvalWorld) (s : Kernel.nbe.Store) (v vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧ (∀ d, ValRigidsBelow s d v → ValRigidsBelow s d vt) ∧
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (e : Expr W.ζ W.ps.length n),
    CtxWFR W.E W.K Γ → RepR W s Γ β v e →
    ∃ T' : Expr W.ζ W.ps.length n, RepR W s Γ β vt T' ∧ (W.E[Γ] ⊢[W.K] e : T')

def CellInferOnlyFact (W : EvalWorld) (s : Kernel.nbe.Store) (env e vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧ (∀ d, EnvRigidsBelow s d env → ValRigidsBelow s d vt) ∧
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
    (ls : Param ps₀.length → Level W.ps.length) (σ : Subst W.ζ W.ps.length k n)
    (e' : Expr W.ζ ps₀.length k) (T : Expr W.ζ W.ps.length n),
    CtxWFR W.E W.K Γ →
    ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' →
    EnvRepOn W s Γ β env ps₀ hnd₀ k ls σ (LooseIn W.nodes e) →
    (W.E[Γ] ⊢[W.K] (e'{ls}).subst σ : T) →
    ∃ T' : Expr W.ζ W.ps.length n, RepR W s Γ β vt T' ∧ (W.E[Γ] ⊢[W.K] (e'{ls}).subst σ : T')

def CellInferFullFact (W : EvalWorld) (s : Kernel.nbe.Store) (env e vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧ (∀ d, EnvRigidsBelow s d env → ValRigidsBelow s d vt) ∧
  ∀ {n k : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (σ : Subst W.ζ W.ps.length k n),
    CtxWFR W.E W.K Γ →
    EnvRepOn W s Γ β env W.ps W.hnodup k Level.param σ (LooseIn W.nodes e) →
    EnvTypedOn W Γ σ (LooseIn W.nodes e) →
    ∃ (e' : Expr W.ζ W.ps.length k) (T' : Expr W.ζ W.ps.length n),
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) e e' ∧
      RepR W s Γ β vt T' ∧ (W.E[Γ] ⊢[W.K] e'.subst σ : T') ∧
      (∀ e₂ : Expr W.ζ W.ps.length k,
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) e e₂ →
        (W.E[Γ] ⊢[W.K] e'.subst σ ≡ e₂.subst σ : T'))

/-- Name-keyed constant-type fact (`s.const_types`, `s.const_infer`): claims nothing if `W` does
not resolve `cname`. -/
def CellConstTypeFact (W : EvalWorld) (s : Kernel.nbe.Store) (cname : U32)
    (lsIdx : Kernel.nbe.List) (vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧ ValRigidsBelow s 0 vt ∧
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (occ : Occurrence) (rc : RoleCoord (ζ := W.ζ))
    (ls : List (Level W.ps.length)) (t : Expr W.ζ W.ps.length 0),
    CtxWFR W.E W.K Γ → W.B.resolve cname = some occ → W.B.coord occ = some rc →
    ListDenotes W s lsIdx ls → denoteCoord W.E W.B rc ls = some t →
    ∃ T' : Expr W.ζ W.ps.length n, RepR W s Γ β vt T' ∧ (W.E[Γ] ⊢[W.K] t.wkClosed : T')

def CellConstCheckFact (W : EvalWorld) (s : Kernel.nbe.Store) (cname : U32)
    (lsIdx : Kernel.nbe.List) : Prop := ConstCheckPost W s cname lsIdx

def CellConstLevelListMatches (W : EvalWorld) (s : Kernel.nbe.Store)
    (subKey lsIdx : U32) (us : Option (alloc.vec.Vec U32)) : Prop :=
  (UniverseArgs.toList us = [] → subKey = NONE_U32 ∧ lsIdx = 0#u32) ∧
  ∀ (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (ls₀ : Param ps₀.length → Level W.ps.length),
    SubstDenotes W s subKey ps₀ hnd₀ ls₀ →
    (∀ rawUs, List.Forall₂ (UnivDenotes W.srcLevels ps₀ hnd₀) (UniverseArgs.toList us) rawUs →
      ListDenotes W s lsIdx (rawUs.map (Level.inst ls₀))) ∧
    (subKey = NONE_U32 → ∀ ls', ListDenotes W s lsIdx ls' →
      List.Forall₂ (UnivDenotes W.srcLevels W.ps W.hnodup) (UniverseArgs.toList us) ls')

/-- Name-keyed unfolded-definition fact (`s.unfolded`): claims nothing if `W` does not resolve `cname`. -/
def CellUnfoldedFact (W : EvalWorld) (s : Kernel.nbe.Store) (cname : U32)
    (lsIdx : Kernel.nbe.List) (v : U32) : Prop :=
  v.val < s.vals.val.length ∧ ValRigidsBelow s 0 v ∧
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (occ : Occurrence) (rc : RoleCoord (ζ := W.ζ))
    (ls : List (Level W.ps.length)) (t : Expr W.ζ W.ps.length 0),
    CtxWFR W.E W.K Γ → W.B.resolve cname = some occ → W.B.coord occ = some rc →
    ListDenotes W s lsIdx ls → denoteCoord W.E W.B rc ls = some t →
    ∃ r : Expr W.ζ W.ps.length n, RepR W s Γ β v r ∧
      ∀ T, (W.E[Γ] ⊢[W.K] t.wkClosed : T) → (W.E[Γ] ⊢[W.K] t.wkClosed ≡ r : T)

/-- Name-keyed recursor-rule RHS fact (`s.rules`): claims nothing if `W` does not resolve `recName`. -/
def CellRuleFact (ρ : PhysicalRows) (W : EvalWorld) (s : Kernel.nbe.Store)
    (recName rhs : U32) (lsIdx : Kernel.nbe.List) (v : U32) : Prop :=
  v.val < s.vals.val.length ∧ ValRigidsBelow s 0 v ∧
  ∀ (d : Kernel.env.Decl) (occ : Occurrence) (hnd : d.params.val.Nodup)
    {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (ls : List (Level W.ps.length)) (hlen : ls.length = d.params.val.length)
    (rhs' : Expr W.ζ d.params.val.length 0),
    let lsFun : Param d.params.val.length → Level W.ps.length := fun i => ls[i.val]'(by omega)
    ρ recName = some d → W.B.resolve recName = some occ → CtxWFR W.E W.K Γ →
    ListDenotes W s lsIdx ls →
    ExprDenotes W.E W.K W.B W.nodes W.srcLevels d.params.val hnd .nil (fun _ => none) rhs rhs' →
    ∃ r : Expr W.ζ W.ps.length n, RepR W s Γ β v r ∧
      ∀ T, (W.E[Γ] ⊢[W.K] (rhs'{lsFun}).wkClosed : T) → (W.E[Γ] ⊢[W.K] (rhs'{lsFun}).wkClosed ≡ r : T)

def CellStringTypeFact (W : EvalWorld) (s : Kernel.nbe.Store) (e vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧ ValRigidsBelow s 0 vt ∧
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n)), CtxWFR W.E W.K Γ →
    ∃ (e' T' : Expr W.ζ W.ps.length 0),
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) e e' ∧
      RepR W s Γ β vt T'.wkClosed ∧ (W.E[Γ] ⊢[W.K] e'.wkClosed : T'.wkClosed)

def CellPropTrueFact (W : EvalWorld) (s : Kernel.nbe.Store) (ty : U32) : Prop :=
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (T S : Expr W.ζ W.ps.length n),
    CtxWFR W.E W.K Γ → RepR W s Γ β ty T → (W.E[Γ] ⊢[W.K] T : S) → (W.E[Γ] ⊢[W.K] T : .sort .zero)

/-- Obligation of a `false` entry in `s.props` (`ideas/kernel-refinement.md:48,97`;
`nbe.rs:4235,4256-4266,4280-4282`): **not** a class (v) cell — certifies non-`Prop` sort. -/
def CellPropFalseFact (W : EvalWorld) (s : Kernel.nbe.Store) (ty : U32) : Prop :=
  ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (β : Nat → Option (Var n))
    (T S : Expr W.ζ W.ps.length n),
    CtxWFR W.E W.K Γ → RepR W s Γ β ty T → (W.E[Γ] ⊢[W.K] T : S) →
    ∀ u : Level W.ps.length, (W.E[Γ] ⊢[W.K] T : .sort u) → u ≠ .zero

/-- Name-keyed `s.signatures` fact (Lemma 4): four one-way bit implications; clear bits claim nothing. -/
def CellSignatureFact (ρ : PhysicalRows) (W : EvalWorld) (cname : U32)
    (sig : Kernel.nbe.Signature) : Prop :=
  ∀ (d : Kernel.env.Decl) (occ : Occurrence) (rc : RoleCoord (ζ := W.ζ)),
    ρ cname = some d → W.B.resolve cname = some occ → W.B.coord occ = some rc →
    (∀ k < 64, bitSet64 sig.known k = true →
      ∀ ls t {n} (Γ : Ctx W.ζ W.ps.length 0 n) args (T : Expr W.ζ W.ps.length n),
        args.length = k → CtxWFR W.E W.K Γ → denoteCoord W.E W.B rc ls = some t →
        (W.E[Γ] ⊢[W.K] applySpineExpr t.wkClosed args : T) →
        if bitSet64 sig.proofs k = true then (W.E[Γ] ⊢[W.K] T : .sort .zero)
        else ∀ u, (W.E[Γ] ⊢[W.K] T : .sort u) → u ≠ .zero) ∧
    (∀ k < 64, bitSet64 sig.argument_props k = true →
      ∀ ls t {n} (Γ : Ctx W.ζ W.ps.length 0 n) args D B,
        args.length = k → CtxWFR W.E W.K Γ → denoteCoord W.E W.B rc ls = some t →
        (W.E[Γ] ⊢[W.K] applySpineExpr t.wkClosed args : .forallE D B) →
        (W.E[Γ] ⊢[W.K] D : .sort .zero)) ∧
    (∀ k < 64, bitSet64 sig.absent k = true →
      ∀ ls t {n} (Γ : Ctx W.ζ W.ps.length 0 n)
        (pre : List (Expr W.ζ W.ps.length n)) (a₁ a₂ : Expr W.ζ W.ps.length n)
        (post : List (Expr W.ζ W.ps.length n)) (T : Expr W.ζ W.ps.length n),
        pre.length = k → CtxWFR W.E W.K Γ → denoteCoord W.E W.B rc ls = some t →
        (W.E[Γ] ⊢[W.K] applySpineExpr t.wkClosed (pre ++ a₁ :: post) : T) →
        (W.E[Γ] ⊢[W.K] applySpineExpr t.wkClosed (pre ++ a₂ :: post) : T) →
        (W.E[Γ] ⊢[W.K] applySpineExpr t.wkClosed (pre ++ a₁ :: post) ≡
          applySpineExpr t.wkClosed (pre ++ a₂ :: post) : T))

/-- Name-keyed `s.native` true-verdict fact (`nbe.rs:3289-3309`); `false` is class (v). -/
def CellNativeTrueFact (W : EvalWorld) (cname : U32) : Prop :=
  ∀ (occ : Occurrence) (rc : RoleCoord (ζ := W.ζ)) (t : Expr W.ζ W.ps.length 0),
    W.B.resolve cname = some occ → W.B.coord occ = some rc →
    denoteCoord W.E W.B rc List.nil = some t →
    ∃ (op : Nat → Nat → Nat) (natTy : Expr W.ζ W.ps.length 0) (natLit : Nat → Expr W.ζ W.ps.length 0),
      ∀ {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (a b : Nat),
        CtxWFR W.E W.K Γ →
        (W.E[Γ] ⊢[W.K] (natLit a).wkClosed : natTy.wkClosed) →
        (W.E[Γ] ⊢[W.K] (natLit b).wkClosed : natTy.wkClosed) →
        (W.E[Γ] ⊢[W.K] .app (.app t.wkClosed (natLit a).wkClosed) (natLit b).wkClosed : natTy.wkClosed) →
        (W.E[Γ] ⊢[W.K] .app (.app t.wkClosed (natLit a).wkClosed) (natLit b).wkClosed ≡
          (natLit (op a b)).wkClosed : natTy.wkClosed)

/-! ### 7. Conjuncts 2, 3, 4 and `StoreInvStatic` (`ideas/kernel-refinement.md:48`) -/

/-- Conjunct 2: every name in the footprint of any key, value, or env in `s` has a row in `ρ`. -/
structure StoreFootprintInRows (ρ : PhysicalRows) (g : GenContext) (t_base : FrozenArenas)
    (s : Kernel.nbe.Store) : Prop where
  valsFoot : ∀ (v : U32), v.val < s.vals.val.length →
    ∀ n, Footprint ρ g t_base.nodes s (.val v) n → (ρ n).isSome
  envsFoot : ∀ (env : U32), env.val < s.envs.val.length →
    ∀ n, Footprint ρ g t_base.nodes s (.env env) n → (ρ n).isSome
  evalKeysFoot : TableInv s.eval fun env e _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.envTerm env e) n → (ρ n).isSome
  constsKeysFoot : TableInv s.consts fun _ e _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.term e) n → (ρ n).isSome
  literalsKeysFoot : HashMapInv s.literals fun e _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.term e) n → (ρ n).isSome
  inferKeysFoot : TableInv s.infer fun env e _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.envTerm env e) n → (ρ n).isSome
  constInferKeysFoot : TableInv s.const_infer fun _ e _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.term e) n → (ρ n).isSome
  constTypesKeysFoot : HashMapInv s.const_types fun k _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.name k.1) n → (ρ n).isSome
  unfoldedKeysFoot : HashMapInv s.unfolded fun k _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.name k.1) n → (ρ n).isSome
  rulesKeysFoot : HashMapInv s.rules fun k _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.nameTerm k.1 k.2.1) n → (ρ n).isSome
  headsKeysFoot : TableInv s.heads fun cname _ _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.name cname) n → (ρ n).isSome
  stringTypesKeysFoot : HashMapInv s.string_types fun k _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.term k.1) n → (ρ n).isSome
  signaturesKeysFoot : HashMapInv s.signatures fun cname _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.name cname) n → (ρ n).isSome
  nativeKeysFoot : HashMapInv s.native fun cname _ =>
    ∀ n, Footprint ρ g t_base.nodes s (.name cname) n → (ρ n).isSome

/-- Conjunct 3: for every occupied cell `(K, v)` whose `v` is a value or env, `names(v) ⊆ foot(K)`. -/
structure StoreClosedOutputs (ρ : PhysicalRows) (g : GenContext) (t_base : FrozenArenas)
    (s : Kernel.nbe.Store) : Prop where
  evalClosed : TableInv s.eval fun env e v =>
    ∀ c, ValNames t_base.nodes s v c → Footprint ρ g t_base.nodes s (.envTerm env e) c
  constsClosed : TableInv s.consts fun _ e v =>
    ∀ c, ValNames t_base.nodes s v c → Footprint ρ g t_base.nodes s (.term e) c
  literalsClosed : HashMapInv s.literals fun e v =>
    ∀ c, ValNames t_base.nodes s v c → Footprint ρ g t_base.nodes s (.term e) c
  whnfOrDomainClosed : ∀ v : U32, (hv : v.val < s.vals.val.length) →
    (s.vals.val[v.val]'hv).whnf_or_domain ≠ NONE_U32 →
    ∀ c, ValNames t_base.nodes s (s.vals.val[v.val]'hv).whnf_or_domain c →
      Footprint ρ g t_base.nodes s (.val v) c
  redClosed : ∀ v : U32, (hv : v.val < s.vals.val.length) →
    (s.vals.val[v.val]'hv).red ≠ NONE_U32 → (s.vals.val[v.val]'hv).red ≠ STUCK_U32 →
    ∀ c, ValNames t_base.nodes s (s.vals.val[v.val]'hv).red c → Footprint ρ g t_base.nodes s (.val v) c
  instsClosed : LossyInv s.insts fun p a res =>
    ∀ c, ValNames t_base.nodes s res c → Footprint ρ g t_base.nodes s (.valPair p a) c
  constTypesClosed : HashMapInv s.const_types fun k vt =>
    ∀ c, ValNames t_base.nodes s vt c → Footprint ρ g t_base.nodes s (.name k.1) c
  unfoldedClosed : HashMapInv s.unfolded fun k v =>
    ∀ c, ValNames t_base.nodes s v c → Footprint ρ g t_base.nodes s (.name k.1) c
  rulesClosed : HashMapInv s.rules fun k v =>
    ∀ c, ValNames t_base.nodes s v c → Footprint ρ g t_base.nodes s (.nameTerm k.1 k.2.1) c
  inferClosed : TableInv s.infer fun env e p =>
    ∀ c, ValNames t_base.nodes s p.1 c → Footprint ρ g t_base.nodes s (.envTerm env e) c
  constInferClosed : TableInv s.const_infer fun _ e entry =>
    ∀ c, ValNames t_base.nodes s entry.1 c → Footprint ρ g t_base.nodes s (.term e) c
  typesClosed : HashMapInv s.types fun v vt =>
    ∀ c, ValNames t_base.nodes s vt c → Footprint ρ g t_base.nodes s (.val v) c
  checkedClosed : TableInv s.checked fun v _ vt =>
    ∀ c, ValNames t_base.nodes s vt c → Footprint ρ g t_base.nodes s (.val v) c
  stringTypesClosed : HashMapInv s.string_types fun k vt =>
    ∀ c, ValNames t_base.nodes s vt c → Footprint ρ g t_base.nodes s (.term k.1) c
  headsClosed : TableInv s.heads fun cname _ v =>
    ∀ c, ValNames t_base.nodes s v c → Footprint ρ g t_base.nodes s (.name cname) c
  sparseKeysClosed : TableInv s.sparse_keys fun env e env' =>
    ∀ c, EnvNames t_base.nodes s env' c → Footprint ρ g t_base.nodes s (.envTerm env e) c
  sparseEnvsClosed : HashMapInv s.sparse_envs fun k env' =>
    ∀ c, EnvNames t_base.nodes s env' c →
      Footprint ρ g t_base.nodes s (.valList (k.2.val.map Prod.snd)) c

/-- Conjunct 4: for every occupied cell `(K, v)` and every `W` agreeing at `K`, the inventory's
fact holds in `W`. Class (v) (`unequal`, `incongruent`, `STUCK_U32`, `some false` in `closed`,
clear `signatures` bits, `false` in `native`) claims nothing; false `props` keeps `CellPropFalseFact`.
Replaces `CachesInv W s` on the primary path. -/
structure CachesInvStatic (ρ : PhysicalRows) (g : GenContext) (t_base : FrozenArenas)
    (s : Kernel.nbe.Store) : Prop where
  levelEqsInv : HashMapInv s.level_eqs fun p b =>
    p.1.val < arenaLen s.u.levels ∧ p.2.val < arenaLen s.u.levels ∧
    (b = true → ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u₁ u₂ : Level ps'.length),
      UnivDenotes (arenaCell s.u.levels) ps' hnd' p.1 u₁ →
      UnivDenotes (arenaCell s.u.levels) ps' hnd' p.2 u₂ → u₁ = u₂)
  evalInv : TableInv s.eval fun env e v =>
    ∀ W, WorldAgrees ρ g t_base s (.envTerm env e) W → CellEvalFact W s env e v
  constsInv : TableInv s.consts fun sub e v =>
    ∀ env : U32, (∃ (he : env.val < s.envs.val.length), (s.envs.val[env.val]'he).subst = sub) →
      ∀ W, WorldAgrees ρ g t_base s (.term e) W → CellEvalFact W s env e v
  literalsInv : HashMapInv s.literals fun e v =>
    ∀ W, WorldAgrees ρ g t_base s (.term e) W → CellEvalFact W s ROOT_ENV e v
  whnfOrDomainInv : ∀ v : U32, (hv : v.val < s.vals.val.length) →
    (s.vals.val[v.val]'hv).whnf_or_domain ≠ NONE_U32 →
    ∀ W, WorldAgrees ρ g t_base s (.val v) W →
      match (s.vals.val[v.val]'hv).val with
      | .Neutral _ _ => CellWhnfFact W s v (s.vals.val[v.val]'hv).whnf_or_domain
      | .Lam _ _ _ | .Pi _ _ _ | .LamType _ _ _ => CellDomainFact W s v (s.vals.val[v.val]'hv).whnf_or_domain
      | _ => True
  redInv : ∀ v : U32, (hv : v.val < s.vals.val.length) →
    (s.vals.val[v.val]'hv).red ≠ NONE_U32 → (s.vals.val[v.val]'hv).red ≠ STUCK_U32 →
    ∀ W, WorldAgrees ρ g t_base s (.val v) W → CellWhnfFact W s v (s.vals.val[v.val]'hv).red
  instsInv : LossyInv s.insts fun p a res =>
    ∀ W, WorldAgrees ρ g t_base s (.valPair p a) W → CellInstFact W s p a res
  constTypesInv : HashMapInv s.const_types fun k vt =>
    ∀ W, WorldAgrees ρ g t_base s (.name k.1) W → CellConstTypeFact W s k.1 k.2 vt
  unfoldedInv : HashMapInv s.unfolded fun k v =>
    ∀ W, WorldAgrees ρ g t_base s (.name k.1) W → CellUnfoldedFact W s k.1 k.2 v
  rulesInv : HashMapInv s.rules fun k v =>
    ∀ W, WorldAgrees ρ g t_base s (.nameTerm k.1 k.2.1) W → CellRuleFact ρ W s k.1 k.2.1 k.2.2 v
  typesInv : HashMapInv s.types fun v vt =>
    ∀ W, WorldAgrees ρ g t_base s (.val v) W → CellInferValFact W s v vt
  checkedInv : TableInv s.checked fun v stamp vt =>
    (stamp ≠ 0#u32 → stamp ≠ ANY_SCOPE → ∃ k, (k, stamp) ∈ s.scopes.contents.entries) ∧
    ∀ W, WorldAgreesStamped ρ g t_base s (.val v) stamp W → CellCheckedFact W s v vt
  stringTypesInv : HashMapInv s.string_types fun k vt =>
    (k.2 ≠ 0#u32 → k.2 ≠ ANY_SCOPE → ∃ sc, (sc, k.2) ∈ s.scopes.contents.entries) ∧
    ∀ W, WorldAgreesStamped ρ g t_base s (.term k.1) k.2 W → CellStringTypeFact W s k.1 vt
  propsInv : HashMapInv s.props fun ty b =>
    ∀ W, WorldAgrees ρ g t_base s (.val ty) W →
      if b then CellPropTrueFact W s ty else CellPropFalseFact W s ty
  closedInv : ∀ (v : U32) (hv : v.val < s.closed.val.length),
    s.closed.val[v.val]'hv = some true → ValRigidsBelow s 0 v
  inferInv : TableInv s.infer fun env e p =>
    (p.2 ≠ 0#u32 → p.2 ≠ ANY_SCOPE → ∃ k, (k, p.2) ∈ s.scopes.contents.entries) ∧
    (∀ W, WorldAgrees ρ g t_base s (.envTerm env e) W → CellInferOnlyFact W s env e p.1) ∧
    (∀ W, WorldAgreesStamped ρ g t_base s (.envTerm env e) p.2 W → CellInferFullFact W s env e p.1)
  constInferInv : TableInv s.const_infer fun subKey e entry =>
    ∃ cname us, t_base.nodes e.val = some (.Const cname us) ∧
      (entry.2.2 ≠ 0#u32 → ∃ k, (k, entry.2.2) ∈ s.scopes.contents.entries) ∧
      (∀ W, WorldAgrees ρ g t_base s (.term e) W →
        CellConstLevelListMatches W s subKey entry.2.1 us ∧
        CellConstTypeFact W s cname entry.2.1 entry.1) ∧
      (entry.2.2 ≠ 0#u32 →
        ∀ W, WorldAgreesStamped ρ g t_base s (.term e) entry.2.2 W →
          CellConstCheckFact W s cname entry.2.1)
  equalInv : ∀ idx : Fin 2,
    TableInv (s.equal.val[idx.val]'(by rw [s.equal.property]; exact idx.isLt)) fun x y _ =>
      ∀ W, WorldAgrees ρ g t_base s (.valPair x y) W → CellStrongConvFact W s x y
  headsInv : TableInv s.heads fun cname lsIdx v =>
    ∃ d, ρ cname = some d ∧ slotVal s v = some (.Neutral (.Const cname lsIdx (classOfDecl d)) 0#u32)
  signaturesInv : HashMapInv s.signatures fun cname sig =>
    ∀ W, WorldAgrees ρ g t_base s (.name cname) W → CellSignatureFact ρ W cname sig
  nativeInv : HashMapInv s.native fun cname b =>
    b = true → ∀ W, WorldAgrees ρ g t_base s (.name cname) W → CellNativeTrueFact W cname

/-- Static-footprint store invariant `StoreInvStatic ρ g t_base s` (`ideas/kernel-refinement.md:48`):
four conjuncts with no logical world `W`. Replaces `StoreInv W s` on the primary path (`StoreInv`
stays for the line 46 reset fallback). -/
structure StoreInvStatic (ρ : PhysicalRows) (g : GenContext) (t_base : FrozenArenas)
    (s : Kernel.nbe.Store) : Prop where
  core : StoreCoreStatic t_base s
  footInRows : StoreFootprintInRows ρ g t_base s
  closedOutputs : StoreClosedOutputs ρ g t_base s
  caches : CachesInvStatic ρ g t_base s

/-! ### 8. Static Engine Invariant (`EngineWFStatic`) and Caller Premises (`CallerPremises`) -/

/-- World-free engine well-formedness (`EngineWFStatic`). Replaces `EngineWF W en` on the primary
path so a declaration job preserves `StoreInvStatic` even when an earlier batch row is ill-typed. -/
structure EngineWFStatic (ρ : PhysicalRows) (g : GenContext) (t_base : FrozenArenas)
    (en : Kernel.nbe.Engine) : Prop where
  store : StoreInvStatic ρ g t_base en.s
  rowsAgree : ∀ n, PhysicalRows.ofEnv en.env n = ρ n
  contextNonLive : en.context.live = false
  contextAgree : GenContext.ofContext en.context = g
  generationMatch : en.s.generation = some g.generation
  nodesArenaWF : InMemoryArenaWF en.t.scope.nodes
  metaArenaWF : InMemoryArenaWF en.t.scope.meta
  nodesMetaLenEq : arenaLen en.t.scope.nodes = arenaLen en.t.scope.meta
  srcLevelsWF : LevelArenaWF en.t.u.levels
  nodesLevelsWF : NodesLevelsWF en.t
  baseExt : FrozenArenasExtends t_base (FrozenArenas.ofTerms en.t)
  nodesAgree : ∀ i, i < en.nodes.val.length → en.nodes.val[i]? = arenaCell en.t.scope.nodes i
  metaAgree : ∀ i, i < en.meta.val.length → en.meta.val[i]? = arenaCell en.t.scope.meta i
  metaWF : MetaWFStatic t_base
  scopeValid : en.scope ≠ 0#u32 ∧ en.scope ≠ ANY_SCOPE ∧
    ∃ partial_, ScopeMatches en.s en.scope en.params.val en.unsafe_ partial_
  noTrial : en.first_trial_env = NONE_U32
  noLocals : en.locals.val = []

/-- Block-uniform safety (`ideas/kernel-refinement.md:48` at `61f10b1583`): all rows of one
inductive block carry one `unsafe_` flag (enforced by installer; **Open** for replay in
`validate_inductive_links`). -/
def BlockUniformSafety (ρ : PhysicalRows) : Prop :=
  (∀ n d p i ctors rec refl nst all res idx,
    ρ n = some d → d.kind = .Inductive p i ctors rec refl nst all res idx →
    (∀ m ∈ all.val, ∀ dm, ρ m = some dm → dm.unsafe_ = d.unsafe_) ∧
    (∀ c ∈ ctors.val, ∀ dc, ρ c = some dc → dc.unsafe_ = d.unsafe_)) ∧
  (∀ n d ind p f di,
    ρ n = some d → d.kind = .Constructor ind p f → ρ ind = some di → d.unsafe_ = di.unsafe_) ∧
  (∀ n d p i mot min rules k ind di,
    ρ n = some d → d.kind = .Recursor p i mot min rules k ind → ρ ind = some di →
    d.unsafe_ = di.unsafe_)

/-- Caller premises for job `i` under the end statement (`ideas/kernel-refinement.md:48` at
`61f10b1583`), replacing `NoFutureRefs`. -/
structure CallerPremises (ρ : PhysicalRows) (g : GenContext) (t_base : FrozenArenas)
    (installedBefore : U32 → Prop) (jobTerms : List U32) (W_i : EvalWorld) : Prop where
  jobTermsInstalled : ∀ e ∈ jobTerms, ∀ n, TermNames t_base.nodes e n → installedBefore n
  rowEdgesInstalled : ∀ n m, installedBefore n → RowEdge ρ t_base.nodes n m → installedBefore m
  blockUniform : BlockUniformSafety ρ
  spellingsInstalled : ∀ n, g.Resolved n → installedBefore n
  declSound : RowDeclSound W_i ρ
  resolvesSafeBefore : ∀ n d, installedBefore n → ρ n = some d → RowSafe d →
    ∃ occ, W_i.B.resolve n = some occ
  spellingsAgree : ∀ i : Fin 120,
    let sp := fixedSpelling i
    match g.resolve i with
    | none => W_i.B.support sp = none
    | some n =>
      match ρ n with
      | some d =>
        if d.unsafe_ = false ∧ d.partial = false then
          ∃ occ, W_i.B.resolve n = some occ ∧ W_i.B.support sp = some occ
        else W_i.B.support sp = none
      | none => W_i.B.support sp = none
  nodesAgree : ∀ i nd, t_base.nodes i = some nd → W_i.nodes i = some nd
  metaAgree : ∀ i md, t_base.meta i = some md → W_i.meta i = some md
  srcLevelsAgree : ∀ i lv, t_base.srcLevels i = some lv → W_i.srcLevels i = some lv

/-! ### 9. Owed and Open Obligations (a)–(e) (`ideas/kernel-refinement.md:18` at `61f10b1583`)

Stated as standalone named obligations, **never** folded into `StoreInvStatic`. -/

structure RunReadTrace where
  envLookups : List U32
  defValueReads : List U32
  usedEnvNameMap : Bool
  fullCheckDeps : List U32

/-- **Obligation (a) — Read set** (`ideas/kernel-refinement.md:18` at `61f10b1583`; **Open**).
`safeFullCheckOk` is of the operation returning `Ok` (`projection_type` owner untested at pin). -/
structure ReadSetObligation (ρ : PhysicalRows) (g : GenContext) (t_base : FrozenArenas)
    (en : Kernel.nbe.Engine) (K : KeyDescriptor) (returnedOk : Bool)
    (tr : RunReadTrace) : Prop where
  lookupsInFoot : ∀ n ∈ tr.envLookups, Footprint ρ g t_base.nodes en.s K n ∧ (ρ n).isSome
  defValuesSafe : ∀ n ∈ tr.defValueReads,
    ∃ d val hints, ρ n = some d ∧ d.kind = .Definition val hints ∧ RowSafe d
  spellingsViaContextOnly : en.context.live = false ∧ tr.usedEnvNameMap = false
  safeFullCheckOk : returnedOk = true → en.unsafe_ = false →
    ∀ n ∈ tr.fullCheckDeps, ∃ d, ρ n = some d ∧ RowSafe d

/-- **Obligation (b) — Closed outputs and monotone footprints** (`ideas/kernel-refinement.md:18`;
**Open**), including trail stamping in `whnf_walk` (`nbe.rs:3083-3105`) and `conv` (`4647-4665`). -/
structure ClosedOutputsObligation (ρ : PhysicalRows) (g : GenContext) (t_base : FrozenArenas)
    (s s' : Kernel.nbe.Store) (K : KeyDescriptor)
    (returnedVals : List U32) (returnedEnvs : List U32)
    (formedSubKeys : List KeyDescriptor) (stampedChain : List KeyDescriptor) : Prop where
  valsClosed : ∀ v ∈ returnedVals, ∀ c,
    ValNames t_base.nodes s' v c → Footprint ρ g t_base.nodes s K c
  envsClosed : ∀ env ∈ returnedEnvs, ∀ c,
    EnvNames t_base.nodes s' env c → Footprint ρ g t_base.nodes s K c
  subKeysMono : ∀ K' ∈ formedSubKeys, ∀ c,
    Footprint ρ g t_base.nodes s' K' c → Footprint ρ g t_base.nodes s K c
  chainStampedMono : ∀ (i j : Nat) (hi : i < stampedChain.length) (hj : j < stampedChain.length),
    i ≤ j → ∀ c,
      Footprint ρ g t_base.nodes s' (stampedChain[j]'hj) c →
      Footprint ρ g t_base.nodes s' (stampedChain[i]'hi) c

/-- The twelve tables `ReductionCheckpoint` does not save (`nbe/reduction.rs:88-149`):
`u`, `level_eqs`, `imported`, `lists`, `list1`, `list2`, `list_ids`, `const_lists`, `scopes`,
`last_scope`, `native`, `signatures`. None holds a `V`, `EnvId`, or `Subst` handle. -/
structure TwelveUnsavedExtend (s₀ s₁ : Kernel.nbe.Store) : Prop where
  uExt : ArenaExtends s₀.u.levels s₁.u.levels
  levelEqsExt : ∀ k v, (k, v) ∈ s₀.level_eqs.contents.entries → (k, v) ∈ s₁.level_eqs.contents.entries
  importedExt : ∀ i (hi : i < s₀.imported.slots.val.length),
    (s₀.imported.slots.val[i]'hi).key ≠ EMPTY_KEY →
    ∃ (j : Nat) (hj : j < s₁.imported.slots.val.length),
      (s₁.imported.slots.val[j]'hj).key = (s₀.imported.slots.val[i]'hi).key ∧
      (s₁.imported.slots.val[j]'hj).value = (s₀.imported.slots.val[i]'hi).value
  listsLen : s₀.lists.val.length ≤ s₁.lists.val.length
  listsSame : ∀ i (hi : i < s₀.lists.val.length), s₁.lists.val[i]'(Nat.lt_of_lt_of_le hi listsLen) = s₀.lists.val[i]'hi
  scopesExt : ∀ k v, (k, v) ∈ s₀.scopes.contents.entries → (k, v) ∈ s₁.scopes.contents.entries
  nativeExt : ∀ k v, (k, v) ∈ s₀.native.contents.entries → (k, v) ∈ s₁.native.contents.entries
  signaturesExt : ∀ k v, (k, v) ∈ s₀.signatures.contents.entries → (k, v) ∈ s₁.signatures.contents.entries

/-- **Obligation (c) — Partial discards** (`ideas/kernel-refinement.md:18`; **Open**):
`scoped_whnf` rollback + single prefix WHNF edge, non-rollback `trial_evals` commit into `eval`,
and `clear`/`release_values` keeping `signatures`, `native`, and `generation` alone. -/
structure PartialDiscardsObligation (ρ : PhysicalRows) (g : GenContext)
    (t_base : FrozenArenas) : Prop where
  rollbackPres : ∀ (s₀ s_trial s_restored : Kernel.nbe.Store) (v out : U32),
    StoreInvStatic ρ g t_base s₀ → StoreExtends s₀ s_trial → StoreInvStatic ρ g t_base s_trial →
    v.val < s₀.vals.val.length → out.val < s₀.vals.val.length →
    TwelveUnsavedExtend s₀ s_restored → s_restored.vals.val.length = s₀.vals.val.length →
    (∀ W, WorldAgrees ρ g t_base s_trial (.val v) W → CellWhnfFact W s_trial v out) →
    (∀ c, ValNames t_base.nodes s_trial out c → Footprint ρ g t_base.nodes s_trial (.val v) c) →
    StoreInvStatic ρ g t_base s_restored
  commitPres : ∀ (s s' : Kernel.nbe.Store) (evs : List Kernel.nbe.reduction.Evaluation),
    StoreInvStatic ρ g t_base s →
    (∀ ev ∈ evs, ev.env ≠ NONE_U32 →
      (∀ W, WorldAgrees ρ g t_base s (.envTerm ev.env ev.expr) W →
        CellEvalFact W s ev.env ev.expr ev.value) ∧
      (∀ c, ValNames t_base.nodes s ev.value c →
        Footprint ρ g t_base.nodes s (.envTerm ev.env ev.expr) c)) →
    (∀ env e v,
      (∃ (i : Nat) (hi : i < s'.eval.slots.val.length),
        let sl := s'.eval.slots.val[i]'hi
        sl.key ≠ EMPTY_KEY ∧ slotKey0 sl = env ∧ slotKey1 sl = e ∧ sl.value = v) →
      (∃ (i : Nat) (hi : i < s.eval.slots.val.length),
        let sl := s.eval.slots.val[i]'hi
        sl.key ≠ EMPTY_KEY ∧ slotKey0 sl = env ∧ slotKey1 sl = e ∧ sl.value = v) ∨
      (∃ ev ∈ evs, ev.env = env ∧ ev.expr = e ∧ ev.value = v ∧ ev.env ≠ NONE_U32)) →
    StoreInvStatic ρ g t_base s'
  clearAndReleasePres : ∀ (s s' : Kernel.nbe.Store),
    StoreInvStatic ρ g t_base s →
    (Kernel.nbe.Store.clear s = Result.ok s' ∨ Kernel.nbe.Store.release_values s = Result.ok s') →
    s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation ∧
    StoreInvStatic ρ g t_base s'

/-- **Obligation (d) — Frozen ids only** (`ideas/kernel-refinement.md:18`; **Open**):
every term/level id entering a key or stored value lies below `(t_base.nodesLen, t_base.levelsLen)`;
read-back and `export_level` run only on the mismatch error exit (store dropped afterward). -/
structure FrozenIdsObligation (t_base : FrozenArenas) (s : Kernel.nbe.Store) : Prop where
  valsFrozen : ∀ i (hi : i < s.vals.val.length),
    match (s.vals.val[i]'hi).val with
    | .Lam dom _ body | .Pi dom _ body => dom.val < t_base.nodesLen ∧ body.val < t_base.nodesLen
    | .LamType _ _ body => body.val < t_base.nodesLen
    | .Str e => e.val < t_base.nodesLen
    | _ => True
  importedFrozen : TableInv s.imported fun _ srcL _ => srcL.val < t_base.levelsLen
  constListsFrozen : TableInv s.const_lists fun _ e _ => e.val < t_base.nodesLen
  evalFrozen : TableInv s.eval fun _ e _ => e.val < t_base.nodesLen
  constsFrozen : TableInv s.consts fun _ e _ => e.val < t_base.nodesLen
  inferFrozen : TableInv s.infer fun _ e _ => e.val < t_base.nodesLen
  constInferFrozen : TableInv s.const_infer fun _ e _ => e.val < t_base.nodesLen
  literalsFrozen : HashMapInv s.literals fun e _ => e.val < t_base.nodesLen
  stringTypesFrozen : HashMapInv s.string_types fun k _ => k.1.val < t_base.nodesLen
  rulesFrozen : HashMapInv s.rules fun k _ => k.2.1.val < t_base.nodesLen
  exactVarsFrozen : HashMapInv s.exact_vars fun e _ => e.val < t_base.nodesLen

/-- **Obligation (e) — Term and level stability** (`ideas/kernel-refinement.md:18`; **Open**,
storage lifecycle obligation — **not** on the engine). False on the export reader at `9f5a5d8b4d`
where per-record rewind frees `Inductive.result`/`index` level ids. -/
structure TermLevelStabilityObligation
    (t₁ t₂ : FrozenArenas) (ρ₁ ρ₂ : PhysicalRows)
    (pooledStores₂ : List (FrozenArenas × Kernel.nbe.Store)) : Prop where
  pooledStable : ∀ entry ∈ pooledStores₂,
    (∀ i, i < entry.1.nodesLen → t₂.nodes i = entry.1.nodes i) ∧
    (∀ i, i < entry.1.levelsLen → t₂.srcLevels i = entry.1.srcLevels i)
  installedRowsStable : ∀ n d, ρ₁ n = some d → ρ₂ n = some d →
    (∀ e, (e = d.ty ∨ (∃ v h, d.kind = .Definition v h ∧ e = v) ∨
        (∃ p i mot min rules k ind r, d.kind = .Recursor p i mot min rules k ind ∧
          r ∈ rules.val ∧ e = r.rhs)) →
      e.val < t₁.nodesLen → t₂.nodes e.val = t₁.nodes e.val) ∧
    (∀ p i ctors rec refl nst all res idx,
      d.kind = .Inductive p i ctors rec refl nst all res idx →
      (res.val < t₁.levelsLen → t₂.srcLevels res.val = t₁.srcLevels res.val) ∧
      (idx.val < t₁.levelsLen → t₂.srcLevels idx.val = t₁.srcLevels idx.val))

end Probe
