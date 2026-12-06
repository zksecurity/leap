module

public import LeapRefinement.EndStatement.Journal
public import Metalean.Checker.Value.PartialHead
public import Metalean.Checker.Value.Projection
public import Metalean.Checker.Value.RawSound

/-!
# End statement §2: Reading Rust syntax into `Metalean`

Transcribes `ideas/kernel-end-statement.md` §§2.1–2.3 (`NameKeyDenotes`, `RoleCoord`,
`IndBlockDecor`, `BindingTable`, `ReadScope`, `World`, `RawUnivDenotes`, `UnivDenotes`,
`LocalTele`, `recrHeadSpecWithPerm`, `denoteCoord`, named literal expansions `C/N/L/S`,
`liftFree`, `StageOwnerOK`, `splitFields`, `ExprDenotes`, `TypedRead`) for M1–M3.

`publicCaseTele`, `publicRecrTele`, and `recrHeadSpecWithPerm` build IH types directly from
`Ctor.ihType` / `AuxCtor.ihType` via `Ctx.ofTypes` and `Fin.decodeSigma`, with no dummy terms
or `Option`/`.getD` fallbacks.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory

/-! ### UTF-8 / BigUint / UniverseArgs surface adapters -/

/-- Exact nonnegative natural value of a `num_bigint::BigUint` (`BigUint.val` in `TypesExternal`). -/
def BigUint.toNat (k : BigUint) : Nat := k.val

/-! ### §2.1 Names, occurrences, and role-coordinate bindings -/

/-- Undecorated public logical coordinate in `E : Env ζ`: identifies the exact entry head and
component ordinal, without decorations (`onlyProp`, `Perm`) that could bypass injectivity. -/
inductive RoleCoord {ζ : Sigs} : Type where
  | const (kind : ConstKind) (nlevels : Nat) (η : Head ζ (.const kind nlevels))
  | ind {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  | ctor {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
  | recr {ι : IndSig} (η : Head ζ (.inductive ι)) (s : ι.SortIdx)
  | quotTy (η : Head ζ .quot)
  | quotMk (η : Head ζ .quot)
  | quotLift (η : Head ζ .quot)
  | quotInd (η : Head ζ .quot)

/-- Entry position of the underlying logical head for every role constructor (§2.1). -/
def RoleCoord.entryIndex {ζ : Sigs} : RoleCoord (ζ := ζ) → Nat
  | .const _ _ η => η.position
  | .ind η _ => η.position
  | .ctor η _ _ => η.position
  | .recr η _ => η.position
  | .quotTy η => η.position
  | .quotMk η => η.position
  | .quotLift η => η.position
  | .quotInd η => η.position

/-- Per-inductive-block public decoration data (one fixed set per `η : Head ζ (.inductive ι)`,
shared coherently across all constructors and recursors of that block). -/
structure IndBlockDecor {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) where
  ctorPerm : (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) → Perm (ι.allCtorArity s c)
  srcFields : (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) →
              Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity s c)
  onlyProp : Bool

/-- `pre` includes the known private `PUnit` seed (§2.1).
`resolve` and `support` are tied to the physical captured arena and cut placements by
`ScopeResolveEq` in `Realizes.lean`. -/
structure BindingTable {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as) where
  resolve : U32 → Option Occurrence
  coord : Occurrence → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ o₁ o₂ rc, coord o₁ = some rc → coord o₂ = some rc → o₁ = o₂
  seedPriv : ∀ o rc, coord o = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position
  support : Lean.Name → Option Occurrence

/-- Private formation stage kind for a `ReadScope` (§2.1, §3.2). -/
inductive FormationStage where
  | completed
  | familyStage
  | ctorStage
  | recRuleZeroStage
  deriving DecidableEq, Repr

/-- Captured M1–M3 read scope: epoch, event index, captured physical arenas, and stage (§2.1). -/
structure ReadScope where
  epoch : InputId
  eventIdx : Nat
  arenas : CapturedArenas
  stage : FormationStage

/-- Logical world at a history cut: seed environment extending `punitEnv`, endpoint environment `E`
extending `seedEnv`, and scope-indexed `BindingTable`s (§2.1). -/
structure World where
  ζseed : Sigs
  ζ : Sigs
  seedEnv : Env ζseed
  E : Env ζ
  seedFromPUnit : Env.Prefix punitEnv seedEnv
  aboveSeed : Env.Prefix seedEnv E
  atScope : ReadScope → BindingTable E (Env.Prefix.trans seedFromPUnit aboveSeed)

/-! ### §2.3 Let-bearing local telescopes (`LocalTele`), `denoteCoord`, literals, `ExprDenotes` -/

/-- Local telescope with genuine variables (`snocVar`) and local definitions (`snocLet`),
mapping `n` source binders into a variable-only `Metalean` context `toCtx : Ctx ζ ℓ 0 m`
via the simultaneous let-substitution `letSubst : Subst ζ ℓ n m`. -/
inductive LocalTele (ζ : Sigs) (ℓ : Nat) : (n m : Nat) → Type where
  | nil : LocalTele ζ ℓ 0 0
  | snocVar {n m} (Ξ : LocalTele ζ ℓ n m) (A : Expr ζ ℓ n) : LocalTele ζ ℓ (n + 1) (m + 1)
  | snocLet {n m} (Ξ : LocalTele ζ ℓ n m) (A v : Expr ζ ℓ n) : LocalTele ζ ℓ (n + 1) m

def LocalTele.letSubst {ζ : Sigs} {ℓ n m : Nat} : LocalTele ζ ℓ n m → Subst ζ ℓ n m
  | .nil           => Fin.elim0
  | .snocVar Ξ _   => Subst.lift Ξ.letSubst
  | .snocLet Ξ _ v => Subst.extend Ξ.letSubst (v.subst Ξ.letSubst)

def LocalTele.toCtx {ζ : Sigs} {ℓ n m : Nat} : LocalTele ζ ℓ n m → Ctx ζ ℓ 0 m
  | .nil           => .nil
  | .snocVar Ξ A   => Ξ.toCtx.snoc (A.subst Ξ.letSubst)
  | .snocLet Ξ _ _ => Ξ.toCtx

/-- Convert an exact-length list into a `Fin n`-indexed function, or `none` on arity mismatch. -/
def listToFinFun {α : Type} (xs : List α) (n : Nat) : Option (Fin n → α) :=
  if h : xs.length = n then
    some fun i => xs[i.val]'(by omega)
  else
    none

/-- Pre-IH type of core IH index `f` for primary or auxiliary constructor `(s, c)`, living at
depth `n + allCtorNfields + allCtorNrecFields` (before any IH binders are introduced). -/
def allIhType {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    Expr ζ ℓ (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c) :=
  let I := (E.get η).block
  match s with
  | .inl s₀ => (I.ctors s₀ c).ihType η ls ps ms f
  | .inr a  => ((I.auxSorts a).ctors c).ihType η ls ps ms f

/-- Canonical public IH permutation for constructor `(s, c)`: sorts core IH indices
`f : Fin (ι.allCtorNIhs s c)` in increasing order of their public field positions
`(d.ctorPerm s c).toLean (ι.allCtorIhFieldPos s c f)` (breaking ties stably by `f.val`). -/
def publicIhOrder {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (d : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    List (Fin (ι.allCtorNIhs s c)) :=
  (List.finRange (ι.allCtorNIhs s c)).mergeSort fun f₁ f₂ =>
    let p₁ := ((d.ctorPerm s c).toLean (ι.allCtorIhFieldPos s c f₁)).val
    let p₂ := ((d.ctorPerm s c).toLean (ι.allCtorIhFieldPos s c f₂)).val
    p₁ < p₂ || (p₁ == p₂ && f₁.val ≤ f₂.val)

/-- Exact length of `publicIhOrder`, eliminating all `Option` fallbacks when indexing IH slots. -/
theorem publicIhOrder_length {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (d : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (publicIhOrder d s c).length = ι.allCtorNIhs s c := by
  simp [publicIhOrder, List.length_mergeSort, List.length_finRange]

/-- Exact total lookup of the `k`-th public IH's core index (no fallback). -/
def publicIhCoreIdx {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (d : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (k : Fin (ι.allCtorNIhs s c)) : Fin (ι.allCtorNIhs s c) :=
  (publicIhOrder d s c)[k.val]'(by rw [publicIhOrder_length]; exact k.isLt)

/-- Build a public minor telescope for constructor `(t, c)` at depth `n` (with parameters `ps`
and motives `ms`), permuting fields via `d.ctorPerm t c` and building IHs directly from the
pre-IH types `allIhType` via `Ctx.ofTypes` with explicit weakening by `k`. -/
def publicCaseTele {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    Ctx ζ ℓ n (n + ι.allCtorArity t c + ι.allCtorNIhs t c) :=
  let arity := ι.allCtorArity t c
  let pubFields : Ctx ζ ℓ n (n + arity) :=
    Ctx.substN ps arity ((d.srcFields t c){ls})
  let p := d.ctorPerm t c
  let fieldPermSubst : Subst ζ ℓ (n + ι.allCtorNfields t c + ι.allCtorNrecFields t c) (n + arity) :=
    fun v =>
      if hlt : v.val < n then
        .var ⟨v.val, by omega⟩
      else
        let pos : Fin arity := ⟨v.val - n, by dsimp [arity, IndSig.allCtorArity]; omega⟩
        .var ⟨n + (p.toLean pos).val, by have := (p.toLean pos).isLt; omega⟩
  let pubBaseIh : Fin (ι.allCtorNIhs t c) → Expr ζ ℓ (n + arity) := fun k =>
    (allIhType E η ls ps ms t c (publicIhCoreIdx d t c k)).subst fieldPermSubst
  pubFields ++ Ctx.ofTypes pubBaseIh

/-- Public minor type for constructor `(t, c)` using `publicCaseTele` (§2.3). -/
def publicCaseType {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) : Expr ζ ℓ n :=
  let arity := ι.allCtorArity t c
  let nIhs := ι.allCtorNIhs t c
  let p := d.ctorPerm t c
  let ps' : Fin ι.nparams → Expr ζ ℓ (n + arity + nIhs) := fun q => ((ps q).wkN arity).wkN nIhs
  let ms' : ι.SortIdx → Expr ζ ℓ (n + arity + nIhs) := fun s => ((ms s).wkN arity).wkN nIhs
  let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (n + arity + nIhs) := fun f =>
    .var ⟨n + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (n + arity + nIhs) := fun r =>
    .var ⟨n + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let ret : Expr ζ ℓ (n + arity + nIhs) :=
    let is := fun i => E.allTargetIndex η ls ps' t c fds i
    let ctorApp :=
      match t, c, fds, recFds with
      | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps' fds recFds
      | .inr a, c, fds, recFds =>
        let I := (E.get η).block
        let aux := I.auxSorts a
        let h := aux.ctorArity_eq c
        .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
          (I.auxLevels a ls) (I.auxParams η a ls ps')
          (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))
    (ms' t).apps is |>.app ctorApp
  (publicCaseTele E η ls ps ms d t c).pi ret

/-- Primary minor binders in public order, mirroring `Env.primaryCaseBinders` with `Fin.decodeSigma`
(total, zero `.getD` fallback). -/
def publicPrimaryCaseBinders {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (d : IndBlockDecor E η) :
    Ctx ζ ℓ ι.motivesEnd (ι.motivesEnd + Fin.sum ι.nctors) :=
  Ctx.ofTypes fun tag =>
    let ⟨s₀, c⟩ := Fin.decodeSigma ι.nctors tag
    publicCaseType E η ls
      (fun p => .var ((p.castAdd ι.nsorts).castAdd ι.nnested))
      (fun | .inl t => .var ((t.natAdd ι.nparams).castAdd ι.nnested)
           | .inr a => .var (a.natAdd (ι.nparams + ι.nsorts)))
      d (.inl s₀) c

/-- Auxiliary minor binders in public order, mirroring `Env.auxCaseBinders` with `Fin.decodeSigma`
(total, zero `.getD` fallback). -/
def publicAuxCaseBinders {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (d : IndBlockDecor E η) :
    Ctx ζ ℓ (ι.motivesEnd + Fin.sum ι.nctors) ι.casesEnd :=
  Ctx.ofTypes fun tag =>
    let ⟨a, c⟩ := Fin.decodeSigma ι.auxNctors tag
    publicCaseType E η ls
      (fun p => .var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)))
      (fun | .inl t => .var (((t.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
           | .inr b => .var ((b.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors)))
      d (.inr a) c

/-- Build the public recursor telescope with permuted minor types (`recrHeadSpecWithPerm`, §2.3),
matching `Env.allRecrTele` component-for-component with zero fallbacks. -/
def publicRecrTele {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) : Ctx ζ ℓ 0 (ι.recrEnd s) :=
  let ps : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
    fun param => .var (param.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  let maj := (E.get η).block.sortType η s ls
    (fun param => (ps param).wkN (ι.allNindices s))
    fun index : Fin (ι.allNindices s) => .var ⟨ι.casesEnd + index.val, by omega⟩
  ((E.get η).block.params{ls} ++
    E.primaryMotiveBinders η ls l ++
    E.auxMotiveBinders η ls l ++
    publicPrimaryCaseBinders E η ls d ++
    publicAuxCaseBinders E η ls d ++
    E.allIndexTele η ls s ps).snoc maj

/-- Public-order recursor head specification (`ideas/kernel-end-statement.md` §2.3):
λ over the public telescope (`publicRecrTele`), then the saturated `.recr η s ls l` at its
parameters, motives, adapted minors, indices and major. Each core minor adapter is λ over
positional fields and IHs followed by the public minor applied to those variables in public
field and IH order, including each auxiliary specialization. -/
def recrHeadSpecWithPerm {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) : HeadSpec ζ ℓ :=
  let base := ι.recrEnd s
  let ps : Fin ι.nparams → Expr ζ ℓ base :=
    fun p => .var (IndSig.RecrBinder.param (s := s) p).resolve
  let ms : ι.SortIdx → Expr ζ ℓ base :=
    fun t => .var (IndSig.RecrBinder.motive (s := s) t).resolve
  let adaptMinor (t : ι.SortIdx) (c : Fin (ι.allNctors t)) : Expr ζ ℓ base :=
    let arity := ι.allCtorArity t c
    let nIhs := ι.allCtorNIhs t c
    let caseTele : Ctx ζ ℓ base (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      E.allCaseTele η ls ps ms t c
    let minorVar : Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      .var ⟨(IndSig.RecrBinder.case (s := s) t c).resolve.val, by
        have h := (IndSig.RecrBinder.case (s := s) t c).resolve.isLt; omega⟩
    let p := d.ctorPerm t c
    let pubFieldArgs : Fin arity → Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      fun j =>
        let pos := p.toMeta j
        .var ⟨base + pos.val, by have := pos.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩
    let pubIhArgs : Fin nIhs → Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      fun k =>
        let coreIdx := publicIhCoreIdx d t c k
        .var ⟨base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + coreIdx.val,
          by have := coreIdx.isLt; omega⟩
    let applied := (minorVar.apps pubFieldArgs).apps pubIhArgs
    caseTele.lam applied
  { arity := base
    tele := publicRecrTele E η s ls l d
    body := .recr η s ls l ps ms adaptMinor
      (fun i => .var (IndSig.RecrBinder.index (s := s) i).resolve)
      (.var (IndSig.RecrBinder.major (s := s)).resolve)
    ret := ι.recrBody s }

/-- Fixed domain of the 120 reserved structural spellings consulted by `BindingTable.support`
(`ideas/kernel-end-statement.md` §2.1 line 199; `synthetic.rs` `FIXED` (25) ∪
`native::GROUP_SPELLINGS` (105), 10 shared): the 14 `Known` slots, the 7 remaining
reserved-signature/quotient prerequisites, the 4 binder annotation gadgets, and the
independently looked-up members of the pinned native reference groups (including native result
bindings). Independent of which names are installed. -/
def fixedSpellings : List Lean.Name :=
  -- 14 `nbe::Known` slots:
  [ `Nat, `Nat.zero, `Nat.succ,
    `String, `String.ofList,
    `Char, `Char.ofNat,
    `List, `List.nil, `List.cons,
    `Bool.true, `Bool.false,
    `eagerReduce, `And,
  -- 7 remaining reserved-signature / quotient prerequisites (`synthetic.rs` `FIXED`):
    `True, `Bool, `Eq, `Nonempty, `Iff, `Quot, `Quot.mk,
  -- 4 binder annotation gadgets (`inductive::Gadgets`):
    `outParam, `semiOutParam, `optParam, `autoParam,
  -- 95 remaining members of `native::GROUP_SPELLINGS` (105 total minus 10 already above):
    `Acc, `Acc.intro, `Acc.rec,
    `Add, `Add.mk, `Add.rec,
    `And.intro, `And.rec,
    `BEq, `BEq.mk, `BEq.rec,
    `Bool.rec,
    `Decidable, `Decidable.intro, `Decidable.isFalse, `Decidable.isTrue, `Decidable.rec,
    `Div, `Div.mk, `Div.rec,
    `Eq.rec, `Eq.refl,
    `Exists, `Exists.intro, `Exists.rec,
    `False, `False.rec,
    `HAdd, `HAdd.mk, `HAdd.rec,
    `HDiv, `HDiv.mk, `HDiv.rec,
    `HEq, `HEq.rec, `HEq.refl,
    `HMod, `HMod.mk, `HMod.rec,
    `HMul, `HMul.mk, `HMul.rec,
    `HSub, `HSub.mk, `HSub.rec,
    `Iff.intro, `Iff.rec,
    `LE, `LE.mk, `LE.rec,
    `LT, `LT.mk, `LT.rec,
    `Mod, `Mod.mk, `Mod.rec,
    `Mul, `Mul.mk, `Mul.rec,
    `Nat.le, `Nat.le.below, `Nat.le.below.rec, `Nat.le.below.refl, `Nat.le.below.step,
    `Nat.le.rec, `Nat.le.refl, `Nat.le.step, `Nat.rec,
    `OfNat, `OfNat.mk, `OfNat.rec,
    `Or, `Or.inl, `Or.inr, `Or.rec,
    `PProd, `PProd.mk, `PProd.rec,
    `PSigma, `PSigma.mk, `PSigma.rec,
    `PUnit, `PUnit.rec, `PUnit.unit,
    `Sub, `Sub.mk, `Sub.rec,
    `True.intro, `True.rec,
    `WellFounded, `WellFounded.intro, `WellFounded.rec,
    `WellFoundedRelation, `WellFoundedRelation.mk, `WellFoundedRelation.rec ]

/-- Public-order symbolic redex context `P, M, m, f` for recursor rule `(t, c)` (§3.2). -/
def publicRuleRedexCtx {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    Ctx ζ ℓ 0 (ι.casesEnd + ι.allCtorArity t c) :=
  let ps : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
    fun p => .var (p.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  let pubFields : Ctx ζ ℓ ι.casesEnd (ι.casesEnd + ι.allCtorArity t c) :=
    Ctx.substN ps (ι.allCtorArity t c) ((d.srcFields t c){ls})
  (E.get η).block.params{ls} ++
    E.primaryMotiveBinders η ls l ++
    E.auxMotiveBinders η ls l ++
    publicPrimaryCaseBinders E η ls d ++
    publicAuxCaseBinders E η ls d ++
    pubFields

/-- Return type `M_t resultIndices (ctor P f)` of the symbolic redex for rule `(t, c)` in
`publicRuleRedexCtx` (§3.2). -/
def publicRuleRedexRet {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    Expr ζ ℓ (ι.casesEnd + ι.allCtorArity t c) :=
  let arity := ι.allCtorArity t c
  let p := d.ctorPerm t c
  let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let mVar : Expr ζ ℓ (ι.casesEnd + arity) :=
    match t with
    | .inl s => .var ⟨ι.nparams + s.val, by have := s.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
    .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
    .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let is := fun i => E.allTargetIndex η ls ps' t c fds i
  let ctorApp :=
    match t, c, fds, recFds with
    | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps' fds recFds
    | .inr a, c, fds, recFds =>
      let I := (E.get η).block
      let aux := I.auxSorts a
      let h := aux.ctorArity_eq c
      .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
        (I.auxLevels a ls) (I.auxParams η a ls ps')
        (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))
  (mVar.apps is).app ctorApp

/-- Closed symbolic redex Π-type `Π P M m f, M_t resultIndices (ctor P f)` of recursor rule
`(t, c)` in public order (§3.2). -/
def publicRuleRedexPiType {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) : Expr ζ ℓ 0 :=
  (publicRuleRedexCtx E η ls l d t c).pi (publicRuleRedexRet E η ls d t c)

/-- Saturated recursor redex `r_t P M m resultIndices (ctor P f)` in `publicRuleRedexCtx` (§3.2). -/
def publicRuleSaturatedRedex {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    Expr ζ ℓ (ι.casesEnd + ι.allCtorArity t c) :=
  let arity := ι.allCtorArity t c
  let p := d.ctorPerm t c
  let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
    .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
    .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let is := fun i => E.allTargetIndex η ls ps' t c fds i
  let ctorApp :=
    match t, c, fds, recFds with
    | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps' fds recFds
    | .inr a, c, fds, recFds =>
      let I := (E.get η).block
      let aux := I.auxSorts a
      let h := aux.ctorArity_eq c
      .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
        (I.auxLevels a ls) (I.auxParams η a ls ps')
        (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))
  let prefixVars : Fin ι.casesEnd → Expr ζ ℓ (ι.casesEnd + arity) :=
    fun v => .var ⟨v.val, by omega⟩
  (((recrHeadSpecWithPerm E η t ls l d).term.wkClosed.apps prefixVars).apps is).app ctorApp

/-- Positional symbolic redex context `P, M, m, f_ord, f_rec` for `PositionalIndCorresp` (§3.2). -/
def posRuleRedexCtx {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    Ctx ζ ℓ 0 (ι.casesEnd + ι.allCtorArity t c) :=
  let ps : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
    fun p => .var (p.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  let posFields : Ctx ζ ℓ ι.casesEnd (ι.casesEnd + ι.allCtorArity t c) :=
    (E.allFieldTele η ls ps t c).castEnd (by dsimp [IndSig.allCtorArity]; omega)
  (E.get η).block.params{ls} ++
    E.primaryMotiveBinders η ls l ++
    E.auxMotiveBinders η ls l ++
    E.primaryCaseBinders η ls ++
    E.auxCaseBinders η ls ++
    posFields

/-- Positional symbolic redex Π-type for `PositionalIndCorresp` (§3.2): always a `Pi`
(`∀ P M m f, M_t resultIndices (ctor P f)`), excluding `Sort 0` and any non-function RHS. -/
def posRuleRedexPiType {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) : Expr ζ ℓ 0 :=
  let arity := ι.allCtorArity t c
  let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let mVar : Expr ζ ℓ (ι.casesEnd + arity) :=
    match t with
    | .inl s => .var ⟨ι.nparams + s.val, by have := s.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
    .var ⟨ι.casesEnd + f.val, by have := f.isLt; dsimp [arity, IndSig.allCtorArity]; omega⟩
  let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
    .var ⟨ι.casesEnd + ι.allCtorNfields t c + r.val, by have := r.isLt; dsimp [arity, IndSig.allCtorArity]; omega⟩
  let is := fun i => E.allTargetIndex η ls ps' t c fds i
  let ctorApp :=
    match t, c, fds, recFds with
    | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps' fds recFds
    | .inr a, c, fds, recFds =>
      let I := (E.get η).block
      let aux := I.auxSorts a
      let h := aux.ctorArity_eq c
      .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
        (I.auxLevels a ls) (I.auxParams η a ls ps')
        (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))
  (posRuleRedexCtx E η ls l t c).pi ((mVar.apps is).app ctorApp)

/-- Denotation of a `RoleCoord` at universe arguments `us` (`ideas/kernel-end-statement.md` §2.3).
Returns `none` on missing decoration or incorrect level arity. -/
noncomputable def denoteCoord {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ℓ : Nat}
    (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  match rc with
  | .const _ nl η =>
    (listToFinFun us nl).map (.const η)
  | .ind (ι := ι) η s =>
    (listToFinFun us ι.nlevels).map fun ls => (indHeadSpec E η s ls).term
  | .ctor (ι := ι) η s c => do
    let d ← B.indDecor η
    let ls ← listToFinFun us ι.nlevels
    pure (ctorHeadSpec E η s c ls (d.ctorPerm (.inl s) c) (d.srcFields (.inl s) c){ls}).term
  | .recr (ι := ι) η s => do
    let d ← B.indDecor η
    if d.onlyProp then
      let ls ← listToFinFun us ι.nlevels
      pure (recrHeadSpecWithPerm E η s ls .zero d).term
    else
      match us with
      | l :: rest =>
        let ls ← listToFinFun rest ι.nlevels
        pure (recrHeadSpecWithPerm E η s ls l d).term
      | [] => none
  | .quotTy η => (quotHeadSpec E η .type us).map HeadSpec.term
  | .quotMk η => (quotHeadSpec E η .mk us).map HeadSpec.term
  | .quotLift η => (quotHeadSpec E η .lift us).map HeadSpec.term
  | .quotInd η => (quotHeadSpec E η .ind us).map HeadSpec.term

/-! ### Named literal expansions `C`, `N`, `L`, `S` (§2.3) -/

/-- `C(k, us)`: designated support-name head expansion in `Option` (§2.3). -/
noncomputable def litC {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ℓ : Nat} (k : Lean.Name) (us : List (Level ℓ)) :
    Option (Expr ζ ℓ 0) :=
  B.support k >>= B.coord >>= fun rc => denoteCoord E B rc us

/-- `N(k)`: named Peano expansion of natural literal `k` (§2.3). -/
noncomputable def litN {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ℓ : Nat} : Nat → Option (Expr ζ ℓ 0)
  | 0 => litC E B `Nat.zero List.nil
  | k + 1 => do
    let s ← litC E B `Nat.succ List.nil
    let n ← litN E B k
    pure (.app s n)

/-- `L(cs)`: named `List Char` expansion of Unicode scalar list `cs` (§2.3). -/
noncomputable def litL {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ℓ : Nat} : List Char → Option (Expr ζ ℓ 0)
  | [] => do
    let nil_ ← litC E B `List.nil ([Level.zero])
    let ch ← litC E B `Char List.nil
    pure (.app nil_ ch)
  | c :: cs => do
    let cons_ ← litC E B `List.cons ([Level.zero])
    let ch ← litC E B `Char List.nil
    let ofNat ← litC E B `Char.ofNat List.nil
    let n ← litN E B c.toNat
    let tl ← litL E B cs
    pure (.app (.app (.app cons_ ch) (.app ofNat n)) tl)

/-- `S(text)`: named `String.ofList (L(text.toList))` expansion of string literal `text` (§2.3). -/
noncomputable def litS {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ℓ : Nat} (text : String) : Option (Expr ζ ℓ 0) := do
  let ofL ← litC E B `String.ofList List.nil
  let l ← litL E B text.toList
  pure (.app ofL l)

/-! ### `liftFree`, `StageOwnerOK`, `splitFields`, `ExprDenotes`, and `TypedRead` -/

/-- Lift a query free-variable map under one additional local binder (§2.3). -/
def liftFree {n : Nat} (φ : U32 → Option (Var n)) : U32 → Option (Var (n + 1)) :=
  fun f => (φ f).map Fin.castSucc

/-- `StageOwnerOK K η` holds iff all head rules are permitted at `η` under `K`
(automatic when `K = .all`; excludes the new head in private formation stages F/C/R₀, §2.3). -/
def StageOwnerOK {ζ : Sigs} {ι : IndSig} (K : HeadRuleSet ζ) (η : Head ζ (.inductive ι)) : Prop :=
  ∀ k : HeadRuleKind, K.allow η k

/-- Split a positional field index in `Fin (nfields + nrecFields)` at the ordinary-field count (§2.3). -/
def splitFields {a b : Nat} (i : Fin (a + b)) : Fin a ⊕ Fin b :=
  if h : i.val < a then
    .inl ⟨i.val, h⟩
  else
    .inr ⟨i.val - a, by omega⟩

/-- Public field `f` syntactically occurs in some later public field `k > f` of the
public constructor telescope `srcFields` (`nbe.rs:4255-4264` `pi_uses_binder`). -/
def SrcFieldMentioned {ζ : Sigs} {ι : IndSig} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    (srcFields : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity (.inl sSort) c))
    (f : Nat) : Prop :=
  ∃ (k : Nat) (_hk : k < ι.allCtorArity (.inl sSort) c) (_hfk : f < k),
    (srcFields.entry (p := ι.nparams + k) (by omega) (by omega)).mentions
      ⟨ι.nparams + f, by omega⟩ = true

/-- Telescope-wide projection admissibility (`ideas/kernel-soundness/kernel-end-statement.md` §2.3):
`GenericProjOK` for the target field `idx` and for every earlier public field `f < idx.val`
syntactically mentioned anywhere in the remaining public constructor telescope `srcFields`. -/
def TelescopeProjOK {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    (ηU : Head ζ (.inductive PUnit.sig)) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (hi : IsEmpty (Fin (ι.nindices sSort))) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (perm : Perm (ι.allCtorArity (.inl sSort) c))
    (srcFields : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity (.inl sSort) c))
    (idx : Fin (ι.allCtorArity (.inl sSort) c)) : Prop :=
  GenericProjOK E η ηU sSort c hi ls v (splitFields (perm.toMeta idx)) ∧
  ∀ (f : Nat) (_hfi : f < idx.val) (hft : f < ι.allCtorArity (.inl sSort) c),
    SrcFieldMentioned srcFields f →
    ∃ v_f : Level ℓ,
      GenericProjOK E η ηU sSort c hi ls v_f (splitFields (perm.toMeta ⟨f, hft⟩))

theorem TelescopeProjOK.instL {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ηU : Head ζ (.inductive PUnit.sig)} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))} {ℓ ℓ' : Nat} {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {perm : Perm (ι.allCtorArity (.inl sSort) c)}
    {srcFields : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity (.inl sSort) c)}
    {idx : Fin (ι.allCtorArity (.inl sSort) c)}
    (h : TelescopeProjOK E η ηU sSort c hi ls v perm srcFields idx)
    (ls' : Param ℓ → Level ℓ') :
    TelescopeProjOK E η ηU sSort c hi (fun q => (ls q){ls'}) (v{ls'}) perm srcFields idx :=
  ⟨h.1.instL ls', fun f hfi hft hm =>
    let ⟨vf, hgp⟩ := h.2 f hfi hft hm
    ⟨vf{ls'}, hgp.instL ls'⟩⟩

/-- Declarative structural reading of a Rust `Expr` handle `e` under duplicate-free universe
parameters `ps`, let-bearing local telescope `Ξ : LocalTele ζ ps.length n m`, and optional
query free-variable map `φ : U32 → Option (Var n)` (empty for all declarations)
(`ideas/kernel-end-statement.md` §2.3). -/
inductive ExprDenotes {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre)
    (nodes : Nat → Option Kernel.expr_ast.Node)
    (levels : Nat → Option Kernel.level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup) :
    {n m : Nat} → LocalTele ζ ps.length n m → (U32 → Option (Var n)) →
    U32 → Expr ζ ps.length n → Prop where
  | bound {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e} {idx : U32} (hlt : idx.val < n) :
      nodes e.val = some (.Bound idx) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.var ⟨n - 1 - idx.val, by omega⟩)
  | free {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e fv v} :
      nodes e.val = some (.Free fv) → φ fv = some v →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.var v)
  | sort {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e l u} :
      nodes e.val = some (.«Sort» l) → UnivDenotes levels ps hnodup l u →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.sort u)
  | const {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e cname us ls occ rc t} :
      nodes e.val = some (.Const cname us) →
      B.resolve cname = some occ → B.coord occ = some rc →
      List.Forall₂ (UnivDenotes levels ps hnodup) (UniverseArgs.toList us) ls →
      denoteCoord E B rc ls = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | app {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e f a f' a'} :
      nodes e.val = some (.App f a) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ f f' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ a a' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.app f' a')
  | lam {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e t b t' b'} :
      nodes e.val = some (.Lam t b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.lam t' b')
  | pi {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e t b t' b'} :
      nodes e.val = some (.Pi t b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.forallE t' b')
  | letE {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e t v b t' v' b'} :
      nodes e.val = some (.Let t v b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ v v' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocLet t' v') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.letE t' v' b')
  | natLit {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e k t} :
      nodes e.val = some (.Nat k) → litN E B k.val = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | strLit {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e s t} :
      nodes e.val = some (.Str s) → litS E B s = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {n m : Nat}
      {Ξ : LocalTele ζ ps.length n m} {φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx d} :
      nodes e.val = some (.Proj owner idx s) →
      B.resolve owner = some occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some d → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx.val < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx.val, hlt⟩) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ s s' →
      E[Ξ.toCtx] ⊢[K] s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim →
      StageOwnerOK K η →
      TelescopeProjOK E η (Head.here.map pre.sigs) sSort c hi ls v
        (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx.val, hlt⟩ →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s')

/-- Universal typed reading judgment `TypedRead` (`ideas/kernel-end-statement.md` §2.3):
`h` reads as `r`, `r[σ]` has type `T` in `Ξ.toCtx` under `K`, and every alternate reading `r'`
of `h` is typed-equal to `r[σ]` at `T` under `K`. -/
def TypedRead {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre)
    (nodes : Nat → Option Kernel.expr_ast.Node)
    (levels : Nat → Option Kernel.level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup)
    {n m : Nat} (Ξ : LocalTele ζ ps.length n m) (φ : U32 → Option (Var n))
    (h : U32) (r : Expr ζ ps.length n) (T : Expr ζ ps.length m) : Prop :=
  let R := ExprDenotes E K B nodes levels ps hnodup Ξ φ
  let σ := Ξ.letSubst
  R h r ∧ (E[Ξ.toCtx] ⊢[K] r.subst σ : T) ∧
    ∀ r', R h r' → (E[Ξ.toCtx] ⊢[K] r.subst σ ≡ r'.subst σ : T)

end Leap.EndStatement
