/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Helpers
public import Metalean.Checker.Value.Store
public import Metalean.Checker.Value.Accel

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-- Extract transparent definition data if `v` is a neutral `.const` pointing to a `.def`. -/
def getDefInfo (kE : KEnv) : Val → Option (Nat × Array FLevel × KExpr × Nat × List Val)
  | .neutral (.const pos fls) sp =>
    match kE[pos]? with
    | some (.def _ _ val height) => some (pos, fls, val, height, sp)
    | _ => none
  | _ => none

/-- Look up the declared type of a constant entry at `pos`. -/
def getConstType (kE : KEnv) (pos : Nat) : Option (Nat × KExpr) :=
  match kE[pos]? with
  | some (.axiom nlevels ty) => some (nlevels, ty)
  | some (.theorem nlevels ty) => some (nlevels, ty)
  | some (.opaque nlevels ty) => some (nlevels, ty)
  | some (.def nlevels ty _ _) => some (nlevels, ty)
  | _ => none

/-! ### Accelerated literal & binary-op helpers -/

/-- Extract a concrete `Nat` from a value representing a `Nat` literal or nested `Nat.succ`/`Nat.zero`. -/
def valToNat? (natPos : Nat) : Val → Option Nat
  | .neutral (.natLit np n) [] => if np == natPos then some n else none
  | .neutral (.head (.ctor pos 0 0 fls)) [] =>
    if pos == natPos && fls.isEmpty then some 0 else none
  | .neutral (.head (.ctor pos 0 1 fls)) [vr] =>
    if pos == natPos && fls.isEmpty then (valToNat? natPos vr).map (· + 1) else none
  | _ => none
termination_by v => sizeOf v

/-- Expand a `Nat` literal by one constructor layer (`Nat.zero` or `Nat.succ (n - 1)`). -/
def natLitExpand1 (natPos : Nat) : Nat → Val
  | 0 => .neutral (.head (.ctor natPos 0 0 #[])) []
  | n + 1 => .neutral (.head (.ctor natPos 0 1 #[])) [.neutral (.natLit natPos n) []]

/-- Split the outermost two arguments (applied first) off a reversed neutral spine. -/
def splitFirstTwoArgs (sp : List Val) : Option (Val × Val × List Val) :=
  match sp.reverse with
  | va :: vb :: restRev => some (va, vb, restRev.reverse)
  | _ => none

/-- Materialize the result of `KAccel.evalBinOp` as a runtime `Val`. -/
def evalAccelBinOpVal : Sum (Nat × Nat) (Nat × Bool) → Val
  | .inl (natPos, r) => .neutral (.natLit natPos r) []
  | .inr (boolPos, r) => .neutral (.head (.ctor boolPos 0 (if r then 1 else 0) #[])) []

/-- Build the reversed list of fresh generic parameter variables and their `VCtx` for `I.params{fls}`. -/
def buildGenericParamsM (evalFn : KExpr → VEnv → StoreM Val)
    (fls : Array FLevel) (params : Array KExpr) : StoreM (List Val × VCtx) :=
  go 0 [] VCtx.empty
where
  go (i : Nat) (acc : List Val) (vctx : VCtx) : StoreM (List Val × VCtx) :=
    if h : i < params.size then do
      let vty ← evalFn params[i] (VEnv.mk fls acc)
      go (i + 1) ((.neutral (.var i) []) :: acc) (vctx.push vty)
    else pure (acc, vctx)
termination_by params.size - i

/-! ### Cache-eligibility predicates (avoid hashing O(1) atoms) -/

/-- Only memoise `evalM` on compound expressions (skipping O(1) atoms). -/
def shouldCacheEval : KExpr → Bool
  | .bvar _ | .sort _ | .const _ _ | .head _ | .natLit _ _ | .strLit _ _ | .lam _ _ | .forallE _ _ => false
  | _ => true

/-- Only memoise `whnfM` on potentially reducible neutrals. -/
def shouldCacheWhnf (ka : KAccel) (unfoldDelta : Bool) : Val → Bool
  | .neutral (.const pos _) _ => unfoldDelta || ka.isBinOp pos
  | .neutral (.strLit _ _) _ => unfoldDelta
  | .neutral (.proj ..) _ => true
  | .neutral (.structProj ..) _ => true
  | .neutral (.head (.recr ..)) _ => true
  | .neutral (.head (.quot _ .lift _)) _ => true
  | .neutral (.head (.quot _ .ind _)) _ => true
  | _ => false

/-- Only memoise `inferValM` on non-trivial values. -/
def shouldCacheInferVal : Val → Bool
  | .sort _ => false
  | .neutral (.var _) [] => false
  | .neutral (.natLit _ _) [] => false
  | .neutral (.strLit _ _) [] => false
  | _ => true

/-- Only memoise `inferOnlyM` / `inferM` on compound expressions. -/
def shouldCacheInfer : KExpr → Bool
  | .bvar _ | .sort _ | .natLit _ _ | .strLit _ _ => false
  | _ => true

/-! ### Stateful conversion helpers (`convProofIrrelM`, `convHeadEqM`, `convWildcardM`) -/

/-- Whether `v` is already a constructor-headed neutral (does not need structure-eta expansion). -/
def Val.isCtorHead : Val → Bool
  | .neutral (.head (.ctor ..)) _ => true
  | _ => false

-- Whether `v` is a neutral value tree containing no free bound variable (`VHead.var`),
-- matching `nbe.rs::closed`. Used to gate native `Nat` arithmetic in lazy delta (`unfoldDelta = false`)
-- so open terms are not normalized while closed constants like `UInt32.size` still compute natively.
mutual
def Val.isClosed : Val → Bool
  | .neutral h sp => h.isClosed && Val.isClosedList sp
  | _ => false
termination_by v => (sizeOf v, 0)

def VHead.isClosed : VHead → Bool
  | .var _ => false
  | .const _ _ => true
  | .head _ => true
  | .natLit _ _ => true
  | .strLit _ _ => true
  | .proj _ _ _ _ m => m.isClosed
  | .structProj _ _ _ _ _ m => m.isClosed
termination_by h => (sizeOf h, 0)

def Val.isClosedList : List Val → Bool
  | [] => true
  | v :: vs => v.isClosed && Val.isClosedList vs
termination_by vs => (sizeOf vs, 1)
end

/-- Whether a `KExpr` type head is syntactically a sort or a `Type`-level inductive (never `Prop`). -/
def KExpr.headIsNonPropInd (kE : KEnv) : KExpr → Bool
  | .sort _ => true
  | .ind p _ _ _ _ | .head (.ind p _ _) =>
    match kE[p]? with
    | some (.inductive kI) => kI.level.isAlwaysNonZero
    | _ => false
  | .app f _ => f.headIsNonPropInd kE
  | _ => false

/-- Peel `n` leading `forallE` binders and check if the codomain is syntactically non-`Prop`. -/
def KExpr.peelForallsNonProp (kE : KEnv) : Nat → KExpr → Bool
  | 0, e => e.headIsNonPropInd kE
  | n + 1, .forallE _ body => body.peelForallsNonProp kE n
  | _ + 1, _ => false

/-- Fast syntactic filter: `true` only when `v` is provably not a proof of a `Prop`
(a sort, type former, literal, constructor of a `Type`-level inductive, or constant application
whose declared codomain after peeling `sp.length` binders is a sort or `Type`-level inductive). -/
def Val.isKnownNonProp (kE : KEnv) : Val → Bool
  | .sort _ | .pi .. | .lamType .. => true
  | .neutral (.natLit ..) _ | .neutral (.strLit ..) _ => true
  | .neutral (.head (.ind ..)) _ => true
  | .neutral (.head (.quot _ .type _)) _ => true
  | .neutral (.head (.ctor pos _ _ _)) _ =>
    match kE[pos]? with
    | some (.inductive kI) => kI.level.isAlwaysNonZero
    | _ => false
  | .neutral (.const pos _) sp =>
    match getConstType kE pos with
    | some (_, ty) => ty.peelForallsNonProp kE sp.length
    | none => false
  | _ => false

/-- Fast syntactic filter: `true` only when `v` cannot have a non-recursive structure type. -/
def Val.cannotBeStructureElem (kE : KEnv) : Val → Bool
  | .sort _ | .pi .. | .lamType .. | .lam .. => true
  | .neutral (.natLit ..) _ | .neutral (.strLit ..) _ => true
  | .neutral (.head (.ind ..)) _ | .neutral (.head (.quot _ .type _)) _ => true
  | .neutral (.head (.ctor pos _ _ _)) _ =>
    match kE[pos]? with
    | some (.inductive kI) => !kI.isStructure
    | _ => false
  | _ => false

/-- Proof-irrelevance check threading `Store` (retains all valid cache entries on failure).
Returns `some true` when both are proofs of convertible propositions, `some false` when `w₁`
is a proof whose proposition differs from `w₂`'s type (stopping further unfolding of proofs,
matching `nbe.rs::proof_irrelevant`), and `none` when `w₁` is not known to be a proof. -/
def convProofIrrelM (kE : KEnv) (ℓ : Nat) (inferValFn : Val → StoreM Val) (whnfFn : Val → StoreM Val)
    (convFn : Val → Val → Store → Bool × Store) (w₁ w₂ : Val) (st : Store) : Option Bool × Store :=
  if w₁.isKnownNonProp kE || w₂.isKnownNonProp kE then (none, st)
  else
    match inferValFn w₁ st with
    | .ok (t₁, st₁) =>
      match inferValFn t₁ st₁ with
      | .ok (s₁, st₂) =>
        match whnfFn s₁ st₂ with
        | .ok (.sort u₁, st₃) =>
          if kLevelEq ℓ u₁ .zero then
            match inferValFn w₂ st₃ with
            | .ok (t₂, st₄) =>
              let (eqOk, st₅) := convFn t₁ t₂ st₄
              (some eqOk, st₅)
            | .error hf => (none, { st₃ with hitFuel := st₃.hitFuel || hf })
          else (none, st₃)
        | .ok (_, st₃) => (none, st₃)
        | .error hf => (none, { st₂ with hitFuel := st₂.hitFuel || hf })
      | .error hf => (none, { st₁ with hitFuel := st₁.hitFuel || hf })
    | .error hf => (none, { st with hitFuel := st.hitFuel || hf })

/-- Rigid neutral head comparison threading `Store` (without spines). -/
def convHeadOnlyM (ℓ : Nat) (convFn : Val → Val → Store → Bool × Store)
    (h₁ h₂ : VHead) (st : Store) : Bool × Store :=
  match h₁, h₂ with
  | .var l₁, .var l₂ => (l₁ == l₂, st)
  | .const p₁ ls₁, .const p₂ ls₂ =>
    (p₁ == p₂ && kLevelsEq ℓ ls₁ ls₂, st)
  | .head kh₁, .head kh₂ =>
    (kh₁.levelEq (kLevelEq ℓ) kh₂, st)
  | .structProj p₁ s₁ f₁ ls₁ ps₁ m₁, .structProj p₂ s₂ f₂ ls₂ ps₂ m₂ =>
    if p₁ == p₂ && s₁ == s₂ && f₁ == f₂ && kLevelsEq ℓ ls₁ ls₂ then
      let (b1, st1) := all2ArrStore convFn ps₁ ps₂ st
      if b1 then convFn m₁ m₂ st1 else (false, st1)
    else (false, st)
  | .natLit np₁ n₁, .natLit np₂ n₂ => (np₁ == np₂ && n₁ == n₂, st)
  | .strLit sp₁ s₁, .strLit sp₂ s₂ => (sp₁ == sp₂ && s₁ == s₂, st)
  | .proj pu₁ p₁ s₁ fi₁ m₁, .proj pu₂ p₂ s₂ fi₂ m₂ =>
    if pu₁ == pu₂ && p₁ == p₂ && s₁ == s₂ && fi₁ == fi₂ then
      convFn m₁ m₂ st
    else (false, st)
  | .proj _ p₁ s₁ (.inl f₁) m₁, .structProj p₂ s₂ f₂ _ _ m₂ =>
    if p₁ == p₂ && s₁ == s₂ && f₁ == f₂ then
      convFn m₁ m₂ st
    else (false, st)
  | .structProj p₁ s₁ f₁ _ _ m₁, .proj _ p₂ s₂ (.inl f₂) m₂ =>
    if p₁ == p₂ && s₁ == s₂ && f₁ == f₂ then
      convFn m₁ m₂ st
    else (false, st)
  | _, _ => (false, st)

/-- Rigid neutral head + spine congruence check threading `Store`. -/
def convHeadEqM (ℓ : Nat) (convFn : Val → Val → Store → Bool × Store)
    (w₁ w₂ : Val) (st : Store) : Bool × Store :=
  match w₁, w₂ with
  | .neutral h₁ sp₁, .neutral h₂ sp₂ =>
    let (hRes, st₁) := convHeadOnlyM ℓ convFn h₁ h₂ st
    if hRes then all2ListStore convFn sp₁ sp₂ st₁ else (false, st₁)
  | _, _ => (false, st)

/-- Whether `v` is a saturated zero-index structure constructor for `(pos, 0, 0)` with
`nparams` parameters and `nfields` ordinary fields. -/
def isMatchingStructCtor (pos nparams nfields : Nat) : Val → Bool
  | .neutral (.head (.ctor p s c _)) sp =>
    p == pos && s == 0 && c == 0 && sp.length == nparams + nfields
  | _ => false

/-- Delta height sentinel for `Export.Hints.abbrev` definitions (`2^32 + 1`, strictly above all
`u32` `regular` heights `0..2^32-1` mapped to `1..2^32` and `opaque` mapped to `0`). -/
abbrev abbrevDeltaHeight : Nat := 4294967297

/-- Step budget for speculative same-head spine probes, matching `kernel/src/nbe.rs::PROBE_BUDGET`. -/
abbrev sameHeadProbeBudget : Nat := 2048

/-- Whether an active speculative probe has exhausted its budget (or fuel) and must unwind immediately. -/
@[inline] def probeAborted (st : Store) : Bool :=
  st.probeLeft.isSome && (st.hitFuel || st.probeLeft == some 0)

/-- Charge one step against an active speculative probe budget in `whnfM`, returning `none`
when exhausted (matching `nbe.rs::step` calling `charge_probe()?`). -/
@[inline] def chargeWhnfProbe (st : Store) : Option Store :=
  match st.probeLeft with
  | none => some st
  | some 0 => none
  | some (n + 1) => some { st with probeLeft := some n }

/-- Top-level per-argument probe loop (left-to-right on reversed spines), matching
`nbe.rs::probe_spines`: each non-identical outer argument pair gets a fresh
`sameHeadProbeBudget` (2,048 steps); exhaustion marks `decided := false` and continues
checking remaining arguments for a definite mismatch. -/
def runSameHeadProbeOuter (convFn : Val → Val → Store → Bool × Store) :
    List Val → List Val → Bool → Store → Bool × Store
  | [], [], decided, st => (decided, st)
  | a :: as, b :: bs, decided, st =>
    if a == b then runSameHeadProbeOuter convFn as bs decided st
    else
      let (argOk, st1) := convFn a b { st with hitFuel := false, probeLeft := some sameHeadProbeBudget }
      if argOk then runSameHeadProbeOuter convFn as bs decided st1
      else if st1.hitFuel || st1.probeLeft == some 0 then
        runSameHeadProbeOuter convFn as bs false st1
      else (false, st1)
  | _, _, _, st => (false, st)

/-- Run a speculative same-head spine comparison under a bounded `probeLeft` step budget
(2,048 steps per non-identical outer argument at top level, sharing the remaining budget when
nested), restoring `hitFuel` at top level so probe exhaustion never poisons the caller's
negative cache while preserving `hitFuel` inside nested probes. -/
def runSameHeadProbe (convFn : Val → Val → Store → Bool × Store)
    (sp₁ sp₂ : List Val) (st : Store) : Bool × Store :=
  let prevHit := st.hitFuel
  match st.probeLeft with
  | some _ =>
    let (probeOk, stP) := all2ListStore convFn sp₁ sp₂ { st with hitFuel := false }
    (probeOk, { stP with hitFuel := prevHit || stP.hitFuel })
  | none =>
    let (probeOk, stP) := runSameHeadProbeOuter convFn sp₁.reverse sp₂.reverse true st
    (probeOk, { stP with hitFuel := prevHit, probeLeft := none })

/-- Zero-reduction spine check using structural equality and symmetric `equalCache` hits
(matching `nbe.rs::congruent`'s base check without unfolding). -/
def spEqualCached (vctx : VCtx) : List Val → List Val → Store → Bool
  | [], [], _ => true
  | a :: as, b :: bs, st =>
    (a == b || (st.equalCache[(vctx, a, b)]?).isSome || (st.equalCache[(vctx, b, a)]?).isSome) &&
      spEqualCached vctx as bs st
  | _, _, _ => false

/-- Speculative same-head definition spine probe, matching `nbe.rs:4944–4955`: runs before
`convProofIrrelM` when both sides are definitions with the same head and equal levels.
Checks zero-reduction structural/`equalCache` spine congruence first, then falls back to the
budgeted `runSameHeadProbe`. -/
def convSameHeadDefM (kE : KEnv) (ℓ : Nat) (vctx : VCtx)
    (convFn : Val → Val → Store → Bool × Store) (w₁ w₂ : Val) (st : Store) : Bool × Store :=
  match getDefInfo kE w₁, getDefInfo kE w₂ with
  | some (pos₁, fls₁, _, _, sp₁), some (pos₂, fls₂, _, _, sp₂) =>
    if pos₁ == pos₂ && kLevelsEq ℓ fls₁ fls₂ then
      if spEqualCached vctx sp₁ sp₂ st then (true, st)
      else runSameHeadProbe convFn sp₁ sp₂ st
    else (false, st)
  | _, _ => (false, st)

/-- Wildcard (lazy delta, neutral congruence, structure η) conversion branch threading `Store`. -/
def convWildcardM (kE : KEnv) (ℓ : Nat)
    (evalFn : KExpr → VEnv → StoreM Val)
    (applyFn : Val → Val → StoreM Val)
    (whnfFn : Val → StoreM Val)
    (inferValFn : Val → StoreM Val)
    (convFn : Val → Val → Store → Bool × Store)
    (w₁ w₂ : Val) (st : Store) : Bool × Store :=
  match getDefInfo kE w₁, getDefInfo kE w₂ with
  | some (_, fls₁, val₁, h₁, sp₁), some (_, fls₂, val₂, h₂, sp₂) =>
    if h₁ > h₂ then
      match evalFn val₁ (VEnv.mk fls₁ []) st with
      | .ok (vb, st1) =>
        match foldrSpineMStore applyFn vb sp₁ st1 with
        | .ok (w₁', st2) => convFn w₁' w₂ st2
        | .error hf => (false, { st1 with hitFuel := st1.hitFuel || hf })
      | .error hf => (false, { st with hitFuel := st.hitFuel || hf })
    else if h₂ > h₁ then
      match evalFn val₂ (VEnv.mk fls₂ []) st with
      | .ok (vb, st1) =>
        match foldrSpineMStore applyFn vb sp₂ st1 with
        | .ok (w₂', st2) => convFn w₁ w₂' st2
        | .error hf => (false, { st1 with hitFuel := st1.hitFuel || hf })
      | .error hf => (false, { st with hitFuel := st.hitFuel || hf })
    else
      match evalFn val₁ (VEnv.mk fls₁ []) st with
      | .ok (vb₁, st1) =>
        match foldrSpineMStore applyFn vb₁ sp₁ st1 with
        | .ok (w₁', st2) =>
          match evalFn val₂ (VEnv.mk fls₂ []) st2 with
          | .ok (vb₂, st3) =>
            match foldrSpineMStore applyFn vb₂ sp₂ st3 with
            | .ok (w₂', st4) => convFn w₁' w₂' st4
            | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
          | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
        | .error hf => (false, { st1 with hitFuel := st1.hitFuel || hf })
      | .error hf => (false, { st with hitFuel := st.hitFuel || hf })
  | some (_, fls₁, val₁, _, sp₁), none =>
    match evalFn val₁ (VEnv.mk fls₁ []) st with
    | .ok (vb, st1) =>
      match foldrSpineMStore applyFn vb sp₁ st1 with
      | .ok (w₁', st2) => convFn w₁' w₂ st2
      | .error hf => (false, { st1 with hitFuel := st1.hitFuel || hf })
    | .error hf => (false, { st with hitFuel := st.hitFuel || hf })
  | none, some (_, fls₂, val₂, _, sp₂) =>
    match evalFn val₂ (VEnv.mk fls₂ []) st with
    | .ok (vb, st1) =>
      match foldrSpineMStore applyFn vb sp₂ st1 with
      | .ok (w₂', st2) => convFn w₁ w₂' st2
      | .error hf => (false, { st1 with hitFuel := st1.hitFuel || hf })
    | .error hf => (false, { st with hitFuel := st.hitFuel || hf })
  | none, none =>
    let (hEq, st1) := convHeadEqM ℓ convFn w₁ w₂ st
    if hEq then (true, st1)
    else if probeAborted st1 then (false, { st1 with hitFuel := true })
    else
      match w₁, w₂ with
      | .neutral (.natLit np num) [], .neutral (.head (.ctor p 0 _ _)) _ =>
        if np == p then convFn (natLitExpand1 np num) w₂ st1 else (false, st1)
      | .neutral (.head (.ctor p 0 _ _)) _, .neutral (.natLit np num) [] =>
        if np == p then convFn w₁ (natLitExpand1 np num) st1 else (false, st1)
      | .neutral (.strLit _ _) _, .neutral (.strLit _ _) _ =>
        (false, st1)
      | .neutral (.strLit sp₁ s₁) spA₁, _ =>
        match evalFn (sp₁.expand s₁) (VEnv.mk #[] []) st1 with
        | .ok (ve, st2) =>
          match foldrSpineMStore applyFn ve spA₁ st2 with
          | .ok (w₁', st3) => convFn w₁' w₂ st3
          | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
        | .error hf => (false, { st1 with hitFuel := st1.hitFuel || hf })
      | _, .neutral (.strLit sp₂ s₂) spA₂ =>
        match evalFn (sp₂.expand s₂) (VEnv.mk #[] []) st1 with
        | .ok (ve, st2) =>
          match foldrSpineMStore applyFn ve spA₂ st2 with
          | .ok (w₂', st3) => convFn w₁ w₂' st3
          | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
        | .error hf => (false, { st1 with hitFuel := st1.hitFuel || hf })
      | _, _ =>
        if w₁.cannotBeStructureElem kE || w₂.cannotBeStructureElem kE then (false, st1)
        else
        match inferValFn w₁ st1 with
        | .ok (t₁, st2) =>
          match inferValFn w₂ st2 with
          | .ok (t₂, st3) =>
            match whnfFn t₁ st3 with
            | .ok (.neutral (.head (.ind pos s fls)) spT, st4) =>
              if s == 0 then
                match kE[pos]? with
                | some (.inductive kI) =>
                  if kI.isStructure && spT.length == kI.params.size then
                    let vps := Array.mk spT.reverse
                    let (tyEq, st5) := convFn (.neutral (.head (.ind pos 0 fls)) spT) t₂ st4
                    if tyEq then
                      match kI.ctors[0]?.bind (·[0]?) with
                      | some kc =>
                        if kc.ordinary.isEmpty then (true, st5)
                        else if isMatchingStructCtor pos kI.params.size kc.ordinary.size w₁ ||
                            isMatchingStructCtor pos kI.params.size kc.ordinary.size w₂ then
                          let ps₁ := Array.ofFn fun f : Fin kc.ordinary.size =>
                            Val.neutral (.structProj pos 0 f.val fls vps w₁) []
                          let ps₂ := Array.ofFn fun f : Fin kc.ordinary.size =>
                            Val.neutral (.structProj pos 0 f.val fls vps w₂) []
                          all2ArrStore convFn ps₁ ps₂ st5
                        else (false, st5)
                      | none => (false, st5)
                    else (false, st5)
                  else (false, st4)
                | _ => (false, st4)
              else (false, st4)
            | .ok (_, st4) => (false, st4)
            | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
          | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
        | .error hf => (false, { st1 with hitFuel := st1.hitFuel || hf })

/-! ### Memoised fuel-indexed value-based kernel (`evalM`, `applyM`, `whnfM`, `inferValM`,
`inferOnlyM`, `convM`, `quoteM`, `inferM`) -/

/-- Check `f` on every element of `xs`, returning `some true` if all succeed, `some false` on the
first definite failure, and `none` on the first fuel exhaustion. -/
def listAllOpt {α : Type} (f : α → Option Bool) : List α → Option Bool
  | [] => some true
  | x :: xs =>
    match f x with
    | some true => listAllOpt f xs
    | other => other

theorem listAllOpt_eq_some_true {α : Type} {f : α → Option Bool} :
    ∀ {xs : List α}, listAllOpt f xs = some true → ∀ x ∈ xs, f x = some true
  | [], _, _, h => nomatch h
  | x :: xs, h, y, hy => by
    unfold listAllOpt at h
    cases hfx : f x with
    | none => rw [hfx] at h; cases h
    | some b =>
      cases b with
      | false => rw [hfx] at h; cases h
      | true =>
        rw [hfx] at h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hfx
        · exact listAllOpt_eq_some_true h y hy'

/-- Fast same-head `.recr` congruence check run before `whnfM false` in `convM`, avoiding
exponential unrolling of fuel-indexed recursors (e.g. `Nat.rec ... hugeFuel`) whose minor
closures differ only in unused captured outer variables. -/
def convRecrPreM (ℓ : Nat) (convFn : Val → Val → Store → Bool × Store)
    (v₁ v₂ : Val) (st : Store) : Bool × Store :=
  match v₁, v₂ with
  | .neutral (.head kh₁@(.recr ..)) sp₁, .neutral (.head kh₂@(.recr ..)) sp₂ =>
    if kh₁.levelEq (kLevelEq ℓ) kh₂ && sp₁.length == sp₂.length then
      all2ListStore convFn sp₁ sp₂ st
    else (false, st)
  | _, _ => (false, st)


def evalMStep (evalFn : KExpr → VEnv → StoreM Val) (applyFn : Val → Val → StoreM Val)
    (e : KExpr) (ρ : VEnv) (st : Store) : Except Bool (Val × Store) :=
    withCache (shouldCacheEval e) (·.evalCache) (fun s m => { s with evalCache := m }) (e, ρ)
      (match e with
      | .bvar idx => StoreM.ofOption (ρ.get? idx)
      | .sort fl => pure (.sort (fl.inst ρ.levels))
      | .const pos fls => pure (.neutral (.const pos (fls.map (·.inst ρ.levels))) [])
      | .head h => pure (.neutral (.head (h.instLevels ρ.levels)) [])
      | .ind .. | .ctor .. | .recr .. | .quot .. | .quotMk .. | .quotLift .. | .quotInd .. =>
        match e.asHeadApp with
        | some (h, args) => do
          let vargs ← mapMStore (evalFn · ρ) args
          pure (.neutral (.head (h.instLevels ρ.levels)) vargs.toList.reverse)
        | none => StoreM.fail
      | .natLit np num => pure (.neutral (.natLit np num) [])
      | .strLit sp str => pure (.neutral (.strLit sp str) [])
      | .proj pu p s fi e => do
        let ve ← evalFn e ρ
        pure (.neutral (.proj pu p s fi ve) [])
      | .app f a => do
        let vf ← evalFn f ρ
        let va ← evalFn a ρ
        applyFn vf va
      | .lam dom body => pure (.lam dom ρ body)
      | .forallE dom body => pure (.pi dom ρ body)
      | .letE _ val body => do
        let vv ← evalFn val ρ
        evalFn body (ρ.push vv)) st

def whnfMStep (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (evalFn : KExpr → VEnv → StoreM Val)
    (applyFn : Val → Val → StoreM Val)
    (whnfFn : Bool → VCtx → Val → StoreM Val)
    (whnfToNatFn : VCtx → Nat → Val → StoreM (Option Nat))
    (convFn : VCtx → Val → Val → Store → Bool × Store)
    (unfoldDelta : Bool) (vctx : VCtx) (v : Val) (st : Store) : Except Bool (Val × Store) :=
    withCache (shouldCacheWhnf ka unfoldDelta v) (·.whnfCache) (fun s m => { s with whnfCache := m })
      (unfoldDelta, vctx, v)
      (fun stIn =>
        let body : StoreM Val :=
      match v with
      | .neutral h sp =>
        match h with
        | .const pos fls => fun st0 =>
          let fallback (stF : Store) : Except Bool (Val × Store) :=
            if unfoldDelta then
              match kE[pos]? with
              | some (.def _ _ val _) =>
                (do
                  let vb ← evalFn val (VEnv.mk fls [])
                  let v' ← foldrSpineMStore (applyFn) vb sp
                  whnfFn unfoldDelta vctx v') stF
              | _ => .ok (v, stF)
            else .ok (v, stF)
          if ka.isBinOp pos && fls.isEmpty then
            match ka.natPos?, splitFirstTwoArgs sp with
            | some natPos, some (va, vb, rest) =>
              if unfoldDelta || (va.isClosed && vb.isClosed) then
                match whnfToNatFn vctx natPos va st0 with
                | .ok (some a, st1) =>
                  match whnfToNatFn vctx natPos vb st1 with
                  | .ok (some b, st2) =>
                    match ka.evalBinOp pos a b with
                    | some out =>
                      (do
                        let v' ← foldrSpineMStore (applyFn) (evalAccelBinOpVal out) rest
                        whnfFn unfoldDelta vctx v') st2
                    | none => fallback st2
                  | .ok (none, st2) => fallback st2
                  | .error hf => fallback ({ st1 with hitFuel := st1.hitFuel || hf })
                | .ok (none, st1) => fallback st1
                | .error hf => fallback ({ st0 with hitFuel := st0.hitFuel || hf })
              else fallback st0
            | _, _ => fallback st0
          else fallback st0
        | .strLit spStr str =>
          if unfoldDelta then do
            let ve ← evalFn (spStr.expand str) (VEnv.mk #[] [])
            let v' ← foldrSpineMStore (applyFn) ve sp
            whnfFn unfoldDelta vctx v'
          else pure v
        | .proj _ pos s fi vmaj => do
          let maj' ← whnfFn true vctx vmaj
          match maj' with
          | .neutral (.head (.ctor pos' s' c' _)) spC =>
            if pos' == pos && s' == s && c' == 0 then
              match kE[pos]? with
              | some (.inductive kI) =>
                match kI.ctors[s]?.bind (·[0]?) with
                | some kc =>
                  let np := kI.params.size
                  let nf := kc.ordinary.size
                  let nr := kc.recursive.size
                  if spC.length == np + nf + nr then
                    let cargs := Array.mk spC.reverse
                    let vf? := match fi with
                      | .inl f => if f < nf then cargs[np + f]? else none
                      | .inr r => if r < nr then cargs[np + nf + r]? else none
                    match vf? with
                    | some vf => do
                      let v' ← foldrSpineMStore (applyFn) vf sp
                      whnfFn unfoldDelta vctx v'
                    | none => pure v
                  else pure v
                | none => pure v
              | _ => pure v
            else pure v
          | _ => pure v
        | .structProj pos s f _ _ vmaj => do
          let maj' ← whnfFn true vctx vmaj
          match maj' with
          | .neutral (.head (.ctor pos' s' c' _)) spC =>
            if pos' == pos && s' == s && c' == 0 then
              match kE[pos]? with
              | some (.inductive kI) =>
                match kI.ctors[s]?.bind (·[0]?) with
                | some kc =>
                  let np := kI.params.size
                  let nf := kc.ordinary.size
                  if spC.length == np + nf && f < nf then
                    let cargs := Array.mk spC.reverse
                    match cargs[np + f]? with
                    | some vf => do
                      let v' ← foldrSpineMStore (applyFn) vf sp
                      whnfFn unfoldDelta vctx v'
                    | none => pure v
                  else pure v
                | none => pure v
              | _ => pure v
            else pure v
          | _ => pure v
        | .head (.quot pos .lift _) =>
          match splitHeadArgs sp 6 with
          | some (qargs, rest) => do
            let vf ← StoreM.ofOption qargs[3]?
            let va ← StoreM.ofOption qargs[5]?
            let qa' ← whnfFn true vctx va
            match qa' with
            | .neutral (.head (.quot pos' .mk _)) spMk =>
              if pos' == pos && spMk.length == 3 then
                match spMk[0]? with
                | some a => do
                  let vr ← applyFn vf a
                  let v' ← foldrSpineMStore (applyFn) vr rest
                  whnfFn unfoldDelta vctx v'
                | none => pure v
              else pure v
            | _ => pure v
          | none => pure v
        | .head (.quot pos .ind _) =>
          match splitHeadArgs sp 5 with
          | some (qargs, rest) => do
            let vf ← StoreM.ofOption qargs[3]?
            let va ← StoreM.ofOption qargs[4]?
            let qa' ← whnfFn true vctx va
            match qa' with
            | .neutral (.head (.quot pos' .mk _)) spMk =>
              if pos' == pos && spMk.length == 3 then
                match spMk[0]? with
                | some a => do
                  let vr ← applyFn vf a
                  let v' ← foldrSpineMStore (applyFn) vr rest
                  whnfFn unfoldDelta vctx v'
                | none => pure v
              else pure v
            | _ => pure v
          | none => pure v
        | .head (.recr pos sNat fls fl) =>
          match kE[pos]? with
          | some (.inductive kI) =>
            let nidx? := match sNat with
              | .inl s₀ => (kI.indices[s₀]?).map Array.size
              | .inr a => (kI.auxSorts[a]?).map KAuxSort.nindices
            match nidx? with
            | none => pure v
            | some nidx =>
              let np := kI.params.size
              let nm := kI.motiveCount
              let nmin := kI.minorCount
              let arity := np + nm + nmin + nidx + 1
              match splitHeadArgs sp arity with
              | none => pure v
              | some (rargs, rest) =>
                let vps := rargs.extract 0 np
                let vms := rargs.extract np (np + nm)
                let vmins := rargs.extract (np + nm) (np + nm + nmin)
                let vis := rargs.extract (np + nm + nmin) (np + nm + nmin + nidx)
                let vmaj := rargs[np + nm + nmin + nidx]!
                match sNat with
                | .inl s₀ => fun st0 =>
                  if kI.isK && s₀ == 0 then
                    match kI.ctors[0]?.bind (·[0]?) with
                    | some kc =>
                      match mapMStore (evalFn · (VEnv.mk fls vps.toList.reverse))
                          kc.targetIndices st0 with
                      | .ok (ctorIs, stA) =>
                        let (eqOk, stB) := all2ArrStore (convFn vctx) vis ctorIs stA
                        if eqOk then
                          match vmins[kI.minorIdx (.inl 0) 0]? with
                          | some vmin =>
                            (do
                              let v' ← foldrSpineMStore (applyFn) vmin rest
                              whnfFn unfoldDelta vctx v') stB
                          | none => .ok (v, stB)
                        else if stB.hitFuel then .error true else .ok (v, stB)
                      | .error hf => .error hf
                    | none => .ok (v, st0)
                  else if kI.isStructure && s₀ == 0 && !kLevelEq ℓ (kI.level.inst fls) .zero && !vmaj.isCtorHead then
                    (match kI.ctors[0]?.bind (·[0]?), vmins[0]? with
                    | some kc, some vmin => do
                      let projs := Array.ofFn fun f : Fin kc.ordinary.size =>
                        Val.neutral (.structProj pos 0 f.val fls vps vmaj) []
                      let r1 ← foldlMStore (applyFn) vmin projs
                      let v' ← foldrSpineMStore (applyFn) r1 rest
                      whnfFn unfoldDelta vctx v'
                    | _, _ => pure v) st0
                  else
                    (do
                      let majRaw ← whnfFn true vctx vmaj
                      let maj' := match majRaw with
                        | .neutral (.natLit npNat num) [] =>
                          if npNat == pos && s₀ == 0 then natLitExpand1 npNat num else majRaw
                        | _ => majRaw
                      match maj' with
                      | .neutral (.head (.ctor pos' s' c _)) spC =>
                        if pos' == pos && s' == s₀ then
                          match kI.ctors[s₀]?.bind (·[c]?), vmins[kI.minorIdx (.inl s₀) c]? with
                          | some kc, some vmin =>
                            let nf := kc.ordinary.size
                            let nr := kc.recursive.size
                            if spC.length == np + nf + nr then do
                              let cargs := Array.mk spC.reverse
                              let vfds := cargs.extract np (np + nf)
                              let vrec := cargs.extract (np + nf) (np + nf + nr)
                              let psRev := vps.toList.reverse
                              let fdsRev := vfds.toList.reverse
                              let msRev := vms.toList.reverse
                              let minsRev := vmins.toList.reverse
                              let ihs ← mapMStore (fun idx : Fin kc.recursive.size => do
                                let krf := kc.recursive[idx]
                                let r := vrec[idx.val]!
                                if krf.tele.isEmpty then
                                  let ihIs ← mapMStore
                                    (evalFn · (VEnv.mk fls (fdsRev ++ psRev))) krf.indices
                                  pure (Val.neutral (.head (.recr pos krf.target fls fl))
                                    ((vps ++ vms ++ vmins ++ ihIs ++ #[r]).toList.reverse))
                                else
                                  let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                                    vms.size vmins.size vfds.size krf.target krf.tele krf.indices
                                  let ihEnv := VEnv.mk (fls.push fl)
                                    (fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
                                  evalFn ihExpr ihEnv)
                                (Array.ofFn fun idx : Fin kc.recursive.size => idx)
                              let r1 ← foldlMStore (applyFn) vmin vfds
                              let r2 ← foldlMStore (applyFn) r1 vrec
                              let r3 ← foldlMStore (applyFn) r2 ihs
                              let v' ← foldrSpineMStore (applyFn) r3 rest
                              whnfFn unfoldDelta vctx v'
                            else pure v
                          | _, _ => pure v
                        else pure v
                      | _ => pure v) st0
                | .inr a =>
                  match kI.auxSorts[a]? with
                  | some kaux =>
                    match kE[kaux.containerPos]? with
                    | some (.inductive kIa) => fun st0 =>
                      let (kHit?, st1) : Option Val × Store :=
                        match kIa.ctors[kaux.sort]? with
                        | some ctors =>
                          if ctors.size == 1 then
                            let kcA := ctors[0]!
                            match kaux.ctors[0]? with
                            | some kac =>
                              let auxLs := kaux.levels.map (FLevel.inst fls)
                              if kcA.ordinary.isEmpty && kcA.recursive.isEmpty &&
                                  kac.ihFieldPos.isEmpty &&
                                  kLevelEq ℓ (kIa.level.inst auxLs) .zero then
                                match mapMStore (evalFn · (VEnv.mk fls vps.toList.reverse))
                                    kaux.params st0 with
                                | .ok (vauxPs, stA) =>
                                  match mapMStore (evalFn · (VEnv.mk auxLs vauxPs.toList.reverse))
                                      kcA.targetIndices stA with
                                  | .ok (ctorIs, stB) =>
                                    let (eqOk, stC) := all2ArrStore (convFn vctx) vis ctorIs stB
                                    if eqOk then (vmins[kI.minorIdx (.inr a) 0]?, stC)
                                    else (none, stC)
                                  | .error hf => (none, { stA with hitFuel := stA.hitFuel || hf })
                                | .error hf => (none, { st0 with hitFuel := st0.hitFuel || hf })
                              else (none, st0)
                            | none => (none, st0)
                          else (none, st0)
                        | none => (none, st0)
                      match kHit? with
                      | some vmin =>
                        (do
                          let v' ← foldrSpineMStore (applyFn) vmin rest
                          whnfFn unfoldDelta vctx v') st1
                      | none =>
                        if kIa.isStructure && kaux.sort == 0 &&
                            !kLevelEq ℓ (kIa.level.inst (kaux.levels.map (fun l : FLevel => l.inst fls))) .zero &&
                            !vmaj.isCtorHead then
                          (match (kIa.ctors[0]?.bind (·[0]?) : Option KCtor),
                                 (kaux.ctors[0]? : Option KAuxCtor),
                                 (vmins[kI.minorIdx (.inr a) 0]? : Option Val) with
                          | some kcA, some kac, some vmin =>
                            if kcA.ordinary.size == kac.ctorNfields && kac.ctorNrecFields == 0 then do
                              let auxLs := kaux.levels.map (fun l : FLevel => l.inst fls)
                              let vauxPs ← mapMStore
                                (evalFn · (VEnv.mk fls vps.toList.reverse)) kaux.params
                              let projs := Array.ofFn fun f : Fin kcA.ordinary.size =>
                                Val.neutral (.structProj kaux.containerPos 0 f.val auxLs vauxPs vmaj) []
                              let psRev := vps.toList.reverse
                              let fdsRev := projs.toList.reverse
                              let msRev := vms.toList.reverse
                              let minsRev := vmins.toList.reverse
                              let ihs ← mapMStore (fun idx : Fin kac.ihFieldPos.size => do
                                let fp := kac.ihFieldPos[idx]
                                let target ← StoreM.ofOption kac.ihTarget[idx.val]?
                                let tele ← StoreM.ofOption kac.ihTele[idx.val]?
                                let idxs ← StoreM.ofOption kac.ihIndices[idx.val]?
                                let r ← StoreM.ofOption projs[fp]?
                                if tele.isEmpty then
                                  let ihIs ← mapMStore
                                    (evalFn · (VEnv.mk fls (fdsRev ++ psRev))) idxs
                                  pure (Val.neutral (.head (.recr pos target fls fl))
                                    ((vps ++ vms ++ vmins ++ ihIs ++ #[r]).toList.reverse))
                                else
                                  let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                                    vms.size vmins.size projs.size target tele idxs
                                  let ihEnv := VEnv.mk (fls.push fl)
                                    (fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
                                  evalFn ihExpr ihEnv)
                                (Array.ofFn fun idx : Fin kac.ihFieldPos.size => idx)
                              let r1 ← foldlMStore (applyFn) vmin projs
                              let r2 ← foldlMStore (applyFn) r1 ihs
                              let v' ← foldrSpineMStore (applyFn) r2 rest
                              whnfFn unfoldDelta vctx v'
                            else pure v
                          | _, _, _ => pure v) st1
                        else
                          (do
                            let maj' ← whnfFn true vctx vmaj
                            match maj' with
                            | .neutral (.head (.ctor cPos cSort c _)) spC =>
                              if cPos == kaux.containerPos && cSort == kaux.sort then
                                match kaux.ctors[c]?, vmins[kI.minorIdx (.inr a) c]? with
                                | some kac, some vmin =>
                                  let npA := kIa.params.size
                                  let nfA := kac.ctorNfields
                                  let nrA := kac.ctorNrecFields
                                  if spC.length == npA + nfA + nrA then do
                                    let cargs := Array.mk spC.reverse
                                    let vfds := cargs.extract npA (npA + nfA)
                                    let vrec := cargs.extract (npA + nfA) (npA + nfA + nrA)
                                    let psRev := vps.toList.reverse
                                    let fdsRev := vfds.toList.reverse
                                    let recRev := vrec.toList.reverse
                                    let msRev := vms.toList.reverse
                                    let minsRev := vmins.toList.reverse
                                    let ihs ← mapMStore (fun idx : Fin kac.ihFieldPos.size => do
                                      let fp := kac.ihFieldPos[idx]
                                      let target ← StoreM.ofOption kac.ihTarget[idx.val]?
                                      let tele ← StoreM.ofOption kac.ihTele[idx.val]?
                                      let idxs ← StoreM.ofOption kac.ihIndices[idx.val]?
                                      let r ← StoreM.ofOption (if fp < vfds.size then vfds[fp]? else vrec[fp - vfds.size]?)
                                      if tele.isEmpty then
                                        let ihIs ← mapMStore
                                          (evalFn · (VEnv.mk fls (recRev ++ fdsRev ++ psRev))) idxs
                                        pure (Val.neutral (.head (.recr pos target fls fl))
                                          ((vps ++ vms ++ vmins ++ ihIs ++ #[r]).toList.reverse))
                                      else
                                        let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                                          vms.size vmins.size (vfds.size + vrec.size) target tele idxs
                                        let ihEnv := VEnv.mk (fls.push fl)
                                          (recRev ++ fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
                                        evalFn ihExpr ihEnv)
                                      (Array.ofFn fun idx : Fin kac.ihFieldPos.size => idx)
                                    let r1 ← foldlMStore (applyFn) vmin vfds
                                    let r2 ← foldlMStore (applyFn) r1 vrec
                                    let r3 ← foldlMStore (applyFn) r2 ihs
                                    let v' ← foldrSpineMStore (applyFn) r3 rest
                                    whnfFn unfoldDelta vctx v'
                                  else pure v
                                | _, _ => pure v
                              else pure v
                            | _ => pure v) st1
                    | _ => pure v
                  | none => pure v
          | _ => pure v
        | _ => pure v
      | _ => pure v
        match (if shouldCacheWhnf ka unfoldDelta v then chargeWhnfProbe stIn else some stIn) with
        | none => .error true
        | some stCh => body stCh) st

def whnfToNatMStep (whnfFn : Bool → VCtx → Val → StoreM Val)
    (whnfToNatFn : VCtx → Nat → Val → StoreM (Option Nat))
    (vctx : VCtx) (natPos : Nat) (v : Val) (st : Store) : Except Bool (Option Nat × Store) :=
    match whnfFn true vctx v st with
    | .error hf => .error hf
    | .ok (w, st1) =>
      match w with
      | .neutral (.natLit np n) [] => .ok (if np == natPos then some n else none, st1)
      | .neutral (.head (.ctor pos 0 0 fls)) [] =>
        .ok (if pos == natPos && fls.isEmpty then some 0 else none, st1)
      | .neutral (.head (.ctor pos 0 1 fls)) [vr] =>
        if pos == natPos && fls.isEmpty then
          match whnfToNatFn vctx natPos vr st1 with
          | .ok (some n, st2) => .ok (some (n + 1), st2)
          | .ok (none, st2) => .ok (none, st2)
          | .error hf => .error hf
        else .ok (none, st1)
      | _ => .ok (none, st1)

def inferValMStep (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (evalFn : KExpr → VEnv → StoreM Val)
    (whnfFn : Bool → VCtx → Val → StoreM Val)
    (inferValFn : VCtx → Val → StoreM Val)
    (inferOnlyFn : VCtx → KExpr → VEnv → StoreM Val)
    (vctx : VCtx) (v : Val) (st : Store) : Except Bool (Val × Store) :=
    withCache (shouldCacheInferVal v) (·.inferValCache) (fun s m => { s with inferValCache := m })
      (vctx, v)
      (match v with
      | .sort fl => pure (.sort fl.succ)
      | .lam dom ρ body => do
        let vd ← evalFn dom ρ
        pure (.lamType vd ρ body)
      | .pi dom ρ body => do
        let td ← inferOnlyFn vctx dom ρ
        let wtd ← whnfFn true vctx td
        match wtd with
        | .sort u => do
          let vd ← evalFn dom ρ
          let vctx' := vctx.push vd
          let tb ← inferOnlyFn vctx' body (ρ.push (.neutral (.var vctx.size) []))
          let wtb ← whnfFn true vctx' tb
          match wtb with
          | .sort w => pure (.sort (u.imax w))
          | _ => StoreM.fail
        | _ => StoreM.fail
      | .lamType vd ρ body => do
        let td ← inferValFn vctx vd
        let wtd ← whnfFn true vctx td
        match wtd with
        | .sort u => do
          let vctx' := vctx.push vd
          let tbt ← inferOnlyFn vctx' body (ρ.push (.neutral (.var vctx.size) []))
          let tB ← inferValFn vctx' tbt
          let wtB ← whnfFn true vctx' tB
          match wtB with
          | .sort w => pure (.sort (u.imax w))
          | _ => StoreM.fail
        | _ => StoreM.fail
      | .neutral h sp => do
        let thM : StoreM Val :=
          match h with
          | .var lvl => StoreM.ofOption vctx.tys[lvl]?
          | .const pos fls => do
            let (_, ty) ← StoreM.ofOption (getConstType kE pos)
            evalFn ty (VEnv.mk fls [])
          | .head kh => do
            let (lsEnv, tyKExpr) ← StoreM.ofOption (headTypeKExpr kE kh)
            evalFn tyKExpr (VEnv.mk lsEnv [])
          | .structProj pos s f fls vps vmaj =>
            match kE[pos]? with
            | some (.inductive kI) => do
              let kc ← StoreM.ofOption (kI.ctors[s]?.bind (·[0]?))
              let fd ← StoreM.ofOption kc.ordinary[f]?
              let prevProjs := Array.ofFn fun i : Fin f =>
                Val.neutral (.structProj pos s i.val fls vps vmaj) []
              evalFn fd.type (VEnv.mk fls (prevProjs.toList.reverse ++ vps.toList.reverse))
            | _ => StoreM.fail
          | .natLit np _ => pure (.neutral (.head (.ind np 0 #[])) [])
          | .strLit spStr _ =>
            match ka.strPos? with
            | some sa =>
              if sa.pos == spStr then evalFn sa.stringType (VEnv.mk #[] [])
              else StoreM.fail
            | none => StoreM.fail
          | .proj pu p s fi vmaj => do
            let tmaj ← inferValFn vctx vmaj
            let wtmaj ← whnfFn true vctx tmaj
            match wtmaj with
            | .neutral (.head (.ind p' s' fls)) spI =>
              StoreM.guard (p' == p && s' == s)
              let some (.inductive kI) := kE[p]? | StoreM.fail
              StoreM.guard (spI.length == kI.params.size)
              let some idxTele := kI.indices[s]? | StoreM.fail
              StoreM.guard idxTele.isEmpty
              let some cs := kI.ctors[s]? | StoreM.fail
              StoreM.guard (cs.size == 1)
              let some mb := kProjMotiveBody pu p s kI cs[0]! fls fi | StoreM.fail
              evalFn mb (VEnv.mk (FLevel.params ℓ) (vmaj :: spI))
            | _ => StoreM.fail
        let th ← thM
        foldrSpineMStore (fun tf va =>
          match tf with
          | .lamType _ ρ' body' => inferOnlyFn vctx body' (ρ'.push va)
          | _ => do
            let wtf ← whnfFn true vctx tf
            match wtf with
            | .pi _ ρ' body' => evalFn body' (ρ'.push va)
            | .lamType _ ρ' body' => inferOnlyFn vctx body' (ρ'.push va)
            | _ => StoreM.fail) th sp) st

def inferOnlyMStep (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (evalFn : KExpr → VEnv → StoreM Val)
    (whnfFn : Bool → VCtx → Val → StoreM Val)
    (inferValFn : VCtx → Val → StoreM Val)
    (inferOnlyFn : VCtx → KExpr → VEnv → StoreM Val)
    (vctx : VCtx) (e : KExpr) (ρ : VEnv) (st : Store) : Except Bool (Val × Store) :=
    withCache (shouldCacheInfer e) (·.inferOnlyCache) (fun s m => { s with inferOnlyCache := m })
      (vctx, e, ρ)
      (match e with
      | .bvar idx => do
        let v ← StoreM.ofOption ρ.values[idx]?
        inferValFn vctx v
      | .sort fl => pure (.sort (fl.inst ρ.levels).succ)
      | .lam dom body => do
        let vd ← evalFn dom ρ
        pure (.lamType vd ρ body)
      | .forallE dom body => do
        let td ← inferOnlyFn vctx dom ρ
        let wtd ← whnfFn true vctx td
        match wtd with
        | .sort u => do
          let vd ← evalFn dom ρ
          let vctx' := vctx.push vd
          let tb ← inferOnlyFn vctx' body (ρ.push (.neutral (.var vctx.size) []))
          let wtb ← whnfFn true vctx' tb
          match wtb with
          | .sort w => pure (.sort (u.imax w))
          | _ => StoreM.fail
        | _ => StoreM.fail
      | .letE _ val body => do
        let vv ← evalFn val ρ
        inferOnlyFn vctx body (ρ.push vv)
      | .app f a => do
        let tf ← inferOnlyFn vctx f ρ
        let va ← evalFn a ρ
        match tf with
        | .lamType _ ρ' body' => inferOnlyFn vctx body' (ρ'.push va)
        | _ => do
          let wtf ← whnfFn true vctx tf
          match wtf with
          | .pi _ ρ' body' => evalFn body' (ρ'.push va)
          | .lamType _ ρ' body' => inferOnlyFn vctx body' (ρ'.push va)
          | _ => StoreM.fail
      | .const pos fls => do
        let (_, ty) ← StoreM.ofOption (getConstType kE pos)
        evalFn ty (VEnv.mk (fls.map (·.inst ρ.levels)) [])
      | .head _ | .ind .. | .ctor .. | .recr .. | .quot .. | .quotMk .. | .quotLift .. | .quotInd .. =>
        match e.asHeadApp with
        | some (kh, args) => do
          let kh' := kh.instLevels ρ.levels
          let (lsEnv, tyKExpr) ← StoreM.ofOption (headTypeKExpr kE kh')
          let th ← evalFn tyKExpr (VEnv.mk lsEnv [])
          foldlMStore (fun tf arg => do
            let va ← evalFn arg ρ
            match tf with
            | .lamType _ ρ' body' => inferOnlyFn vctx body' (ρ'.push va)
            | _ => do
              let wtf ← whnfFn true vctx tf
              match wtf with
              | .pi _ ρ' body' => evalFn body' (ρ'.push va)
              | .lamType _ ρ' body' => inferOnlyFn vctx body' (ρ'.push va)
              | _ => StoreM.fail) th args
        | none => StoreM.fail
      | .natLit np _ => pure (.neutral (.head (.ind np 0 #[])) [])
      | .strLit spStr _ =>
        match ka.strPos? with
        | some sa =>
          if sa.pos == spStr then evalFn sa.stringType (VEnv.mk #[] [])
          else StoreM.fail
        | none => StoreM.fail
      | .proj pu p s fi e => do
        let tmaj ← inferOnlyFn vctx e ρ
        let wtmaj ← whnfFn true vctx tmaj
        match wtmaj with
        | .neutral (.head (.ind p' s' fls)) spI =>
          StoreM.guard (p' == p && s' == s)
          let some (.inductive kI) := kE[p]? | StoreM.fail
          StoreM.guard (spI.length == kI.params.size)
          let some idxTele := kI.indices[s]? | StoreM.fail
          StoreM.guard idxTele.isEmpty
          let some cs := kI.ctors[s]? | StoreM.fail
          StoreM.guard (cs.size == 1)
          let some mb := kProjMotiveBody pu p s kI cs[0]! fls fi | StoreM.fail
          let vmaj ← evalFn e ρ
          evalFn mb (VEnv.mk (FLevel.params ℓ) (vmaj :: spI))
        | _ => StoreM.fail) st

def convMStep (kE : KEnv) (ℓ : Nat)
    (evalFn : KExpr → VEnv → StoreM Val)
    (applyFn : Val → Val → StoreM Val)
    (whnfFn : Bool → VCtx → Val → StoreM Val)
    (inferValFn : VCtx → Val → StoreM Val)
    (inferOnlyFn : VCtx → KExpr → VEnv → StoreM Val)
    (convFn : VCtx → Val → Val → Store → Bool × Store)
    (vctx : VCtx) (v₁ v₂ : Val) (st : Store) : Bool × Store :=
    withConvCache vctx v₁ v₂ (fun st =>
      let (recrPreOk, st0) := convRecrPreM ℓ (convFn vctx) v₁ v₂ st
      if recrPreOk then (true, st0)
      else if probeAborted st0 then (false, { st0 with hitFuel := true })
      else
      let st0 := { st0 with hitFuel := false }
      match whnfFn false vctx v₁ st0 with
        | .error hf => (false, { st0 with hitFuel := st0.hitFuel || hf })
        | .ok (w₁, st1) =>
          match whnfFn false vctx v₂ st1 with
          | .error hf => (false, { st1 with hitFuel := st1.hitFuel || hf })
          | .ok (w₂, st2) =>
            if w₁ == w₂ then (true, st2)
            else
              match w₁, w₂ with
              | .sort l₁, .sort l₂ => (kLevelEq ℓ l₁ l₂, st2)
              | .pi d₁ ρ₁ b₁, .pi d₂ ρ₂ b₂ =>
                match evalFn d₁ ρ₁ st2 with
                | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
                | .ok (vd₁, st3) =>
                  match evalFn d₂ ρ₂ st3 with
                  | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
                  | .ok (vd₂, st4) =>
                    let (domOk, st5) := convFn vctx vd₁ vd₂ st4
                    if domOk then
                      let x := Val.neutral (.var vctx.size) []
                      let vctx' := vctx.push vd₁
                      match evalFn b₁ (ρ₁.push x) st5 with
                      | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
                      | .ok (vb₁, st6) =>
                        match evalFn b₂ (ρ₂.push x) st6 with
                        | .error hf => (false, { st6 with hitFuel := st6.hitFuel || hf })
                        | .ok (vb₂, st7) => convFn vctx' vb₁ vb₂ st7
                    else (false, st5)
              | .pi d₁ ρ₁ b₁, .lamType vd₂ ρ₂ b₂ =>
                match evalFn d₁ ρ₁ st2 with
                | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
                | .ok (vd₁, st3) =>
                  let (domOk, st4) := convFn vctx vd₁ vd₂ st3
                  if domOk then
                    let x := Val.neutral (.var vctx.size) []
                    let vctx' := vctx.push vd₁
                    match evalFn b₁ (ρ₁.push x) st4 with
                    | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
                    | .ok (vb₁, st5) =>
                      match inferOnlyFn vctx' b₂ (ρ₂.push x) st5 with
                      | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
                      | .ok (vb₂, st6) => convFn vctx' vb₁ vb₂ st6
                  else (false, st4)
              | .lamType vd₁ ρ₁ b₁, .pi d₂ ρ₂ b₂ =>
                match evalFn d₂ ρ₂ st2 with
                | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
                | .ok (vd₂, st3) =>
                  let (domOk, st4) := convFn vctx vd₁ vd₂ st3
                  if domOk then
                    let x := Val.neutral (.var vctx.size) []
                    let vctx' := vctx.push vd₁
                    match inferOnlyFn vctx' b₁ (ρ₁.push x) st4 with
                    | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
                    | .ok (vb₁, st5) =>
                      match evalFn b₂ (ρ₂.push x) st5 with
                      | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
                      | .ok (vb₂, st6) => convFn vctx' vb₁ vb₂ st6
                  else (false, st4)
              | .lamType vd₁ ρ₁ b₁, .lamType vd₂ ρ₂ b₂ =>
                let (domOk, st3) := convFn vctx vd₁ vd₂ st2
                if domOk then
                  let x := Val.neutral (.var vctx.size) []
                  let vctx' := vctx.push vd₁
                  match inferOnlyFn vctx' b₁ (ρ₁.push x) st3 with
                  | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
                  | .ok (vb₁, st4) =>
                    match inferOnlyFn vctx' b₂ (ρ₂.push x) st4 with
                    | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
                    | .ok (vb₂, st5) => convFn vctx' vb₁ vb₂ st5
                else (false, st3)
              | .lam d₁ ρ₁ b₁, .lam d₂ ρ₂ b₂ =>
                -- Peel lambdas directly without calling `convProofIrrelM` at every binder
                -- (matching `nbe.rs::conv_lambdas`): avoids O(depth^2) `inferValM` on nested
                -- lambdas while preserving completeness (proof irrelevance still fires on the
                -- innermost non-lambda body).
                match evalFn d₁ ρ₁ st2 with
                | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
                | .ok (vd₁, st3) =>
                  match evalFn d₂ ρ₂ st3 with
                  | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
                  | .ok (vd₂, st4) =>
                    let (domOk, st5) := convFn vctx vd₁ vd₂ st4
                    if domOk then
                      let x := Val.neutral (.var vctx.size) []
                      let vctx' := vctx.push vd₁
                      match evalFn b₁ (ρ₁.push x) st5 with
                      | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
                      | .ok (vb₁, st6) =>
                        match evalFn b₂ (ρ₂.push x) st6 with
                        | .error hf => (false, { st6 with hitFuel := st6.hitFuel || hf })
                        | .ok (vb₂, st7) => convFn vctx' vb₁ vb₂ st7
                    else (false, st5)
              | .lam d₁ ρ₁ b₁, w₂ =>
                match convProofIrrelM kE ℓ (inferValFn vctx)
                  (whnfFn true vctx) (convFn vctx) w₁ w₂ st2 with
                | (some b, st3) => (b, st3)
                | (none, st3) =>
                  if probeAborted st3 then (false, { st3 with hitFuel := true })
                  else
                  match getDefInfo kE w₂ with
                  | some (_, fls₂, val₂, _, sp₂) =>
                    match evalFn val₂ (VEnv.mk fls₂ []) st3 with
                    | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
                    | .ok (vb, st4) =>
                      match foldrSpineMStore (applyFn) vb sp₂ st4 with
                      | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
                      | .ok (w₂', st5) => convFn vctx w₁ w₂' st5
                  | none =>
                    match evalFn d₁ ρ₁ st3 with
                    | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
                    | .ok (vd₁, st4) =>
                      match inferValFn vctx w₂ st4 with
                      | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
                      | .ok (t₂, st5) =>
                        match whnfFn true vctx t₂ st5 with
                        | .ok (.pi d₂ ρ₂ _, st6) =>
                          match evalFn d₂ ρ₂ st6 with
                          | .error hf => (false, { st6 with hitFuel := st6.hitFuel || hf })
                          | .ok (vd₂, st7) =>
                            let (domOk, st8) := convFn vctx vd₁ vd₂ st7
                            if domOk then
                              let x := Val.neutral (.var vctx.size) []
                              let vctx' := vctx.push vd₁
                              match evalFn b₁ (ρ₁.push x) st8 with
                              | .error hf => (false, { st8 with hitFuel := st8.hitFuel || hf })
                              | .ok (vb₁, st9) =>
                                match applyFn w₂ x st9 with
                                | .error hf => (false, { st9 with hitFuel := st9.hitFuel || hf })
                                | .ok (vb₂, st10) => convFn vctx' vb₁ vb₂ st10
                            else (false, st8)
                        | .ok (.lamType vd₂ _ _, st6) =>
                          let (domOk, st7) := convFn vctx vd₁ vd₂ st6
                          if domOk then
                            let x := Val.neutral (.var vctx.size) []
                            let vctx' := vctx.push vd₁
                            match evalFn b₁ (ρ₁.push x) st7 with
                            | .error hf => (false, { st7 with hitFuel := st7.hitFuel || hf })
                            | .ok (vb₁, st8) =>
                              match applyFn w₂ x st8 with
                              | .error hf => (false, { st8 with hitFuel := st8.hitFuel || hf })
                              | .ok (vb₂, st9) => convFn vctx' vb₁ vb₂ st9
                          else (false, st7)
                        | .ok (_, st6) => (false, st6)
                        | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
              | w₁, .lam _ _ _ =>
                match convProofIrrelM kE ℓ (inferValFn vctx)
                  (whnfFn true vctx) (convFn vctx) w₁ w₂ st2 with
                | (some b, st3) => (b, st3)
                | (none, st3) =>
                  if probeAborted st3 then (false, { st3 with hitFuel := true })
                  else
                  match getDefInfo kE w₁ with
                  | some (_, fls₁, val₁, _, sp₁) =>
                    match evalFn val₁ (VEnv.mk fls₁ []) st3 with
                    | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
                    | .ok (vb, st4) =>
                      match foldrSpineMStore (applyFn) vb sp₁ st4 with
                      | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
                      | .ok (w₁', st5) => convFn vctx w₁' w₂ st5
                  | none => convFn vctx w₂ w₁ st3
              | _, _ =>
                let (sameDef, st2b) := convSameHeadDefM kE ℓ vctx (convFn vctx) w₁ w₂ st2
                if sameDef then (true, st2b)
                else if probeAborted st2b then (false, { st2b with hitFuel := true })
                else
                  match convProofIrrelM kE ℓ (inferValFn vctx)
                    (whnfFn true vctx) (convFn vctx) w₁ w₂ st2b with
                  | (some b, st3) => (b, st3)
                  | (none, st3) =>
                    if probeAborted st3 then (false, { st3 with hitFuel := true })
                    else
                      convWildcardM kE ℓ (evalFn) (applyFn)
                        (whnfFn true vctx) (inferValFn vctx)
                        (convFn vctx) w₁ w₂ st3) st

def quoteMStep (kE : KEnv)
    (evalFn : KExpr → VEnv → StoreM Val)
    (inferOnlyFn : VCtx → KExpr → VEnv → StoreM Val)
    (quoteFn : VCtx → Val → StoreM KExpr)
    (vctx : VCtx) (v : Val) (st : Store) : Except Bool (KExpr × Store) :=
    ((match v with
    | .sort fl => pure (.sort fl)
    | .lam dom ρ body => do
      let vd ← evalFn dom ρ
      let qd ← quoteFn vctx vd
      let vctx' := vctx.push vd
      let vb ← evalFn body (ρ.push (.neutral (.var vctx.size) []))
      let qb ← quoteFn vctx' vb
      pure (.lam qd qb)
    | .pi dom ρ body => do
      let vd ← evalFn dom ρ
      let qd ← quoteFn vctx vd
      let vctx' := vctx.push vd
      let vb ← evalFn body (ρ.push (.neutral (.var vctx.size) []))
      let qb ← quoteFn vctx' vb
      pure (.forallE qd qb)
    | .lamType vd ρ body => do
      let qd ← quoteFn vctx vd
      let vctx' := vctx.push vd
      let vb ← inferOnlyFn vctx' body (ρ.push (.neutral (.var vctx.size) []))
      let qb ← quoteFn vctx' vb
      pure (.forallE qd qb)
    | .neutral h sp => do
      let qhM : StoreM KExpr :=
        match h with
        | .var lvl =>
          if lvl < vctx.size then pure (.bvar (vctx.size - 1 - lvl)) else StoreM.fail
        | .const pos fls => pure (.const pos fls)
        | .head kh => pure (.head kh)
        | .structProj pos _ f fls vps vmaj =>
          match kE[pos]? with
          | some (.inductive kI) => do
            let qps ← mapMStore (quoteFn vctx) vps
            let qmaj ← quoteFn vctx vmaj
            pure (kQuoteStructProj pos kI fls qps f qmaj)
          | _ => StoreM.fail
        | .natLit np num => pure (.natLit np num)
        | .strLit spStr str => pure (.strLit spStr str)
        | .proj pu p s fi vmaj => do
          let qmaj ← quoteFn vctx vmaj
          pure (.proj pu p s fi qmaj)
      let qh ← qhM
      foldrSpineMStore (fun acc a => do
        let qa ← quoteFn vctx a
        pure (KExpr.app acc qa)) qh sp) : StoreM KExpr) st

def inferMStep (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (evalFn : KExpr → VEnv → StoreM Val)
    (whnfFn : Bool → VCtx → Val → StoreM Val)
    (inferValFn : VCtx → Val → StoreM Val)
    (inferOnlyFn : VCtx → KExpr → VEnv → StoreM Val)
    (convFn : VCtx → Val → Val → Store → Bool × Store)
    (inferFn : VCtx → KExpr → VEnv → StoreM Val)
    (checkGenericProjFn : Nat → Nat → Nat → KInductive → KCtor → Array FLevel → Sum Nat Nat → Option Bool)
    (vctx : VCtx) (e : KExpr) (ρ : VEnv) (st : Store) : Except Bool (Val × Store) :=
    withCache (shouldCacheInfer e) (·.inferCache) (fun s m => { s with inferCache := m })
      (vctx, e, ρ)
      (match e with
      | .bvar idx => do
        let v ← StoreM.ofOption ρ.values[idx]?
        inferValFn vctx v
      | .sort fl => do
        StoreM.guard (checkLevelValid ρ.levels.size fl)
        let fl' := fl.inst ρ.levels
        pure (.sort fl'.succ)
      | .const pos fls => do
        let (nlevels, ty) ← StoreM.ofOption (getConstType kE pos)
        StoreM.guard (fls.size == nlevels && checkLevelsValid ρ.levels.size fls)
        let ls' := fls.map (·.inst ρ.levels)
        evalFn ty (VEnv.mk ls' [])
      | .head _ | .ind .. | .ctor .. | .recr .. | .quot .. | .quotMk .. | .quotLift .. | .quotInd .. =>
        match e.asHeadApp with
        | some (kh, args) => do
          StoreM.guard (checkHeadValid kE ℓ ρ.levels kh && e.headArgSizesOk kE)
          let kh' := kh.instLevels ρ.levels
          let (lsEnv, tyKExpr) ← StoreM.ofOption (headTypeKExpr kE kh')
          let th ← evalFn tyKExpr (VEnv.mk lsEnv [])
          foldlMStore (fun tf arg => do
            let ta ← inferFn vctx arg ρ
            match tf with
            | .lamType vd ρ' body' => do
              StoreM.guardConv (convFn vctx ta vd)
              let va ← evalFn arg ρ
              inferOnlyFn vctx body' (ρ'.push va)
            | _ => do
              let wtf ← whnfFn true vctx tf
              match wtf with
              | .pi dom ρ' body' => do
                let vd ← evalFn dom ρ'
                StoreM.guardConv (convFn vctx ta vd)
                let va ← evalFn arg ρ
                evalFn body' (ρ'.push va)
              | .lamType vd ρ' body' => do
                StoreM.guardConv (convFn vctx ta vd)
                let va ← evalFn arg ρ
                inferOnlyFn vctx body' (ρ'.push va)
              | _ => StoreM.fail) th args
        | none => StoreM.fail
      | .natLit np _ => do
        StoreM.guard (ka.natPos? == some np)
        pure (.neutral (.head (.ind np 0 #[])) [])
      | .strLit spStr _ =>
        match ka.strPos? with
        | some sa => do
          StoreM.guard (sa.pos == spStr)
          evalFn sa.stringType (VEnv.mk #[] [])
        | none => StoreM.fail
      | .proj pu p s fi e => do
        StoreM.guard (ka.punitPos? == some pu)
        let tmaj ← inferFn vctx e ρ
        let wtmaj ← whnfFn true vctx tmaj
        match wtmaj with
        | .neutral (.head (.ind p' s' fls)) spI =>
          StoreM.guard (p' == p && s' == s)
          let some (.inductive kI) := kE[p]? | StoreM.fail
          StoreM.guard (spI.length == kI.params.size)
          let some cs := kI.ctors[s]? | StoreM.fail
          StoreM.guard (cs.size == 1)
          let some idxTele := kI.indices[s]? | StoreM.fail
          StoreM.guard idxTele.isEmpty
          let kc := cs[0]!
          let some mb := kProjMotiveBody pu p s kI kc fls fi | StoreM.fail
          StoreM.guardOpt (checkGenericProjFn pu p s kI kc fls fi)
          let vmaj ← evalFn e ρ
          evalFn mb (VEnv.mk (FLevel.params ℓ) (vmaj :: spI))
        | _ => StoreM.fail
      | .app f a => do
        let tf ← inferFn vctx f ρ
        let ta ← inferFn vctx a ρ
        match tf with
        | .lamType vd ρ' body' => do
          StoreM.guardConv (convFn vctx ta vd)
          let va ← evalFn a ρ
          inferOnlyFn vctx body' (ρ'.push va)
        | _ => do
          let wtf ← whnfFn true vctx tf
          match wtf with
          | .pi dom ρ' body' => do
            let vd ← evalFn dom ρ'
            StoreM.guardConv (convFn vctx ta vd)
            let va ← evalFn a ρ
            evalFn body' (ρ'.push va)
          | .lamType vd ρ' body' => do
            StoreM.guardConv (convFn vctx ta vd)
            let va ← evalFn a ρ
            inferOnlyFn vctx body' (ρ'.push va)
          | _ => StoreM.fail
      | .lam dom body => do
        let td ← inferFn vctx dom ρ
        let wtd ← whnfFn true vctx td
        match wtd with
        | .sort _ => do
          let vd ← evalFn dom ρ
          let vctx' := vctx.push vd
          let _ ← inferFn vctx' body (ρ.push (.neutral (.var vctx.size) []))
          pure (.lamType vd ρ body)
        | _ => StoreM.fail
      | .forallE dom body => do
        let td ← inferFn vctx dom ρ
        let wtd ← whnfFn true vctx td
        match wtd with
        | .sort u => do
          let vd ← evalFn dom ρ
          let vctx' := vctx.push vd
          let tb ← inferFn vctx' body (ρ.push (.neutral (.var vctx.size) []))
          let wtb ← whnfFn true vctx' tb
          match wtb with
          | .sort w => pure (.sort (u.imax w))
          | _ => StoreM.fail
        | _ => StoreM.fail
      | .letE ty val body => do
        let tty ← inferFn vctx ty ρ
        let wtty ← whnfFn true vctx tty
        match wtty with
        | .sort _ => do
          let vty ← evalFn ty ρ
          let tval ← inferFn vctx val ρ
          StoreM.guardConv (convFn vctx tval vty)
          let vval ← evalFn val ρ
          inferFn vctx body (ρ.push vval)
        | _ => StoreM.fail) st

def checkGenericProjStep (ℓ : Nat)
    (evalFn : KExpr → VEnv → StoreM Val)
    (whnfFn : Bool → VCtx → Val → StoreM Val)
    (inferFn : VCtx → KExpr → VEnv → StoreM Val)
    (checkGenericProjFn : Nat → Nat → Nat → KInductive → KCtor → Array FLevel → Sum Nat Nat → Option Bool)
    (pu p s : Nat) (kI : KInductive) (kc : KCtor) (fls : Array FLevel) (fi : Sum Nat Nat) : Option Bool :=
    let fastOk :=
      match fi with
      | .inl f =>
        if f < kc.ordinary.size then
          (List.range (f + 1)).all fun j =>
            match kc.ordinary[j]? with
            | some fd => kI.recAllowed ℓ fls (fd.level.inst fls)
            | none => false
        else false
      | .inr _ => false
    if fastOk then some true
    else
      let baseInfo? : Option (KExpr × Nat × Option FLevel) :=
        match fi with
        | .inl f => kc.ordinary[f]?.map fun fd => (fd.type, f, some (fd.level.inst fls))
        | .inr r => kc.recursive[r]?.map fun krf =>
            (kRecFieldTypeExpr p kI kc.ordinary.size krf, kc.ordinary.size, none)
      match baseInfo? with
      | none => some false
      | some (baseTy, nf, flExp?) =>
        if !baseTy.noProj then some false
        else
          match kProjMotiveBody pu p s kI kc fls fi with
          | none => some false
          | some mb =>
            let earlierRes : Option Bool :=
              listAllOpt (fun j =>
                if baseTy.mentions (nf - 1 - j) then
                  checkGenericProjFn pu p s kI kc fls (.inl j)
                else some true) (List.range nf)
            match earlierRes with
            | some true =>
              match buildGenericParamsM (evalFn) fls kI.params Store.empty with
              | .error hf => if hf then none else some false
              | .ok ((pAcc, pCtx), st1) =>
                let np := kI.params.size
                if pAcc.length == np && pCtx.size == np then
                  let vmajGen := Val.neutral (.var np) []
                  let vctxGen := pCtx.push (.neutral (.head (.ind p s fls)) pAcc)
                  let ρGen := VEnv.mk (FLevel.params ℓ) (vmajGen :: pAcc)
                  match inferFn vctxGen mb ρGen st1 with
                  | .error hf => if hf then none else some false
                  | .ok (tmb, st2) =>
                    match whnfFn true vctxGen tmb st2 with
                    | .ok (.sort v, _) =>
                      some (kI.recAllowed ℓ fls v &&
                        (match flExp? with | some flExp => kLevelEq ℓ v flExp | none => true))
                    | .ok (_, _) => some false
                    | .error hf => if hf then none else some false
                else some false
            | other => other

mutual

/-- Memoised evaluation of a `KExpr` in a value environment `ρ` (twin of `nbe.rs::eval`). -/
def evalM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → KExpr → VEnv → StoreM Val
  | 0, _, _, _ => .error true
  | fuel + 1, e, ρ, st =>
    evalMStep (evalM kE ka ℓ fuel) (applyM kE ka ℓ fuel) e ρ st

/-- Apply a value `vf` to an argument value `va` (β-reducing `.lam` immediately), threading `Store`. -/
def applyM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → Val → Val → StoreM Val
  | 0, _, _, _ => .error true
  | fuel + 1, vf, va, st =>
    match vf with
    | .lam _ ρ body => evalM kE ka ℓ fuel body (ρ.push va) st
    | .neutral h sp => .ok (.neutral h (va :: sp), st)
    | _ => .error false

/-- Memoised weak-head normal form on values. -/
def whnfM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → Bool → VCtx → Val → StoreM Val
  | 0, _, _, _, _ => .error true
  | fuel + 1, unfoldDelta, vctx, v, st =>
    whnfMStep kE ka ℓ (evalM kE ka ℓ fuel) (applyM kE ka ℓ fuel) (whnfM kE ka ℓ fuel)
      (whnfToNatM kE ka ℓ fuel) (convM kE ka ℓ fuel) unfoldDelta vctx v st

/-- Reduce a value to a natural number literal (`Nat.zero` / `Nat.succ` / `.natLit`), threading `Store`. -/
def whnfToNatM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → VCtx → Nat → Val → StoreM (Option Nat)
  | 0, _, _, _, st => .ok (none, st)
  | fuel + 1, vctx, natPos, v, st =>
    whnfToNatMStep (whnfM kE ka ℓ fuel) (whnfToNatM kE ka ℓ fuel) vctx natPos v st

/-- Memoised conditional type inference on already-evaluated values. -/
def inferValM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → VCtx → Val → StoreM Val
  | 0, _, _, _ => .error true
  | fuel + 1, vctx, v, st =>
    inferValMStep kE ka ℓ (evalM kE ka ℓ fuel) (whnfM kE ka ℓ fuel)
      (inferValM kE ka ℓ fuel) (inferOnlyM kE ka ℓ fuel) vctx v st

/-- Memoised conditional type inference on denoted expressions. -/
def inferOnlyM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → VCtx → KExpr → VEnv → StoreM Val
  | 0, _, _, _, _ => .error true
  | fuel + 1, vctx, e, ρ, st =>
    inferOnlyMStep kE ka ℓ (evalM kE ka ℓ fuel) (whnfM kE ka ℓ fuel)
      (inferValM kE ka ℓ fuel) (inferOnlyM kE ka ℓ fuel) vctx e ρ st

/-- Memoised strong definitional equality (`DefEqSpec`) on runtime values `v₁, v₂`.
Checks `equalCache` (symmetric lookup) before WHNF, including at opened lambda body roots
(removable check #4), and caches every proved equality pair `(vctx, v₁, v₂)`. -/
def convM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → VCtx → Val → Val → Store → Bool × Store
  | 0, _, _, _, st => (false, { st with hitFuel := true })
  | fuel + 1, vctx, v₁, v₂, st =>
    convMStep kE ℓ (evalM kE ka ℓ fuel) (applyM kE ka ℓ fuel) (whnfM kE ka ℓ fuel)
      (inferValM kE ka ℓ fuel) (inferOnlyM kE ka ℓ fuel) (convM kE ka ℓ fuel) vctx v₁ v₂ st

/-- Quote a runtime value back to a `KExpr` (for `.proj` / diagnostics). -/
def quoteM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → VCtx → Val → StoreM KExpr
  | 0, _, _, _ => .error true
  | fuel + 1, vctx, v, st =>
    quoteMStep kE (evalM kE ka ℓ fuel) (inferOnlyM kE ka ℓ fuel) (quoteM kE ka ℓ fuel) vctx v st

/-- Memoised full type inference certifying denotation and typing of raw `KExpr`. -/
def inferM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → VCtx → KExpr → VEnv → StoreM Val
  | 0, _, _, _, _ => .error true
  | fuel + 1, vctx, e, ρ, st =>
    inferMStep kE ka ℓ (evalM kE ka ℓ fuel) (whnfM kE ka ℓ fuel) (inferValM kE ka ℓ fuel)
      (inferOnlyM kE ka ℓ fuel) (convM kE ka ℓ fuel) (inferM kE ka ℓ fuel)
      (checkGenericProj kE ka ℓ fuel) vctx e ρ st

/-- Verify `GenericProjOK` for field `fi` of unindexed single-constructor `(p, s, 0)` at `fls`.
Uses the O(f) `of_allRecAllowed` fast path whenever all ordinary fields `0..f` satisfy `recAllowed`,
and otherwise checks mentioned earlier fields recursively and checks `kProjMotiveBody` in the
generic parameter context `Γ₁`. Returns `some true` on success, `some false` on definite failure,
and `none` on fuel exhaustion. -/
def checkGenericProj (kE : KEnv) (ka : KAccel) (ℓ : Nat) :
    Nat → Nat → Nat → Nat → KInductive → KCtor → Array FLevel → Sum Nat Nat → Option Bool
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, pu, p, s, kI, kc, fls, fi =>
    checkGenericProjStep ℓ (evalM kE ka ℓ fuel) (whnfM kE ka ℓ fuel) (inferM kE ka ℓ fuel)
      (checkGenericProj kE ka ℓ fuel) pu p s kI kc fls fi

end

/-! ### Type conversion and pure entry points (starting from `Store.empty`) -/

/-- Memoised type conversion wrapper (`TypeEqSpec`). Directly delegates to strong `convM`. -/
def convTypesM (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) (vctx : VCtx) (v₁ v₂ : Val) (st : Store) : Bool × Store :=
  convM kE ka ℓ fuel vctx v₁ v₂ st

/-- Pure `eval` starting from `Store.empty`. -/
def eval (kE : KEnv) (ℓ fuel : Nat) (e : KExpr) (ρ : VEnv) (ka : KAccel := {}) : Option Val :=
  (evalM kE ka ℓ fuel e ρ Store.empty).toOption.map Prod.fst

/-- Pure `apply` starting from `Store.empty`. -/
def apply (kE : KEnv) (ℓ fuel : Nat) (vf va : Val) (ka : KAccel := {}) : Option Val :=
  (applyM kE ka ℓ fuel vf va Store.empty).toOption.map Prod.fst

/-- Pure `whnf` starting from `Store.empty`. -/
def whnf (kE : KEnv) (ℓ fuel : Nat) (unfoldDelta : Bool) (vctx : VCtx) (v : Val) (ka : KAccel := {}) : Option Val :=
  (whnfM kE ka ℓ fuel unfoldDelta vctx v Store.empty).toOption.map Prod.fst

/-- Pure `inferVal` starting from `Store.empty`. -/
def inferVal (kE : KEnv) (ℓ fuel : Nat) (vctx : VCtx) (v : Val) (ka : KAccel := {}) : Option Val :=
  (inferValM kE ka ℓ fuel vctx v Store.empty).toOption.map Prod.fst

/-- Pure `inferOnly` starting from `Store.empty`. -/
def inferOnly (kE : KEnv) (ℓ fuel : Nat) (vctx : VCtx) (e : KExpr) (ρ : VEnv) (ka : KAccel := {}) : Option Val :=
  (inferOnlyM kE ka ℓ fuel vctx e ρ Store.empty).toOption.map Prod.fst

/-- Pure `conv` starting from `Store.empty`. -/
def conv (kE : KEnv) (ℓ fuel : Nat) (vctx : VCtx) (v₁ v₂ : Val) (ka : KAccel := {}) : Bool :=
  (convM kE ka ℓ fuel vctx v₁ v₂ Store.empty).1

/-- Pure `convTypes` starting from `Store.empty`. -/
def convTypes (kE : KEnv) (ℓ fuel : Nat) (vctx : VCtx) (v₁ v₂ : Val) (ka : KAccel := {}) : Bool :=
  (convTypesM kE ka ℓ fuel vctx v₁ v₂ Store.empty).1

/-- Pure `quote` starting from `Store.empty`. -/
def quote (kE : KEnv) (ℓ fuel : Nat) (vctx : VCtx) (v : Val) (ka : KAccel := {}) : Option KExpr :=
  (quoteM kE ka ℓ fuel vctx v Store.empty).toOption.map Prod.fst

/-- Pure `infer` starting from `Store.empty`. -/
def infer (kE : KEnv) (ℓ fuel : Nat) (vctx : VCtx) (e : KExpr) (ρ : VEnv) (ka : KAccel := {}) : Option Val :=
  (inferM kE ka ℓ fuel vctx e ρ Store.empty).toOption.map Prod.fst

end Metalean.Checker.Value
