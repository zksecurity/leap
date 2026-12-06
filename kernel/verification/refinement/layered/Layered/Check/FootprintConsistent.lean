import Layered.Check.FootprintRestrict
import Metalean.SetSemantics.Consistency.Arithmetic
import Metalean.SetSemantics.Consistency.Builtin.False
import Metalean.SetSemantics.Consistency.RelativeSoundness
import Metalean.Builtin.Blocks

/-!
# Footprint Relative Soundness, Consistency, Arithmetic Transfer, and `sorryAx` Witness (M4 Part II)

Implements Theorem II.B (`footprint_relative_soundness_and_consistency`) from
`ideas/m4-entry-points-and-footprint.md` §5 over the concrete restricted environment
`R := footprint_structural_restriction tr Keep seed' hClosed` produced by Theorem II.A,
together with a concrete, non-vacuous end-to-end `sorryAx` witness (`sorryAx_footprint_witness`)
demonstrating:
- an unfiltered operational trace `witnessTrace` containing `Bool`, `False`,
  `sorryAx.{u} : (α : Sort u) → Bool → α`, a poisoned theorem
  `bad : False := sorryAx.{0} False Bool.false` (which genuinely inhabits `False` in the full
  realized environment `R.E`), and a `sorry`-free theorem
  `good : False → False := fun x => x`;
- exact dependency closure `PreErasureClosed witnessTrace witnessKeep` keeping only `{False, good}`
  and dropping `{Bool, sorryAx, bad}`;
- full model-existence, consistency (`R.E'.Con`), `Expr.falseTy` and public `False` exclusion
  (`¬ ∃ e, R.E'[.nil] ⊢ e : Expr.false ηF'`), and exact pre-erasure proof transport
  (`v'.mapHead R.ι.toHeadRen = v`) for `good` in `R.E'`.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Kernel
open Metalean Metalean.Checker.Value
open Leap.EndStatement hiding World
open Layered.Nbe

namespace Layered.Check

/-! ### 1. Per-Entry Modeled Prefix & Theorem II.B (`footprint_relative_soundness_and_consistency`) -/

/-- Per-entry semantic support predicate on a concrete restricted prefix `pre'`:
- Retained axioms are discharged either by `ClassicalAxiomOK E ty` (`Quot.sound`, `propext`,
  `Classical.choice`, or provable axioms) or by universal predecessor-model validity
  `∀ (m : Env.Model.{0} E) (ls : Fin ℓ → Level 0), ∃ v, v ∈ m.atoms[![]]⟦ty{ls}⟧`
  (covering arbitrary user-chosen consistent axioms without assuming a global model `m'`).
- Non-axiom entries (`def`, `opaque`, `quot`, ordinary `SetSmall` inductives, and genuinely nested
  `NestedSupported₀` inductives) satisfy `Entry.SetSupported E e`. -/
def StepModeled : ∀ {ζ : Sigs} {sig : Sig}, Env ζ → Entry ζ sig → Prop
  | _, .const .axiom ℓ, E, .axiom ty =>
    ClassicalAxiomOK E ty ∨
    ∀ (m : Env.Model.{0} E) (ls : Fin ℓ → Level 0), ∃ v, v ∈ m.atoms[![]]⟦ty{ls}⟧
  | _, _, E, e => Entry.SetSupported E e

/-- Entry-wise semantic support along a concrete environment prefix `pre : Env.Prefix E₀ E`. -/
def PreModeledOn {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ}
    (pre : Env.Prefix E₀ E) : Prop :=
  Env.Prefix.ForallEnv StepModeled pre

/-- Every `StepOK Entry.SetSupported` prefix satisfies `PreModeledOn`. -/
theorem preModeledOn_of_stepOK {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ}
    {pre : Env.Prefix E₀ E}
    (h : Env.Prefix.ForallEnv (StepOK Entry.SetSupported) pre) :
    PreModeledOn pre := by
  induction h with
  | refl => exact .refl
  | @step ζ₁ sig E₁ E₂ entry pre _ hentry ih =>
    refine .step ih ?_
    cases entry with
    | «axiom» ty => exact Or.inl hentry
    | «opaque» t => exact hentry
    | «def» t v => exact hentry
    | «inductive» I => exact hentry
    | quot ηeq => exact hentry

/-- Constructive model-extension fold along any well-formed `PreModeledOn` prefix above a modeled
seed `m₀ : Env.Model.{0} E₀`. Uses `Cardinal.exists_inaccessibles` via `Extend.setSupported`. -/
theorem model_of_preModeledOn {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ}
    (m₀ : Env.Model.{0} E₀) (pre : Env.Prefix E₀ E) (hE : EnvWF E)
    (h : PreModeledOn pre) :
    Nonempty (Env.Model.{0} E) := by
  induction pre with
  | refl => exact ⟨m₀⟩
  | @step ζ₁ sig E₁ E₂ entry pre ih =>
    have .snoc hE₂ hwf := hE
    have .step hpre hentry := h
    obtain ⟨m⟩ := ih m₀ hE₂ hpre
    cases entry with
    | «axiom» ty =>
      rcases hentry with hcl | hval
      · exact ⟨m.addAxiom (hcl.valid hE₂ m)⟩
      · exact ⟨m.addAxiom (hval m)⟩
    | «opaque» t => exact ⟨(Extend.setSupported hE₂ hwf nofun hentry m).1⟩
    | «def» t v => exact ⟨(Extend.setSupported hE₂ hwf nofun hentry m).1⟩
    | «inductive» I => exact ⟨(Extend.setSupported hE₂ hwf nofun hentry m).1⟩
    | quot ηeq => exact ⟨(Extend.setSupported hE₂ hwf nofun hentry m).1⟩

/-- **Theorem II.B (Footprint Relative Soundness, Consistency, and Arithmetic Transfer).**
Over the concrete restricted environment `(R.ζ', R.E', R.pre', R.ι, R.B')` constructed by
Theorem II.A (`footprint_structural_restriction tr Keep seed' hClosed`), given a restricted-seed
model `m₀ : Env.Model.{0} seed'.E₀'` and `PreModeledOn R.pre'`, there exists `m' : Env.Model.{0} R.E'`
establishing:
1. Consistency `R.E'.Con` and unprovability of `Expr.falseTy`;
2. Public `False` exclusion (`Metalean.False.not_inhabited`): for every `ηF : Head R.ζ' (.inductive False.sig)`,
   `¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF`;
3. Closed semantic validity for every closed typing derivable in `R.E'` (including every kept target);
4. First-order arithmetic transfer (`Metalean.arithmetic_transfer`) for every valid `ArithHeads R.ζ'`
   and closed `φ : ArithFormula H 0` sound in every model of `R.E'`. -/
theorem footprint_relative_soundness_and_consistency
    {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep)
    (hClosed : PreErasureClosed tr Keep)
    (m₀ : Env.Model.{0} seed'.E₀')
    (hSupp : PreModeledOn (footprint_structural_restriction tr Keep seed' hClosed).pre') :
    let R := footprint_structural_restriction tr Keep seed' hClosed
    ∃ m' : Env.Model.{0} R.E',
      R.E'.Con ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
      (∀ ηF : Head R.ζ' (.inductive False.sig),
        ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF) ∧
      (∀ {ℓ : Nat} {e' T' : Expr R.ζ' ℓ 0}, R.E'[.nil] ⊢ e' : T' →
        ∀ ls : Fin ℓ → Level 0, m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧) ∧
      (∀ (H : ArithHeads R.ζ'), H.Valid R.E' →
        ∀ (φ : ArithFormula H 0), (∀ m : Env.Model.{0} R.E', φ.Sound m.atoms) →
        (∃ e' : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e' : φ.toExpr) → φ.holds ![]) := by
  intro R
  obtain ⟨m'⟩ := model_of_preModeledOn m₀ R.pre' R.hE' hSupp
  have ⟨hCon, hNoFalseTy, hValid⟩ := Metalean.model_sound R.hE' m'
  refine ⟨m', hCon, hNoFalseTy, ?_, hValid, ?_⟩
  · intro ηF ⟨e, he⟩
    exact Metalean.False.not_inhabited m' ηF
      ⟨_, (Metalean.soundness m'.semDecls m'.semDeclRules R.hE' he ![] .nil).mem⟩
  · intro H hH φ hφ ⟨e', he'⟩
    exact Metalean.arithmetic_transfer R.hE' m' hH φ (hφ m') he'

/-- Specialization of Theorem II.B to a fresh empty run starting from `punitEnv` (`punitModel`). -/
theorem footprint_relative_soundness_from_empty
    {srcLevels : Nat → Option level_ast.Univ} {W₀ : World}
    (hDecl : ∀ n, W₀.decl n = none) (hNode : ∀ e, W₀.node e = none)
    (hSrc : ∀ l u, W₀.srcLevel l = some u → srcLevels l.val = some u)
    (hLvl : ∀ l u, W₀.level l = some u → RawUnivEval srcLevels l u)
    (hKnown : W₀.known = emptyKnown)
    {S₁ : RawState} (tr : RawOpTrace (RawState.empty srcLevels W₀) S₁)
    (Keep : Occurrence → Bool) (hClosed : PreErasureClosed tr Keep)
    (hSupp : PreModeledOn
      (footprint_structural_restriction
        (seed := SeedData.ofEmpty hDecl hNode hSrc hLvl hKnown)
        tr Keep (RestrictedSeed.ofEmpty hDecl hNode hSrc hLvl hKnown Keep) hClosed).pre') :
    let seed := SeedData.ofEmpty hDecl hNode hSrc hLvl hKnown
    let R := footprint_structural_restriction (seed := seed) tr Keep
      (RestrictedSeed.ofEmpty hDecl hNode hSrc hLvl hKnown Keep) hClosed
    ∃ m' : Env.Model.{0} R.E',
      R.E'.Con ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
      (∀ ηF : Head R.ζ' (.inductive False.sig),
        ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF) ∧
      (∀ {ℓ : Nat} {e' T' : Expr R.ζ' ℓ 0}, R.E'[.nil] ⊢ e' : T' →
        ∀ ls : Fin ℓ → Level 0, m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧) ∧
      (∀ (H : ArithHeads R.ζ'), H.Valid R.E' →
        ∀ (φ : ArithFormula H 0), (∀ m : Env.Model.{0} R.E', φ.Sound m.atoms) →
        (∃ e' : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e' : φ.toExpr) → φ.holds ![]) :=
  footprint_relative_soundness_and_consistency tr Keep
    (RestrictedSeed.ofEmpty hDecl hNode hSrc hLvl hKnown Keep) hClosed
    punitModel hSupp

private theorem head_position_inj {ζ : Sigs} {s₁ s₂ : Sig} {η₁ : Head ζ s₁} {η₂ : Head ζ s₂}
    (h : η₁.position = η₂.position) : s₁ = s₂ ∧ HEq η₁ η₂ := by
  induction η₁ with
  | here =>
    cases η₂ with
    | here => exact ⟨rfl, HEq.rfl⟩
    | there η₂' =>
      have := head_position_lt η₂'
      simp only [Head.position] at h; omega
  | there η₁' ih =>
    cases η₂ with
    | here =>
      have := head_position_lt η₁'
      simp only [Head.position] at h; omega
    | there η₂' =>
      obtain ⟨rfl, hh⟩ := ih h
      cases hh; exact ⟨rfl, HEq.rfl⟩

private theorem head_position_map {ζ₀ ζ₁ : Sigs} (p : ζ₀ ⟶ ζ₁) {sig : Sig} (η : Head ζ₀ sig) :
    (η.map p).position = η.position := by
  induction p with
  | refl => rfl
  | step _ ih => exact ih

private theorem sigs_length_le_of_prefix {ζ₀ ζ₁ : Sigs} (p : ζ₀ ⟶ ζ₁) : ζ₀.length ≤ ζ₁.length := by
  induction p with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_succ _)

private theorem sigs_trans_step_assoc
    {ζ₀ ζ₁ ζ₂ ζ₃ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {E₃ : Env ζ₃}
    (p₁ : Env.Prefix E₀ E₁) (p₂ : Env.Prefix E₁ E₂) (p₃ : Env.Prefix E₂ E₃) :
    (p₁.trans (p₂.trans p₃)).sigs = ((p₁.trans p₂).trans p₃).sigs := by
  induction p₃ with
  | refl => rfl
  | step _ ih =>
    change Sigs.Prefix.step (p₁.trans (p₂.trans _)).sigs = Sigs.Prefix.step ((p₁.trans p₂).trans _).sigs
    rw [ih]

private theorem forallEnv_of_suffix
    {p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop}
    {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre₁ : Env.Prefix E₀ E₁) (pre₂ : Env.Prefix E₁ E₂)
    (h : ∀ {ζ' sig} {E' : Env ζ'} (e : Entry ζ' sig) (q : Env.Prefix (E'.snoc e) E₂),
      (∀ η₀ : Head ζ₀ sig, Head.here.map q.sigs ≠ η₀.map (pre₁.trans pre₂).sigs) → p E' e) :
    Env.Prefix.ForallEnv p pre₁ := by
  induction pre₁ with
  | refl => exact .refl
  | @step ζ_mid sig _ E_mid entry pre₁' ih =>
    have hTransEq :
        (pre₁'.trans ((Env.Prefix.step Env.Prefix.refl : Env.Prefix E_mid (E_mid.snoc entry)).trans pre₂)).sigs =
        (pre₁'.step.trans pre₂).sigs :=
      sigs_trans_step_assoc pre₁' (.step .refl) pre₂
    refine .step (ih ((Env.Prefix.step Env.Prefix.refl).trans pre₂) (fun e q hne => h e q (fun η₀ => by
      simpa only [hTransEq] using hne η₀))) (h entry pre₂ ?_)
    intro η₀ hEq
    have hpos := congrArg Head.position hEq
    rw [head_position_map, head_position_map] at hpos
    have hlt : η₀.position < ζ₀.length := head_position_lt η₀
    have hle : ζ₀.length ≤ ζ_mid.length := sigs_length_le_of_prefix pre₁'.sigs
    simp only [Head.position] at hpos
    omega

/-- Black-box criterion for `PreModeledOn R.pre'` using only `FootprintRestriction.hEntriesCovered`
(never unfolding `footprint_structural_restriction`): if every kept entry strictly above `seed'.E₀'`
witnessed by `R.B'` satisfies `StepModeled` (for `.axiom` and `.inductive`; `.opaque`, `.def`, and
`.quot` are unconditionally `StepModeled`), then `PreModeledOn R.pre'` holds. -/
theorem preModeledOn_of_entriesCovered
    {S₀ S₁ : RawState} {seed : SeedData S₀} {tr : RawOpTrace S₀ S₁}
    {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
    (R : FootprintRestriction seed Keep seed' tr)
    (hKept : ∀ {sig : Sig} (η' : Head R.ζ' sig) (n : U32) (occ : Occurrence) (rc' : RoleCoord (ζ := R.ζ')),
      R.B'.resolve n = some occ → Keep occ = true → R.B'.coord occ = some rc' →
      rc'.entryIndex = η'.position →
      ∀ {ζ₁ : Sigs} {E₁ : Env ζ₁} (e : Entry ζ₁ sig) (q : Env.Prefix (E₁.snoc e) R.E'),
        η' = Head.here.map q.sigs → StepModeled E₁ e) :
    PreModeledOn R.pre' := by
  refine forallEnv_of_suffix R.pre' .refl fun {ζ₁ sig} {E₁} e q hNotSeed => ?_
  cases e with
  | «opaque» _ => trivial
  | «def» _ _ => trivial
  | quot _ => trivial
  | «axiom» ty =>
    rcases R.hEntriesCovered (Head.here.map q.sigs) with ⟨η₀, hEq⟩ | ⟨n, occ, rc', hres, hk, hco, hidx⟩
    · exact (hNotSeed η₀ (by simpa [Env.Prefix.trans] using hEq)).elim
    · exact hKept (Head.here.map q.sigs) n occ rc' hres hk hco hidx (.axiom ty) q rfl
  | «inductive» I =>
    rcases R.hEntriesCovered (Head.here.map q.sigs) with ⟨η₀, hEq⟩ | ⟨n, occ, rc', hres, hk, hco, hidx⟩
    · exact (hNotSeed η₀ (by simpa [Env.Prefix.trans] using hEq)).elim
    · exact hKept (Head.here.map q.sigs) n occ rc' hres hk hco hidx (.inductive I) q rfl

/-! ### 2. Concrete Non-Vacuous `sorryAx` Witness -/

namespace SorryAxWitness

/-! #### 2.1 Concrete Handles, Levels, Nodes, and Vectors -/

private theorem usize_max_ge_2 : 2 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h]
  · rw [U32.max_eq]; decide
  · rw [U64.max_eq]; decide

private def vec0 {α : Type} : alloc.vec.Vec α :=
  alloc.vec.Vec.from [] (by simp)

private def vec1 {α : Type} (x : α) : alloc.vec.Vec α :=
  alloc.vec.Vec.from [x] (by have := usize_max_ge_2; simp; omega)

private def vec2 {α : Type} (x y : α) : alloc.vec.Vec α :=
  alloc.vec.Vec.from [x, y] (by have := usize_max_ge_2; simp; omega)

-- Universe level handles
def lZero : U32 := 0#u32
def lOne : U32 := 1#u32
def lParamU : U32 := 2#u32
def pU : U32 := 10#u32

-- Declaration name handles
def nBool : U32 := 1#u32
def nBoolFalse : U32 := 2#u32
def nBoolTrue : U32 := 3#u32
def nFalse : U32 := 4#u32
def nSorry : U32 := 5#u32
def nBad : U32 := 6#u32
def nGood : U32 := 7#u32

-- Occurrence handles (`Bool`, `Bool.false`, `Bool.true` share ONE inductive journal event `eventIdx = 0`)
def occBool : Occurrence := ⟨0, 0, 0⟩
def occBoolFalse : Occurrence := ⟨0, 0, 1⟩
def occBoolTrue : Occurrence := ⟨0, 0, 2⟩
def occFalse : Occurrence := ⟨0, 1, 0⟩
def occSorry : Occurrence := ⟨0, 2, 0⟩
def occBad : Occurrence := ⟨0, 3, 0⟩
def occGood : Occurrence := ⟨0, 4, 0⟩

-- Expression node handles
def eProp : U32 := 0#u32         -- Sort 0
def eType0 : U32 := 1#u32        -- Sort 1
def eSortU : U32 := 2#u32        -- Sort u
def eBound0 : U32 := 3#u32       -- #0
def eBound1 : U32 := 4#u32       -- #1
def eBool : U32 := 5#u32         -- Bool
def eBoolFalse : U32 := 6#u32    -- Bool.false
def eFalse : U32 := 7#u32        -- False
def eBoolToAlpha : U32 := 8#u32  -- Bool → #1
def eSorryTy : U32 := 9#u32      -- (α : Sort u) → Bool → α
def eSorryZero : U32 := 10#u32   -- sorryAx.{0}
def eSorryFalse : U32 := 11#u32  -- sorryAx.{0} False
def eBadVal : U32 := 12#u32      -- sorryAx.{0} False Bool.false
def eGoodTy : U32 := 13#u32      -- False → False
def eGoodVal : U32 := 14#u32     -- fun (x : False) => x

def wSrcLevels : Nat → Option level_ast.Univ
  | 0 => some .Zero
  | 1 => some (.Succ lZero)
  | 2 => some (.Param pU)
  | _ => none

def wLevel (l : U32) : Option Lvl :=
  if l = lZero then some Lvl.zero
  else if l = lOne then some Lvl.zero.succ
  else if l = lParamU then some (Lvl.param pU)
  else none

def wNodes : Nat → Option expr_ast.Node
  | 0 => some (.«Sort» lZero)
  | 1 => some (.«Sort» lOne)
  | 2 => some (.«Sort» lParamU)
  | 3 => some (.Bound 0#u32)
  | 4 => some (.Bound 1#u32)
  | 5 => some (.Const nBool none)
  | 6 => some (.Const nBoolFalse none)
  | 7 => some (.Const nFalse none)
  | 8 => some (.Pi eBool eBound1)
  | 9 => some (.Pi eSortU eBoolToAlpha)
  | 10 => some (.Const nSorry (some (vec1 lZero)))
  | 11 => some (.App eSorryZero eFalse)
  | 12 => some (.App eSorryFalse eBoolFalse)
  | 13 => some (.Pi eFalse eFalse)
  | 14 => some (.Lam eFalse eBound0)
  | _ => none

-- Declaration rows
def dBool : DeclInfo :=
  ⟨[], eType0, .Inductive 0#usize 0#usize (vec2 nBoolFalse nBoolTrue) false false 0#usize (vec1 nBool) lOne 0#u32, false, false⟩
def dBoolFalse : DeclInfo := ⟨[], eBool, .Constructor nBool 0#usize 0#usize, false, false⟩
def dBoolTrue : DeclInfo := ⟨[], eBool, .Constructor nBool 0#usize 0#usize, false, false⟩
def dFalse : DeclInfo :=
  ⟨[], eProp, .Inductive 0#usize 0#usize vec0 false false 0#usize (vec1 nFalse) lZero 0#u32, false, false⟩
def dSorry : DeclInfo := ⟨[pU], eSorryTy, .Axiom, false, false⟩
def dBad : DeclInfo := ⟨[], eFalse, .Opaque, false, false⟩
def dGood : DeclInfo := ⟨[], eGoodTy, .Opaque, false, false⟩

def mkWorld (hasNodes : Bool) (decl : U32 → Option DeclInfo) : World where
  node e := if hasNodes then wNodes e.val else none
  srcLevel l := wSrcLevels l.val
  level l := wLevel l
  decl := decl
  known := emptyKnown
  natOp _ := none
  authorized _ := False

def decl0 : U32 → Option DeclInfo := fun _ => none
def decl1 (n : U32) : Option DeclInfo :=
  if n = nBool then some dBool
  else if n = nBoolFalse then some dBoolFalse
  else if n = nBoolTrue then some dBoolTrue
  else none
def decl2 (n : U32) : Option DeclInfo :=
  if n = nFalse then some dFalse else decl1 n
def decl3 (n : U32) : Option DeclInfo :=
  if n = nSorry then some dSorry else decl2 n
def decl4 (n : U32) : Option DeclInfo :=
  if n = nBad then some dBad else decl3 n
def decl5 (n : U32) : Option DeclInfo :=
  if n = nGood then some dGood else decl4 n

def resOcc0 : U32 → Option Occurrence := fun _ => none
def resOcc1 (n : U32) : Option Occurrence :=
  if n = nBool then some occBool
  else if n = nBoolFalse then some occBoolFalse
  else if n = nBoolTrue then some occBoolTrue
  else none
def resOcc2 (n : U32) : Option Occurrence :=
  if n = nFalse then some occFalse else resOcc1 n
def resOcc3 (n : U32) : Option Occurrence :=
  if n = nSorry then some occSorry else resOcc2 n
def resOcc4 (n : U32) : Option Occurrence :=
  if n = nBad then some occBad else resOcc3 n
def resOcc5 (n : U32) : Option Occurrence :=
  if n = nGood then some occGood else resOcc4 n

def S0 : RawState := RawState.empty wSrcLevels (mkWorld false decl0)
def S0n : RawState := ⟨mkWorld true decl0, emptyGen, wNodes, wSrcLevels, resOcc0,
  fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
def S1 : RawState := ⟨mkWorld true decl1, emptyGen, wNodes, wSrcLevels, resOcc1,
  fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
def S2 : RawState := ⟨mkWorld true decl2, emptyGen, wNodes, wSrcLevels, resOcc2,
  fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
def S3 : RawState := ⟨mkWorld true decl3, emptyGen, wNodes, wSrcLevels, resOcc3,
  fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
def S4 : RawState := ⟨mkWorld true decl4, emptyGen, wNodes, wSrcLevels, resOcc4,
  fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
def S5 : RawState := ⟨mkWorld true decl5, emptyGen, wNodes, wSrcLevels, resOcc5,
  fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩

/-- Keep only `False` and the `sorry`-free theorem `good`; drop `Bool`, `sorryAx`, and `bad`. -/
def witnessKeep (o : Occurrence) : Bool :=
  o == occFalse || o == occGood

private theorem wLevel_eval (l : U32) (u : Lvl) (h : wLevel l = some u) :
    RawUnivEval wSrcLevels l u := by
  unfold wLevel at h
  split at h
  · next h0 => subst h0; cases h; exact .zero rfl
  · split at h
    · next h1 => subst h1; cases h; exact .succ rfl (.zero rfl)
    · split at h
      · next h2 => subst h2; cases h; exact .param rfl
      · cases h

def witnessSeed : SeedData S0 :=
  SeedData.ofEmpty (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h) wLevel_eval rfl

def witnessSeed' : RestrictedSeed witnessSeed witnessKeep :=
  RestrictedSeed.ofEmpty (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h) wLevel_eval rfl witnessKeep

/-! #### 2.2 `RawStepMono` Helpers for Each Concrete Step -/

private theorem genKnownMatch_empty (hasNodes : Bool) (decl : U32 → Option DeclInfo) :
    GenKnownMatch (mkWorld hasNodes decl) emptyGen where
  nat := rfl
  nat_zero := rfl
  nat_succ := rfl
  string := rfl
  string_of_list := rfl
  char_ := rfl
  char_of_nat := rfl
  list := rfl
  list_nil := rfl
  list_cons := rfl
  bool_true := rfl
  bool_false := rfl
  eager_reduce := rfl
  and_ := rfl

private theorem mkRawStepMono {S_a S_b : RawState} {newNames : U32 → Prop}
    (hW1 : ∀ n d, S_a.W.decl n = some d → S_b.W.decl n = some d)
    (hW2 : ∀ n d, S_b.W.decl n = some d → S_a.W.decl n = some d ∨ newNames n)
    (hFresh : ∀ n, newNames n → S_a.W.decl n = none ∧ S_a.resOcc n = none)
    (hNodes : ∀ e nd, S_a.nodes e = some nd → S_b.nodes e = some nd)
    (hSrc : S_a.srcLevels = S_b.srcLevels)
    (hNodeEq : ∀ e nd, S_b.W.node e = some nd ↔ S_b.nodes e.val = some nd)
    (hSrcEq : ∀ l u, S_b.W.srcLevel l = some u → S_b.srcLevels l.val = some u)
    (hLvlEq : ∀ l u, S_b.W.level l = some u → RawUnivEval S_b.srcLevels l u)
    (hGenA : S_a.g = emptyGen) (hGenB : S_b.g = emptyGen)
    (hKnownB : GenKnownMatch S_b.W S_b.g)
    (hNatOp : ∀ n, S_a.W.natOp n = none ∧ S_b.W.natOp n = none ∧ ¬ S_a.W.authorized n ∧ ¬ S_b.W.authorized n)
    (hResMono : ∀ n o, S_a.resOcc n = some o → S_b.resOcc n = some o)
    (hResOld : ∀ n, ¬ newNames n → S_b.resOcc n = S_a.resOcc n)
    (hResFresh : ∀ n, newNames n → ∀ m o, S_a.resOcc m = some o → S_b.resOcc n ≠ some o)
    (hResInj : ∀ n₁ n₂ o, S_b.resOcc n₁ = some o → S_b.resOcc n₂ = some o → n₁ = n₂) :
    RawStepMono S_a S_b newNames :=
  ⟨hW1, hW2, hFresh, hNodes, fun l u h => hSrc ▸ h, hNodeEq, hSrcEq, hLvlEq, hKnownB,
   (fun sp n h => by rw [hGenA] at h; cases h),
   (fun sp n h => by rw [hGenB] at h; cases h),
   (fun n _ _ => ⟨(by rw [(hNatOp n).2.1, (hNatOp n).1]),
     ⟨fun h => ((hNatOp n).2.2.2 h).elim, fun h => ((hNatOp n).2.2.1 h).elim⟩⟩),
   hResMono, hResOld, hResFresh, hResInj⟩

private theorem resOcc_extend_fresh {f : U32 → Option Occurrence} {nNew : U32} {occNew : Occurrence}
    (hNone : ∀ m, f m ≠ some occNew) :
    ∀ n, n = nNew → ∀ m o, f m = some o → (if n = nNew then some occNew else f n) ≠ some o := by
  intro n hn m o hm hEq
  subst hn
  simp only [↓reduceIte, Option.some.injEq] at hEq
  subst hEq
  exact hNone m hm

private theorem resOcc_extend_inj {f : U32 → Option Occurrence} {nNew : U32} {occNew : Occurrence}
    (hInj : ∀ n₁ n₂ o, f n₁ = some o → f n₂ = some o → n₁ = n₂)
    (hNone : ∀ m, f m ≠ some occNew) :
    ∀ n₁ n₂ o,
      (if n₁ = nNew then some occNew else f n₁) = some o →
      (if n₂ = nNew then some occNew else f n₂) = some o →
      n₁ = n₂ := by
  intro n₁ n₂ o h1 h2
  by_cases hn1 : n₁ = nNew <;> by_cases hn2 : n₂ = nNew
  · exact hn1.trans hn2.symm
  · simp only [hn1, ↓reduceIte, Option.some.injEq] at h1
    simp only [ite_eq_right hn2] at h2
    exact (hNone n₂ (h1 ▸ h2)).elim
  · simp only [ite_eq_right hn1] at h1
    simp only [hn2, ↓reduceIte, Option.some.injEq] at h2
    exact (hNone n₁ (h2 ▸ h1)).elim
  · simp only [ite_eq_right hn1] at h1
    simp only [ite_eq_right hn2] at h2
    exact hInj n₁ n₂ o h1 h2

private theorem resOcc1_inj : ∀ n₁ n₂ o, resOcc1 n₁ = some o → resOcc1 n₂ = some o → n₁ = n₂ := by
  intro n₁ n₂ o h1 h2
  unfold resOcc1 at h1 h2
  by_cases a1 : n₁ = nBool <;> by_cases a2 : n₂ = nBool
  · exact a1.trans a2.symm
  · simp only [a1, ↓reduceIte, Option.some.injEq] at h1; subst h1
    simp only [ite_eq_right a2] at h2
    by_cases b2 : n₂ = nBoolFalse
    · simp only [b2, ↓reduceIte, Option.some.injEq] at h2; cases h2
    · simp only [ite_eq_right b2] at h2
      by_cases c2 : n₂ = nBoolTrue
      · simp only [c2, ↓reduceIte, Option.some.injEq] at h2; cases h2
      · simp only [ite_eq_right c2] at h2; cases h2
  · simp only [a2, ↓reduceIte, Option.some.injEq] at h2; subst h2
    simp only [ite_eq_right a1] at h1
    by_cases b1 : n₁ = nBoolFalse
    · simp only [b1, ↓reduceIte, Option.some.injEq] at h1; cases h1
    · simp only [ite_eq_right b1] at h1
      by_cases c1 : n₁ = nBoolTrue
      · simp only [c1, ↓reduceIte, Option.some.injEq] at h1; cases h1
      · simp only [ite_eq_right c1] at h1; cases h1
  · simp only [ite_eq_right a1] at h1; simp only [ite_eq_right a2] at h2
    by_cases b1 : n₁ = nBoolFalse <;> by_cases b2 : n₂ = nBoolFalse
    · exact b1.trans b2.symm
    · simp only [b1, ↓reduceIte, Option.some.injEq] at h1; subst h1
      simp only [ite_eq_right b2] at h2
      by_cases c2 : n₂ = nBoolTrue
      · simp only [c2, ↓reduceIte, Option.some.injEq] at h2; cases h2
      · simp only [ite_eq_right c2] at h2; cases h2
    · simp only [b2, ↓reduceIte, Option.some.injEq] at h2; subst h2
      simp only [ite_eq_right b1] at h1
      by_cases c1 : n₁ = nBoolTrue
      · simp only [c1, ↓reduceIte, Option.some.injEq] at h1; cases h1
      · simp only [ite_eq_right c1] at h1; cases h1
    · simp only [ite_eq_right b1] at h1; simp only [ite_eq_right b2] at h2
      by_cases c1 : n₁ = nBoolTrue <;> by_cases c2 : n₂ = nBoolTrue
      · exact c1.trans c2.symm
      · simp only [ite_eq_right c2] at h2; cases h2
      · simp only [ite_eq_right c1] at h1; cases h1
      · simp only [ite_eq_right c1] at h1; cases h1

private theorem resOcc1_ne (o : Occurrence) (h1 : o ≠ occBool) (h2 : o ≠ occBoolFalse) (h3 : o ≠ occBoolTrue) :
    ∀ m, resOcc1 m ≠ some o := by
  intro m hm
  unfold resOcc1 at hm
  by_cases c1 : m = nBool
  · simp only [c1, ↓reduceIte, Option.some.injEq] at hm; exact h1 hm.symm
  · simp only [ite_eq_right c1] at hm
    by_cases c2 : m = nBoolFalse
    · simp only [c2, ↓reduceIte, Option.some.injEq] at hm; exact h2 hm.symm
    · simp only [ite_eq_right c2] at hm
      by_cases c3 : m = nBoolTrue
      · simp only [c3, ↓reduceIte, Option.some.injEq] at hm; exact h3 hm.symm
      · simp only [ite_eq_right c3] at hm; cases hm

private theorem resOcc2_ne (o : Occurrence) (h0 : o ≠ occFalse)
    (h1 : o ≠ occBool) (h2 : o ≠ occBoolFalse) (h3 : o ≠ occBoolTrue) :
    ∀ m, resOcc2 m ≠ some o := by
  intro m hm; unfold resOcc2 at hm
  by_cases c : m = nFalse
  · simp only [c, ↓reduceIte, Option.some.injEq] at hm; exact h0 hm.symm
  · simp only [ite_eq_right c] at hm; exact resOcc1_ne o h1 h2 h3 m hm

private theorem resOcc3_ne (o : Occurrence) (hs : o ≠ occSorry) (h0 : o ≠ occFalse)
    (h1 : o ≠ occBool) (h2 : o ≠ occBoolFalse) (h3 : o ≠ occBoolTrue) :
    ∀ m, resOcc3 m ≠ some o := by
  intro m hm; unfold resOcc3 at hm
  by_cases c : m = nSorry
  · simp only [c, ↓reduceIte, Option.some.injEq] at hm; exact hs hm.symm
  · simp only [ite_eq_right c] at hm; exact resOcc2_ne o h0 h1 h2 h3 m hm

private theorem resOcc4_ne (o : Occurrence) (hb : o ≠ occBad) (hs : o ≠ occSorry) (h0 : o ≠ occFalse)
    (h1 : o ≠ occBool) (h2 : o ≠ occBoolFalse) (h3 : o ≠ occBoolTrue) :
    ∀ m, resOcc4 m ≠ some o := by
  intro m hm; unfold resOcc4 at hm
  by_cases c : m = nBad
  · simp only [c, ↓reduceIte, Option.some.injEq] at hm; exact hb hm.symm
  · simp only [ite_eq_right c] at hm; exact resOcc3_ne o hs h0 h1 h2 h3 m hm

private theorem mono00n : RawStepMono S0 S0n (fun _ => False) :=
  mkRawStepMono
    (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
    (fun _ h => h.elim)
    (fun _ _ h => by cases h)
    rfl (fun _ _ => Iff.rfl) (fun _ _ h => h) wLevel_eval rfl rfl (genKnownMatch_empty true decl0)
    (fun _ => ⟨rfl, rfl, id, id⟩)
    (fun _ _ h => by cases h)
    (fun _ _ => rfl)
    (fun _ h => h.elim)
    (fun _ _ _ h => by cases h)

private theorem mono01 : RawStepMono S0n S1 (fun n => n = nBool ∨ n = nBoolFalse ∨ n = nBoolTrue) := by
  refine mkRawStepMono
    (fun _ _ h => by cases h)
    (fun n d h => by
      right; simp only [S1, mkWorld, decl1] at h
      split at h
      · exact .inl ‹_›
      · split at h
        · exact .inr (.inl ‹_›)
        · split at h
          · exact .inr (.inr ‹_›)
          · cases h)
    (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ h => h)
    rfl (fun _ _ => Iff.rfl) (fun _ _ h => h) wLevel_eval rfl rfl (genKnownMatch_empty true decl1)
    (fun _ => ⟨rfl, rfl, id, id⟩)
    (fun _ _ h => by cases h)
    (fun n hnot => by
      have h1 : n ≠ nBool := fun h => hnot (.inl h)
      have h2 : n ≠ nBoolFalse := fun h => hnot (.inr (.inl h))
      have h3 : n ≠ nBoolTrue := fun h => hnot (.inr (.inr h))
      simp [S0n, S1, resOcc0, resOcc1, h1, h2, h3])
    (fun _ _ _ _ h => by cases h)
    resOcc1_inj

private theorem mono12 : RawStepMono S1 S2 (fun n => n = nFalse) := by
  have hnf := resOcc1_ne occFalse (by decide) (by decide) (by decide)
  refine mkRawStepMono
    (fun n d h => by
      simp only [S1, mkWorld] at h
      simp only [S2, mkWorld, decl2]
      by_cases hn : n = nFalse
      · subst hn; simp [decl1, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n d h => by
      simp only [S2, mkWorld, decl2] at h
      by_cases hn : n = nFalse
      · exact .inr hn
      · simp only [ite_eq_right hn] at h; exact .inl h)
    (fun n hn => by subst hn; simp [S1, mkWorld, decl1, resOcc1, nFalse, nBool, nBoolFalse, nBoolTrue])
    (fun _ _ h => h) rfl (fun _ _ => Iff.rfl) (fun _ _ h => h) wLevel_eval rfl rfl (genKnownMatch_empty true decl2)
    (fun _ => ⟨rfl, rfl, id, id⟩)
    (fun n o h => by
      simp only [S1] at h
      simp only [S2, resOcc2]
      by_cases hn : n = nFalse
      · subst hn; simp [resOcc1, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n hne => by simp [S1, S2, resOcc2, hne])
    (resOcc_extend_fresh hnf)
    (resOcc_extend_inj resOcc1_inj hnf)

private theorem resOcc2_inj : ∀ n₁ n₂ o, resOcc2 n₁ = some o → resOcc2 n₂ = some o → n₁ = n₂ :=
  resOcc_extend_inj resOcc1_inj (resOcc1_ne occFalse (by decide) (by decide) (by decide))

private theorem mono23 : RawStepMono S2 S3 (· = nSorry) := by
  have hnf := resOcc2_ne occSorry (by decide) (by decide) (by decide) (by decide)
  refine mkRawStepMono
    (fun n d h => by
      simp only [S2, mkWorld] at h
      simp only [S3, mkWorld, decl3]
      by_cases hn : n = nSorry
      · subst hn; simp [decl2, decl1, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n d h => by
      simp only [S3, mkWorld, decl3] at h
      by_cases hn : n = nSorry
      · exact .inr hn
      · simp only [ite_eq_right hn] at h; exact .inl h)
    (fun n hn => by subst hn; simp [S2, mkWorld, decl2, decl1, resOcc2, resOcc1, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue])
    (fun _ _ h => h) rfl (fun _ _ => Iff.rfl) (fun _ _ h => h) wLevel_eval rfl rfl (genKnownMatch_empty true decl3)
    (fun _ => ⟨rfl, rfl, id, id⟩)
    (fun n o h => by
      simp only [S2] at h
      simp only [S3, resOcc3]
      by_cases hn : n = nSorry
      · subst hn; simp [resOcc2, resOcc1, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n hne => by simp [S2, S3, resOcc3, hne])
    (resOcc_extend_fresh hnf)
    (resOcc_extend_inj resOcc2_inj hnf)

private theorem resOcc3_inj : ∀ n₁ n₂ o, resOcc3 n₁ = some o → resOcc3 n₂ = some o → n₁ = n₂ :=
  resOcc_extend_inj resOcc2_inj (resOcc2_ne occSorry (by decide) (by decide) (by decide) (by decide))

private theorem mono34 : RawStepMono S3 S4 (· = nBad) := by
  have hnf := resOcc3_ne occBad (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkRawStepMono
    (fun n d h => by
      simp only [S3, mkWorld] at h
      simp only [S4, mkWorld, decl4]
      by_cases hn : n = nBad
      · subst hn; simp [decl3, decl2, decl1, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n d h => by
      simp only [S4, mkWorld, decl4] at h
      by_cases hn : n = nBad
      · exact .inr hn
      · simp only [ite_eq_right hn] at h; exact .inl h)
    (fun n hn => by subst hn; simp [S3, mkWorld, decl3, decl2, decl1, resOcc3, resOcc2, resOcc1, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue])
    (fun _ _ h => h) rfl (fun _ _ => Iff.rfl) (fun _ _ h => h) wLevel_eval rfl rfl (genKnownMatch_empty true decl4)
    (fun _ => ⟨rfl, rfl, id, id⟩)
    (fun n o h => by
      simp only [S3] at h
      simp only [S4, resOcc4]
      by_cases hn : n = nBad
      · subst hn; simp [resOcc3, resOcc2, resOcc1, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n hne => by simp [S3, S4, resOcc4, hne])
    (resOcc_extend_fresh hnf)
    (resOcc_extend_inj resOcc3_inj hnf)

private theorem resOcc4_inj : ∀ n₁ n₂ o, resOcc4 n₁ = some o → resOcc4 n₂ = some o → n₁ = n₂ :=
  resOcc_extend_inj resOcc3_inj (resOcc3_ne occBad (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem mono45 : RawStepMono S4 S5 (· = nGood) := by
  have hnf := resOcc4_ne occGood (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkRawStepMono
    (fun n d h => by
      simp only [S4, mkWorld] at h
      simp only [S5, mkWorld, decl5]
      by_cases hn : n = nGood
      · subst hn; simp [decl4, decl3, decl2, decl1, nGood, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n d h => by
      simp only [S5, mkWorld, decl5] at h
      by_cases hn : n = nGood
      · exact .inr hn
      · simp only [ite_eq_right hn] at h; exact .inl h)
    (fun n hn => by subst hn; simp [S4, mkWorld, decl4, decl3, decl2, decl1, resOcc4, resOcc3, resOcc2, resOcc1, nGood, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue])
    (fun _ _ h => h) rfl (fun _ _ => Iff.rfl) (fun _ _ h => h) wLevel_eval rfl rfl (genKnownMatch_empty true decl5)
    (fun _ => ⟨rfl, rfl, id, id⟩)
    (fun n o h => by
      simp only [S4] at h
      simp only [S5, resOcc5]
      by_cases hn : n = nGood
      · subst hn; simp [resOcc4, resOcc3, resOcc2, resOcc1, nGood, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n hne => by simp [S4, S5, resOcc5, hne])
    (resOcc_extend_fresh hnf)
    (resOcc_extend_inj resOcc4_inj hnf)

/-! #### 2.3 Concrete `Bool` and `False` Admission Steps (`tr1`, `tr2`) -/

def boolRows : List (U32 × DeclInfo × Occurrence × IndBlockRole Bool.sig) :=
  [(nBool, dBool, occBool, .ind ⟨0, by decide⟩),
   (nBoolFalse, dBoolFalse, occBoolFalse, .ctor ⟨0, by decide⟩ ⟨0, by decide⟩),
   (nBoolTrue, dBoolTrue, occBoolTrue, .ctor ⟨0, by decide⟩ ⟨1, by decide⟩)]

def falseRows : List (U32 × DeclInfo × Occurrence × IndBlockRole False.sig) :=
  [(nFalse, dFalse, occFalse, .ind ⟨0, by decide⟩)]

private def decBool {ζ : Sigs} {E : Env ζ} :
    IndBlockDecor (E.snoc (.inductive (Metalean.Bool.block (ζ := ζ)))) .here where
  ctorPerm
    | .inl ⟨0, _⟩, ⟨0, _⟩ => Perm.id 0
    | .inl ⟨0, _⟩, ⟨1, _⟩ => Perm.id 0
    | .inr a, _ => Fin.elim0 a
  srcFields
    | .inl ⟨0, _⟩, ⟨0, _⟩ => .nil
    | .inl ⟨0, _⟩, ⟨1, _⟩ => .nil
    | .inr a, _ => Fin.elim0 a
  onlyProp := false

private def decFalse {ζ : Sigs} {E : Env ζ} :
    IndBlockDecor (E.snoc (.inductive (Metalean.False.block (ζ := ζ)))) .here where
  ctorPerm
    | .inl _, c => Fin.elim0 c
    | .inr a, _ => Fin.elim0 a
  srcFields
    | .inl _, c => Fin.elim0 c
    | .inr a, _ => Fin.elim0 a
  onlyProp := false

private theorem bool_block_wf {ζ : Sigs} (E : Env ζ) :
    InductiveBlockWF E (Metalean.Bool.block (ζ := ζ)) :=
  ⟨.nil, fun _ => .nil,
   fun s c => by
     fin_cases s; fin_cases c <;>
       exact ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩,
   fun a => Fin.elim0 a⟩

private theorem ctx_lam_zero {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) (Δ : Ctx ζ ℓ 0 0) :
    Ctx.lam e Δ = e := by
  cases Δ; rfl

private theorem ind_sort0_ty {ζ : Sigs} {E : Env ζ} {ι : IndSig} {ℓ : Nat}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (hp : ι.nparams = 0) (hi : ι.nindices s = 0) (hl : ι.nlevels = 0) :
    let ls : Fin ι.nlevels → Level ℓ := fun p => (Fin.cast hl p).elim0
    (E[.nil] ⊢ .ind η s ls
      (fun p => (Fin.cast hp p).elim0) (fun i => (Fin.cast hi i).elim0) :
      .sort ((E.get η).block.level{ls})) :=
  DefeqR.indDF (K := .all) (hK := trivial)
    (fun p => (Fin.cast hp p).elim0) (fun i => (Fin.cast hi i).elim0)

private theorem ctor_nullary_ty {ζ : Sigs} {E : Env ζ} {ι : IndSig} {ℓ : Nat}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hp : ι.nparams = 0) (hi : ι.nindices s = 0) (hl : ι.nlevels = 0)
    (hf : (ι.ctors s c).nfields = 0) (hr : (ι.ctors s c).nrecFields = 0) :
    let ls : Fin ι.nlevels → Level ℓ := fun p => (Fin.cast hl p).elim0
    (E[.nil] ⊢ .ctor η s c ls
      (fun p => (Fin.cast hp p).elim0)
      (fun f => (Fin.cast hf f).elim0)
      (fun r => (Fin.cast hr r).elim0) :
      .ind η s ls
        (fun p => (Fin.cast hp p).elim0) (fun i => (Fin.cast hi i).elim0)) := by
  intro ls
  have h := DefeqR.ctorDF (K := .all) (hK := trivial) (E := E) (Γ := .nil) (η := η) (s := s) (c := c) (ℓ := ℓ)
    (ls := ls)
    (ps₁ := fun p => (Fin.cast hp p).elim0) (ps₂ := fun p => (Fin.cast hp p).elim0)
    (fds₁ := fun f => (Fin.cast hf f).elim0) (fds₂ := fun f => (Fin.cast hf f).elim0)
    (recFds₁ := fun r => (Fin.cast hr r).elim0) (recFds₂ := fun r => (Fin.cast hr r).elim0)
    (fieldLevels := fun f => (Fin.cast hf f).elim0)
    (recFieldLevels := fun r => (Fin.cast hr r).elim0)
    (fun p => (Fin.cast hp p).elim0)
    (fun f => (Fin.cast hf f).elim0)
    (fun r => (Fin.cast hr r).elim0)
    (fun f => (Fin.cast hf f).elim0)
    (fun r => (Fin.cast hr r).elim0)
    (DefeqR.indDF (K := .all) (hK := trivial) (fun p => (Fin.cast hp p).elim0) (fun i => (Fin.cast hi i).elim0))
  convert h using 2
  funext i; exact (Fin.cast hi i).elim0

private theorem empty_reserved_post {ζ : Sigs} {ι : IndSig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {I : Inductive ζ ι} {W₁ : World}
    {B₁ : BindingTable (E.snoc (.inductive I)) pre.step}
    {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)} :
    (∀ n d, emptyGen.resolve `Nat = some n → (∃ r ∈ rows, r.1 = n) → W₁.decl n = some d → d.Safe →
      ∃ natT : Expr (ζ.snoc (.inductive ι)) 0 0,
        litC (E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr (ζ.snoc (.inductive ι)) 0 0,
          litN (E.snoc (.inductive I)) B₁ k = some t ∧
          ((E.snoc (.inductive I))[.nil] ⊢ t : natT))) ∧
    (∀ n d, emptyGen.resolve `Nat.zero = some n → (∃ r ∈ rows, r.1 = n) → W₁.decl n = some d → d.Safe →
      ∃ t : Expr (ζ.snoc (.inductive ι)) 0 0,
        litC (E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) ∧
    (∀ n d, emptyGen.resolve `Nat.succ = some n → (∃ r ∈ rows, r.1 = n) → W₁.decl n = some d → d.Safe →
      ∃ t : Expr (ζ.snoc (.inductive ι)) 0 0,
        litC (E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) ∧
    (∀ n d, emptyGen.resolve `Bool = some n → (∃ r ∈ rows, r.1 = n) → W₁.decl n = some d → d.Safe →
      ∃ boolT bt bf : Expr (ζ.snoc (.inductive ι)) 0 0,
        litC (E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
        litC (E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
        litC (E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
        ((E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧
        ((E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

private theorem expr_instL_bool {ζ : Sigs} {ℓ : Nat}
    {η : Head ζ (.inductive Bool.sig)} (ls : Fin 0 → Level ℓ) :
    (Expr.ind η ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζ 0 0){ls} =
    (Expr.ind η ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζ ℓ 0) := by
  dsimp [InstLevel.inst, Expr.instL]
  congr 1 <;> (funext i; exact Fin.elim0 i)

private theorem lookupNewOcc_bool : lookupNewOcc boolRows nBool = some occBool := rfl
private theorem lookupNewOcc_boolFalse : lookupNewOcc boolRows nBoolFalse = some occBoolFalse := rfl
private theorem lookupNewOcc_boolTrue : lookupNewOcc boolRows nBoolTrue = some occBoolTrue := rfl
private theorem lookupNewRole_bool : lookupNewRole boolRows occBool = some (.ind ⟨0, by decide⟩) := rfl
private theorem lookupNewRole_boolFalse : lookupNewRole boolRows occBoolFalse = some (.ctor ⟨0, by decide⟩ ⟨0, by decide⟩) := rfl
private theorem lookupNewRole_boolTrue : lookupNewRole boolRows occBoolTrue = some (.ctor ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem lookupNewRole_false : lookupNewRole falseRows occFalse = some (.ind ⟨0, by decide⟩) := rfl

private theorem tr1_row_boolCtor (W₂_cur : World) (L₀ : LogicalWorld)
    (hRoleInj : ∀ o₁ o₂ role, lookupNewRole boolRows o₁ = some role → lookupNewRole boolRows o₂ = some role → o₁ = o₂)
    (hBlock : InductiveBlockWF L₀.E Metalean.Bool.block)
    (c : Fin 2) (dC : DeclInfo) (occC : Occurrence)
    (hRow : (dC = dBoolFalse ∧ occC = occBoolFalse ∧ c = ⟨0, by decide⟩) ∨
            (dC = dBoolTrue ∧ occC = occBoolTrue ∧ c = ⟨1, by decide⟩)) :
    let B₁ := extendBindingSnocInd L₀.B Metalean.Bool.block decBool emptyGen W₂_cur boolRows hRoleInj
    let L₁ := LogicalWorld.mk _ (L₀.E.snoc (.inductive Metalean.Bool.block))
      (.snoc L₀.hE (.inductive hBlock)) L₀.pre.step B₁ S1.nodes S1.srcLevels List.nil .nil false false
    RowReadsAsC L₁ dC occC := by
  intro B₁ L₁
  let E₁ := L₀.E.snoc (.inductive Metalean.Bool.block)
  have hBoolTy : ∀ {ℓ : Nat}, E₁[.nil] ⊢
      (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 : Expr _ ℓ 0) : .sort (.succ .zero) :=
    fun {ℓ} => ind_sort0_ty (E := E₁) (ℓ := ℓ) (η := .here) ⟨0, by decide⟩ rfl rfl rfl
  have hDenBool : ∀ {ℓ : Nat}, denoteCoord E₁ B₁ (.ind .here ⟨0, by decide⟩) (List.nil : List (Level ℓ)) =
      some (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0) := by
    intro ℓ
    dsimp only [denoteCoord]
    have hlf : listToFinFun (List.nil : List (Level ℓ)) 0 = some Fin.elim0 := by
      unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
      congr 1; funext i; exact Fin.elim0 i
    rw [hlf, Option.map_some]
    congr 1
    dsimp [indHeadSpec, HeadSpec.term]
    rw [ctx_lam_zero]
    congr 1 <;> (funext i; exact Fin.elim0 i)
  have hResB : B₁.resolve nBool = some occBool := by
    dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewOcc_bool]
  have hCoB : B₁.coord occBool = some (.ind .here ⟨0, by decide⟩) := by
    dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_bool]; rfl
  have hGo : ∀ (c' : Fin 2) (hCoC : B₁.coord occC = some (.ctor .here ⟨0, by decide⟩ c'))
      (hDC : dC.params = List.nil ∧ dC.ty = eBool ∧ dC.kind = .Constructor nBool 0#usize 0#usize)
      (hDenC : ∀ {ℓ : Nat}, denoteCoord E₁ B₁ (.ctor .here ⟨0, by decide⟩ c') (List.nil : List (Level ℓ)) =
        some (.ctor .here ⟨0, by decide⟩ c' Fin.elim0 Fin.elim0 (fun f => Fin.elim0 (Fin.cast (by fin_cases c' <;> rfl) f))
          (fun r => Fin.elim0 (Fin.cast (by fin_cases c' <;> rfl) r)))),
      RowReadsAsC L₁ dC occC := by
    intro c' hCoC ⟨hPs, hTy, hK⟩ hDenC
    refine ⟨.ctor .here ⟨0, by decide⟩ c', hPs ▸ List.nodup_nil,
      hPs ▸ (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 : Expr _ 0 0),
      hPs ▸ (.succ .zero : Level 0),
      hCoC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTy]; cases dC; dsimp only at hPs; subst hPs
      exact .const (occ := occBool) (rc := .ind .here ⟨0, by decide⟩) (ls := List.nil)
        rfl hResB hCoB (by simp [UniverseArgs.toList]) hDenBool
    · rw [hTy]; cases dC; dsimp only at hPs; subst hPs; exact .const rfl
    · cases dC; dsimp only at hPs; subst hPs; exact hBoolTy
    · intro ℓ ls hlen
      cases dC; dsimp only at hPs; subst hPs
      cases ls with
      | nil =>
        have hC := ctor_nullary_ty (E := E₁) (ℓ := ℓ) (η := .here) ⟨0, by decide⟩ c'
          rfl rfl rfl (by fin_cases c' <;> rfl) (by fin_cases c' <;> rfl)
        refine ⟨_, hDenC, ?_⟩
        have hEq : (Expr.ind (ι := Bool.sig) .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 :
            Expr (L₀.ζ.snoc (.inductive Bool.sig)) 0 0){fun i : Fin 0 => (List.nil : List (Level ℓ))[i.val]} =
            (Expr.ind (ι := Bool.sig) .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 :
            Expr (L₀.ζ.snoc (.inductive Bool.sig)) ℓ 0) :=
          expr_instL_bool _
        exact hEq.symm ▸ hC
      | cons _ _ => cases hlen
    · intro _ _ hk; rw [hK] at hk; cases hk
    · intro _ _ _ _ _ _ _ _ _ hk; rw [hK] at hk; cases hk
    · intro ind np nf hk
      rw [hK] at hk; cases hk
      refine ⟨Bool.sig, .here, ⟨0, by decide⟩, c', occBool, rfl, hResB, hCoB, rfl,
        (by fin_cases c' <;> rfl), fun h0 _ _ _ _ => by
          change Level.zero.succ = Level.zero at h0
          have h10 : (1 : Nat) = 0 := congrArg (fun l : Level 0 => l.eval Fin.elim0) h0
          cases h10⟩
    · intro _ _ _ _ _ _ _ hk; rw [hK] at hk; cases hk
    · intro _ hk; rw [hK] at hk; cases hk
  rcases hRow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine hGo ⟨0, by decide⟩
      (by dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_boolFalse]; rfl)
      ⟨rfl, rfl, rfl⟩ (fun {ℓ} => by
        dsimp only [denoteCoord]
        have hdec : B₁.indDecor .here = some decBool := rfl
        have hlf : listToFinFun (List.nil : List (Level ℓ)) 0 = some Fin.elim0 := by
          unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
          congr 1; funext i; exact Fin.elim0 i
        simp only [hdec, hlf, Option.bind_eq_bind, Option.bind_some, pure]
        congr 1; dsimp [ctorHeadSpec, HeadSpec.term, decBool, Perm.id]
        rw [ctx_lam_zero]; congr 1 <;> (funext i; exact Fin.elim0 i))
  · refine hGo ⟨1, by decide⟩
      (by dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_boolTrue]; rfl)
      ⟨rfl, rfl, rfl⟩ (fun {ℓ} => by
        dsimp only [denoteCoord]
        have hdec : B₁.indDecor .here = some decBool := rfl
        have hlf : listToFinFun (List.nil : List (Level ℓ)) 0 = some Fin.elim0 := by
          unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
          congr 1; funext i; exact Fin.elim0 i
        simp only [hdec, hlf, Option.bind_eq_bind, Option.bind_some, pure]
        congr 1; dsimp [ctorHeadSpec, HeadSpec.term, decBool, Perm.id]
        rw [ctx_lam_zero]; congr 1 <;> (funext i; exact Fin.elim0 i))

private def emptyCtx (ps : List U32) : Ctx where
  depth := 0
  params := ps
  scope := 0
  unsafe_ := false
  partial_ := false
  locals _ := none
  context := 0

private theorem cenv_empty_below (k : Nat) : CEnv.empty.Below k :=
  CEnv.Below.mk fun _ h => nomatch h

private theorem cval_sort_below (u : Lvl) (k : Nat) : (CVal.sort u).Below k :=
  .sort

private theorem cval_const_nil_below (n : U32) (us : List Lvl) (c : nbe.Class) (k : Nat) :
    (CVal.neutral (.const n us c) List.nil).Below k :=
  .neutral .const (fun _ h => nomatch h)

private theorem cenv_push_below {σ : CEnv} {v : CVal} {k : Nat}
    (hσ : σ.Below k) (hv : v.Below k) : (σ.push v).Below k := by
  cases hσ with
  | mk hc =>
    exact .mk fun a ha => by
      simp only [List.mem_cons, Option.some.injEq] at ha
      rcases ha with rfl | ha'
      · exact hv
      · exact hc a ha'

private theorem lvl_under_empty (u : Lvl) : u.under CEnv.empty = u := rfl

private theorem allows_mem {ps : List U32} {p : U32} (hp : p ∈ ps) : (emptyCtx ps).Allows (Lvl.param p) :=
  fun _ _ h => h p hp

private theorem allows_param (p : U32) : (emptyCtx [p]).Allows (Lvl.param p) :=
  allows_mem (List.mem_singleton.mpr rfl)

private theorem allows_zero (ps : List U32) : (emptyCtx ps).Allows Lvl.zero :=
  fun _ _ _ => rfl

private theorem allows_one (ps : List U32) : (emptyCtx ps).Allows Lvl.zero.succ :=
  fun _ _ _ => rfl

private theorem cenv_empty_isRoot : CEnv.empty.IsRoot List.nil List.nil :=
  ⟨rfl, by funext φ x; rfl⟩

private theorem infer_const_bool (W : World) (Δ : Ctx) (σ : CEnv)
    (hNode : ∀ e, W.node e = wNodes e.val) (hLvl : ∀ l, W.level l = wLevel l)
    (hDecl : W.decl nBool = some dBool) :
    Derives W Δ (.infer .full σ eBool (.sort Lvl.zero.succ)) :=
  .inferConst (ls := List.nil) (hNode eBool) (by simp [World.args, UniverseArgs.toList]) hDecl rfl
    (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩)
    (.constType (σ₀ := CEnv.empty) hDecl rfl cenv_empty_isRoot
      (.sort (hNode eType0) (hLvl lOne) rfl))

private theorem infer_const_false (W : World) (Δ : Ctx) (σ : CEnv)
    (hNode : ∀ e, W.node e = wNodes e.val) (hLvl : ∀ l, W.level l = wLevel l)
    (hDecl : W.decl nFalse = some dFalse) :
    Derives W Δ (.infer .full σ eFalse (.sort Lvl.zero)) :=
  .inferConst (ls := List.nil) (hNode eFalse) (by simp [World.args, UniverseArgs.toList]) hDecl rfl
    (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩)
    (.constType (σ₀ := CEnv.empty) hDecl rfl cenv_empty_isRoot
      (.sort (hNode eProp) (hLvl lZero) rfl))

private def tr0 : RawOpTrace S0 S0n :=
  RawOpTrace.snocFlagged (.nil S0) (fun _ => False) (fun _ _ h => h.elim) (fun _ => rfl)
    mono00n ⟨rfl, rfl, rfl⟩

private theorem inv_denotes_sort0 {L : LogicalWorld} {hps : (List.nil : List U32).Nodup}
    {e : U32} {t : Expr L.ζ 0 0}
    (hnd : L.nodes e.val = some (.«Sort» lZero))
    (hsl : L.srcLevels lZero.val = some .Zero)
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels List.nil hps .nil (fun _ => none) e t) :
    t = .sort .zero := by
  cases h with
  | sort h1 hu =>
    rw [hnd] at h1; cases h1
    obtain ⟨lv, hlv, rfl⟩ := hu
    cases hlv with
    | zero _ => rfl
    | param hs _ | succ hs _ | max hs _ _ | imax hs _ _ => rw [hsl] at hs; cases hs
  | bound _ h1 | free h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _ | lam h1 _ _
  | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ _ => rw [hnd] at h1; cases h1

private theorem inv_denotes_sort1 {L : LogicalWorld} {hps : (List.nil : List U32).Nodup}
    {e : U32} {t : Expr L.ζ 0 0}
    (hnd : L.nodes e.val = some (.«Sort» lOne))
    (hsl1 : L.srcLevels lOne.val = some (.Succ lZero))
    (hsl0 : L.srcLevels lZero.val = some .Zero)
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels List.nil hps .nil (fun _ => none) e t) :
    t = .sort (.succ .zero) := by
  cases h with
  | sort h1 hu =>
    rw [hnd] at h1; cases h1
    obtain ⟨lv, hlv, rfl⟩ := hu
    cases hlv with
    | succ hs h0 =>
      rw [hsl1] at hs; cases hs
      cases h0 with
      | zero _ => rfl
      | param hs' _ | succ hs' _ | max hs' _ _ | imax hs' _ _ => rw [hsl0] at hs'; cases hs'
    | zero hs | param hs _ | max hs _ _ | imax hs _ _ => rw [hsl1] at hs; cases hs
  | bound _ h1 | free h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _ | lam h1 _ _
  | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ _ => rw [hnd] at h1; cases h1

private def tr1 : RawOpTrace S0 S1 :=
  RawOpTrace.snocInductive tr0 Bool.sig boolRows
    (by decide)
    (by simp [boolRows, nBool, nBoolFalse, nBoolTrue])
    (by simp [boolRows, occBool, occBoolFalse, occBoolTrue])
    (by simp [boolRows])
    (fun r hr => by
      simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        exact ⟨⟨rfl, rfl⟩, List.nodup_nil, by simp [S1, mkWorld, decl1, nBool, nBoolFalse, nBoolTrue],
          by simp [S1, resOcc1, nBool, nBoolFalse, nBoolTrue]⟩)
    (fun r hr s c hrc => by
      simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · cases hrc
      · exact ⟨nBool, 0#usize, 0#usize, rfl⟩
      · exact ⟨nBool, 0#usize, 0#usize, rfl⟩)
    (fun r hr val hints hk => by
      simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> cases hk)
    (fun _ _ => nofun)
    (fun _ _ _ _ hauth => hauth.elim)
    (by
      have hPred : (fun n => ∃ r ∈ boolRows, r.1 = n) = (fun n => n = nBool ∨ n = nBoolFalse ∨ n = nBoolTrue) := by
        funext n; simp [boolRows, eq_comm]
      rw [hPred]; exact mono01)
    none
    ⟨rfl, rfl, fun _ _ => by simp [S1, S0n]⟩
    (fun r hr hEx => by
      simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨emptyCtx List.nil, .sort Lvl.zero.succ.succ, Lvl.zero.succ.succ,
          (fun _ => rfl), rfl, rfl,
          Derives.inferSort (W := S0n.W) (e := eType0) (j := lOne) (u := Lvl.zero.succ) rfl rfl
            (fun _ => ⟨allows_one List.nil, fun _ => .succ rfl (.zero rfl)⟩),
          .whnfRefl⟩
      · rcases hEx with ⟨_, h⟩; cases h
      · rcases hEx with ⟨_, h⟩; cases h)
    List.nil
    (fun _ W₂_cur L₀ _ _ hndL hslL _ _ _ _ _ =>
      ⟨Metalean.Bool.block, decBool, bool_block_wf L₀.E,
       propProjMotiveOKMapStable_of_level_ne_zero Metalean.Bool.block
         (fun h => by have := congrArg (fun l : Level 0 => l.eval Fin.elim0) h; simp at this),
       (fun _ _ h => by cases h),
       fun hRoleInj hBlock =>
         ⟨(fun r hr s hrl lv ty₀ hden₀ _ => by
            simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · have hs : s = ⟨0, by decide⟩ := by cases hrl; rfl
              subst hs
              have htyEq : ty₀ = .sort (.succ .zero) :=
                inv_denotes_sort1 (by rw [hndL]; rfl) (by rw [hslL]; rfl) (by rw [hslL]; rfl) hden₀
              subst htyEq
              let B₁ := extendBindingSnocInd L₀.B Metalean.Bool.block decBool S1.g W₂_cur boolRows hRoleInj
              let E₁ := L₀.E.snoc (.inductive Metalean.Bool.block)
              have hBoolTy : ∀ {ℓ : Nat}, E₁[.nil] ⊢
                  (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 : Expr _ ℓ 0) : .sort (.succ .zero) :=
                fun {ℓ} => ind_sort0_ty (E := E₁) (ℓ := ℓ) (η := .here) ⟨0, by decide⟩ rfl rfl rfl
              have hDenBool : ∀ {ℓ : Nat}, denoteCoord E₁ B₁ (.ind .here ⟨0, by decide⟩) (List.nil : List (Level ℓ)) =
                  some (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0) := by
                intro ℓ
                dsimp only [denoteCoord]
                have hlf : listToFinFun (List.nil : List (Level ℓ)) 0 = some Fin.elim0 := by
                  unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
                  congr 1; funext i; exact Fin.elim0 i
                rw [hlf, Option.map_some]
                congr 1
                dsimp [indHeadSpec, HeadSpec.term]
                rw [ctx_lam_zero]
                congr 1 <;> (funext i; exact Fin.elim0 i)
              have hResBF : B₁.resolve nBoolFalse = some occBoolFalse := by
                dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewOcc_boolFalse]
              have hResBT : B₁.resolve nBoolTrue = some occBoolTrue := by
                dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewOcc_boolTrue]
              have hCoBF : B₁.coord occBoolFalse = some (.ctor .here ⟨0, by decide⟩ ⟨0, by decide⟩) := by
                dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_boolFalse]; rfl
              have hCoBT : B₁.coord occBoolTrue = some (.ctor .here ⟨0, by decide⟩ ⟨1, by decide⟩) := by
                dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_boolTrue]; rfl
              refine ⟨(fun {ℓ} ls hlen => by
                  cases ls with
                  | nil => exact ⟨_, hDenBool, by simpa [Expr.instL_param] using hBoolTy (ℓ := ℓ)⟩
                  | cons _ _ => cases hlen),
                (fun np ni ctors rec refl nst all res idx hk => by
                  cases hk
                  refine ⟨rfl, rfl, rfl,
                    ⟨rfl, fun j hj => by
                      have hj2 : j = 0 ∨ j = 1 := by simp [vec2] at hj; omega
                      rcases hj2 with rfl | rfl
                      · exact ⟨occBoolFalse, hResBF, hCoBF⟩
                      · exact ⟨occBoolTrue, hResBT, hCoBT⟩⟩,
                    (fun _ => ⟨rfl, fun s c => by fin_cases s; fin_cases c <;> rfl⟩),
                    (fun c => by fin_cases c <;> exact fun j => Fin.elim0 j),
                    (fun _ => ⟨fun s c f => by fin_cases s; fin_cases c <;> exact Fin.elim0 f,
                      fun s c r => by fin_cases s; fin_cases c <;> exact Fin.elim0 r⟩),
                    ⟨Lvl.zero.succ, rfl, .succ rfl (.zero rfl), .succ .zero⟩⟩),
                (fun _ _ _ hk => by cases hk),
                (fun _ _ _ _ _ _ _ hk => by cases hk),
                (fun _ hk => by cases hk)⟩
            · cases hrl
            · cases hrl),
          (fun r hr hnot => by
            simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact (hnot ⟨0, by decide⟩ rfl).elim
            · exact tr1_row_boolCtor W₂_cur L₀ hRoleInj hBlock ⟨0, by decide⟩ dBoolFalse occBoolFalse (.inl ⟨rfl, rfl, rfl⟩)
            · exact tr1_row_boolCtor W₂_cur L₀ hRoleInj hBlock ⟨1, by decide⟩ dBoolTrue occBoolTrue (.inr ⟨rfl, rfl, rfl⟩)),
          empty_reserved_post⟩⟩)

private def tr2 : RawOpTrace S0 S2 :=
  RawOpTrace.snocInductive tr1 False.sig falseRows
    (by decide)
    (by simp [falseRows])
    (by simp [falseRows])
    (by simp [falseRows])
    (fun r hr => by
      simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ⟨⟨rfl, rfl⟩, List.nodup_nil, by simp [S2, mkWorld, decl2], by simp [S2, resOcc2]⟩)
    (fun r hr _ _ hrc => by
      simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; cases hrc)
    (fun r hr _ _ hk => by
      simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; cases hk)
    (fun _ _ => nofun)
    (fun _ _ _ _ hauth => hauth.elim)
    (by
      have hPred : (fun n => ∃ r ∈ falseRows, r.1 = n) = (fun n => n = nFalse) := by
        funext n; simp [falseRows, eq_comm]
      rw [hPred]; exact mono12)
    none
    ⟨rfl, rfl, fun _ _ => by simp [S2, S1]⟩
    (fun r hr _ => by
      simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ⟨emptyCtx List.nil, .sort Lvl.zero.succ, Lvl.zero.succ,
        (fun _ => rfl), rfl, rfl,
        Derives.inferSort (W := S1.W) (e := eProp) (j := lZero) (u := Lvl.zero) rfl rfl
          (fun _ => ⟨allows_zero List.nil, fun _ => .zero rfl⟩),
        .whnfRefl⟩)
    List.nil
    (fun _ W₂_cur L₀ _ _ hndL hslL _ _ _ _ _ =>
      ⟨Metalean.False.block, decFalse, Metalean.False.wf L₀.E,
       propProjMotiveOKMapStable_of_not_single_unindexed Metalean.False.block (fun _ c _ _ => Fin.elim0 c),
       (fun _ _ h => by cases h),
       fun hRoleInj hBlock => by
         refine ⟨fun r hr s hrl lv ty₀ hden₀ _ => ?_, fun r hr hnot => ?_, empty_reserved_post⟩
         · simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
           have hs : s = ⟨0, by decide⟩ := by cases hrl; rfl
           subst hs
           have htyEq : ty₀ = .sort .zero :=
             inv_denotes_sort0 (by rw [hndL]; rfl) (by rw [hslL]; rfl) hden₀
           subst htyEq
           let B₁ := extendBindingSnocInd L₀.B Metalean.False.block decFalse emptyGen W₂_cur falseRows hRoleInj
           let E₁ := L₀.E.snoc (.inductive Metalean.False.block)
           let eFalseM : ∀ {ℓ : Nat}, Expr (L₀.ζ.snoc (.inductive False.sig)) ℓ 0 :=
             .ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0
           have hFalseTy : ∀ {ℓ : Nat}, E₁[.nil] ⊢ (eFalseM (ℓ := ℓ)) : .sort .zero := by
             intro ℓ
             exact ind_sort0_ty (E := E₁) (ℓ := ℓ) (η := .here) ⟨0, by decide⟩ rfl rfl rfl
           have hDenFalse : ∀ {ℓ : Nat}, denoteCoord E₁ B₁ (.ind .here ⟨0, by decide⟩) (List.nil : List (Level ℓ)) =
               some (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0) := by
             intro ℓ
             dsimp only [denoteCoord]
             have hlf : listToFinFun (List.nil : List (Level ℓ)) 0 = some Fin.elim0 := by
               unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
               congr 1; funext i; exact Fin.elim0 i
             rw [hlf, Option.map_some]
             congr 1
             dsimp [indHeadSpec, HeadSpec.term]
             rw [ctx_lam_zero]
             congr 1 <;> (funext i; exact Fin.elim0 i)
           refine ⟨(fun ls hlen => by
               cases ls with
               | nil => exact ⟨_, hDenFalse, by simpa [eFalseM, Expr.map, Expr.instL_param] using hFalseTy (ℓ := _)⟩
               | cons _ _ => cases hlen),
             (fun np ni ctors rec refl nst all res idx hk => by
               cases hk
               exact ⟨rfl, rfl, rfl, ⟨rfl, fun j hj => by simp [vec0] at hj⟩,
                 (fun _ => ⟨rfl, fun _ c => Fin.elim0 c⟩),
                 (fun c => Fin.elim0 c), (fun hne => (hne rfl).elim),
                 ⟨Lvl.zero, rfl, .zero rfl, .zero⟩⟩),
             (fun _ _ _ hk => by cases hk),
             (fun _ _ _ _ _ _ _ hk => by cases hk),
             (fun _ hk => by cases hk)⟩
         · simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
           exact (hnot ⟨0, by decide⟩ rfl).elim⟩)

/-! #### 2.4 Concrete `Derives` Certificates for `sorryAx`, `bad`, and `good` (`tr3`, `tr4`, `tr5`) -/

private theorem infer_sorryTy :
    Derives S2.W (emptyCtx [pU])
      (.infer .full CEnv.empty eSorryTy (.sort ((Lvl.param pU).succ.imax (Lvl.zero.succ.imax (Lvl.param pU))))) := by
  let Δ := emptyCtx [pU]
  have hNode : ∀ e, S2.W.node e = wNodes e.val := fun _ => rfl
  have hLvl : ∀ l, S2.W.level l = wLevel l := fun _ => rfl
  have hDeclBool : S2.W.decl nBool = some dBool := by simp [S2, mkWorld, decl2, decl1, nBool, nFalse]
  have hDom1 : Derives S2.W Δ (.infer .full CEnv.empty eSortU (.sort (Lvl.param pU).succ)) :=
    .inferSort (hNode eSortU) (hLvl lParamU)
      (fun _ => ⟨by rw [lvl_under_empty]; exact allows_param pU, fun _ => .param rfl (by simp [Δ, emptyCtx])⟩)
  have hEv1 : Derives S2.W Δ (.eval CEnv.empty eSortU (.sort (Lvl.param pU))) :=
    .sort (hNode eSortU) (hLvl lParamU) (by simp [lvl_under_empty])
  let σ₁ := CEnv.empty.push (.rigidVar 0 (.sort (Lvl.param pU)))
  have hEvBool : Derives S2.W Δ (.eval σ₁ eBool (.neutral (.const nBool List.nil .Inductive) List.nil)) :=
    .const (ls := List.nil) (hNode eBool) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclBool, classOf, dBool])) rfl
  let σ₂ := σ₁.push (.rigidVar 1 (.neutral (.const nBool List.nil .Inductive) List.nil))
  have hInfBound1 : Derives S2.W Δ (.infer .full σ₂ eBound1 (.sort (Lvl.param pU))) :=
    .inferBound (hNode eBound1) (by rfl)
      (.vNeutral .headRigid .spineNil)
  have hInfBody : Derives S2.W Δ (.infer .full σ₁ eBoolToAlpha (.sort (Lvl.zero.succ.imax (Lvl.param pU)))) :=
    .inferPi (hNode eBoolToAlpha)
      (infer_const_bool S2.W Δ σ₁ hNode hLvl hDeclBool) .whnfRefl hEvBool
      (cenv_push_below (cenv_empty_below 1)
        (.neutral (.rigid (by omega) (cval_sort_below _ 1)) (fun _ h => nomatch h)))
      (cval_const_nil_below _ _ _ 1)
      hInfBound1 .whnfRefl
  exact .inferPi (hNode eSorryTy) hDom1 .whnfRefl hEv1
    (cenv_empty_below 0) (cval_sort_below _ 0) hInfBody .whnfRefl

private def tr3 : RawOpTrace S0 S3 :=
  RawOpTrace.snocAxiom tr2 nSorry dSorry occSorry
    (List.nodup_singleton pU) ⟨rfl, rfl⟩ rfl
    (by simp [S3, mkWorld, decl3]) (by simp [S3, resOcc3])
    mono23 ⟨rfl, rfl, rfl⟩
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (emptyCtx [pU]) (fun _ => rfl) rfl rfl
    (.sort ((Lvl.param pU).succ.imax (Lvl.zero.succ.imax (Lvl.param pU))))
    ((Lvl.param pU).succ.imax (Lvl.zero.succ.imax (Lvl.param pU)))
    infer_sorryTy .whnfRefl

private theorem check_badVal :
    Derives S3.W (emptyCtx List.nil) (.checkValue true CEnv.empty eBadVal eFalse) := by
  let Δ := emptyCtx List.nil
  have hNode : ∀ e, S3.W.node e = wNodes e.val := fun _ => rfl
  have hLvl : ∀ l, S3.W.level l = wLevel l := fun _ => rfl
  have hDeclBool : S3.W.decl nBool = some dBool := by simp [S3, mkWorld, decl3, decl2, decl1, nBool, nFalse, nSorry]
  have hDeclBoolFalse : S3.W.decl nBoolFalse = some dBoolFalse := by
    simp [S3, mkWorld, decl3, decl2, decl1, nBoolFalse, nBool, nFalse, nSorry]
  have hDeclFalse : S3.W.decl nFalse = some dFalse := by simp [S3, mkWorld, decl3, decl2, nFalse, nSorry]
  have hDeclSorry : S3.W.decl nSorry = some dSorry := by simp [S3, mkWorld, decl3]
  let σRoot : CEnv := CEnv.root (List.singleton pU) (List.singleton Lvl.zero)
  have hRoot : σRoot.IsRoot (List.singleton pU) (List.singleton Lvl.zero) := CEnv.IsRoot.root _ _
  have hSorryTyVal : Derives S3.W Δ (.constType nSorry (List.singleton Lvl.zero) (.pi eSortU σRoot eBoolToAlpha)) :=
    .constType hDeclSorry rfl hRoot
      (.pi (hNode eSorryTy) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩)
  have hInfSorryZero : Derives S3.W Δ (.infer .full CEnv.empty eSorryZero (.pi eSortU σRoot eBoolToAlpha)) :=
    .inferConst (ls := List.singleton Lvl.zero) (hNode eSorryZero)
      (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lZero, List.singleton])
      hDeclSorry rfl
      (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩),
        (fun u hu => by simp [lvl_under_empty, List.singleton] at hu; subst hu; exact allows_zero List.nil),
        (fun _ j hj => by simp [UniverseArgs.toList, vec1] at hj; subst hj; exact .zero rfl)⟩)
      (by simpa [lvl_under_empty] using hSorryTyVal)
  let vFalse : CVal := .neutral (.const nFalse List.nil .Inductive) List.nil
  have hEvFalse : Derives S3.W Δ (.eval CEnv.empty eFalse vFalse) :=
    .const (ls := List.nil) (hNode eFalse) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclFalse, classOf, dFalse])) rfl
  have hInfSorryFalse :
      Derives S3.W Δ (.infer .full CEnv.empty eSorryFalse (.pi eBool (σRoot.push vFalse) eBound1)) :=
    .appFullUses (dir := true) (hNode eSorryFalse) hInfSorryZero .whnfRefl trivial
      (.domPi (.sort (hNode eSortU) (hLvl lParamU) (by
        have hEq : (Lvl.param pU).under σRoot = Lvl.zero := by
          funext φ; rfl
        rw [hEq])))
      (infer_const_false S3.W Δ CEnv.empty hNode hLvl hDeclFalse)
      (fun _ => .convRefl) (fun h => by cases h)
      hEvFalse
      (.instPi (.pi (hNode eBoolToAlpha) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  let vBool : CVal := .neutral (.const nBool List.nil .Inductive) List.nil
  let vBoolFalse : CVal := .neutral (.const nBoolFalse List.nil .Constructor) List.nil
  have hInfBoolFalse : Derives S3.W Δ (.infer .full CEnv.empty eBoolFalse vBool) :=
    .inferConst (ls := List.nil) (hNode eBoolFalse) (by simp [World.args, UniverseArgs.toList]) hDeclBoolFalse rfl
      (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩)
      (.constType (σ₀ := CEnv.empty) hDeclBoolFalse rfl cenv_empty_isRoot
        (.const (ls := List.nil) (hNode eBool) (by simp [World.args, UniverseArgs.toList])
          (.inl (by simp [World.cls, hDeclBool, classOf, dBool])) rfl))
  have hEvBoolFalse : Derives S3.W Δ (.eval CEnv.empty eBoolFalse vBoolFalse) :=
    .const (ls := List.nil) (hNode eBoolFalse) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclBoolFalse, classOf, dBoolFalse])) rfl
  have hInfBadVal : Derives S3.W Δ (.infer .full CEnv.empty eBadVal vFalse) :=
    .appFullUses (dir := true) (hNode eBadVal) hInfSorryFalse .whnfRefl trivial
      (.domPi (.const (ls := List.nil) (hNode eBool) (by simp [World.args, UniverseArgs.toList])
        (.inl (by simp [World.cls, hDeclBool, classOf, dBool])) rfl))
      hInfBoolFalse
      (fun _ => .convRefl) (fun h => by cases h)
      hEvBoolFalse
      (.instPi (.bound (hNode eBound1) (by rfl)))
  exact .checkValueBase (dir := true) hInfBadVal hEvFalse (fun _ => .convRefl) (fun h => by cases h)

private def tr4 : RawOpTrace S0 S4 :=
  RawOpTrace.snocOpaque tr3 nBad dBad occBad eBadVal true
    List.nodup_nil ⟨rfl, rfl⟩ rfl
    (by simp [S4, mkWorld, decl4]) (by simp [S4, resOcc4])
    mono34 ⟨rfl, rfl, rfl⟩
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (emptyCtx List.nil) (fun _ => rfl) rfl rfl
    (.sort Lvl.zero) Lvl.zero
    (infer_const_false S3.W (emptyCtx List.nil) CEnv.empty (fun _ => rfl) (fun _ => rfl)
      (by simp [S3, mkWorld, decl3, decl2, nFalse, nSorry]))
    .whnfRefl (fun _ => rfl) check_badVal

private theorem infer_goodTy :
    Derives S4.W (emptyCtx List.nil) (.infer .full CEnv.empty eGoodTy (.sort (Lvl.zero.imax Lvl.zero))) := by
  let Δ := emptyCtx List.nil
  have hNode : ∀ e, S4.W.node e = wNodes e.val := fun _ => rfl
  have hLvl : ∀ l, S4.W.level l = wLevel l := fun _ => rfl
  have hDeclFalse : S4.W.decl nFalse = some dFalse := by simp [S4, mkWorld, decl4, decl3, decl2, nFalse, nSorry, nBad]
  let vFalse : CVal := .neutral (.const nFalse List.nil .Inductive) List.nil
  have hEvFalse : Derives S4.W Δ (.eval CEnv.empty eFalse vFalse) :=
    .const (ls := List.nil) (hNode eFalse) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclFalse, classOf, dFalse])) rfl
  exact .inferPi (hNode eGoodTy)
    (infer_const_false S4.W Δ CEnv.empty hNode hLvl hDeclFalse) .whnfRefl hEvFalse
    (cenv_empty_below 0) (cval_const_nil_below _ _ _ 0)
    (infer_const_false S4.W Δ (CEnv.empty.push (.rigidVar 0 vFalse)) hNode hLvl hDeclFalse) .whnfRefl

private theorem check_goodVal :
    Derives S4.W (emptyCtx List.nil) (.checkValue true CEnv.empty eGoodVal eGoodTy) := by
  let Δ := emptyCtx List.nil
  have hNode : ∀ e, S4.W.node e = wNodes e.val := fun _ => rfl
  have hDeclFalse : S4.W.decl nFalse = some dFalse := by simp [S4, mkWorld, decl4, decl3, decl2, nFalse, nSorry, nBad]
  let vFalse : CVal := .neutral (.const nFalse List.nil .Inductive) List.nil
  have hEvFalse : Derives S4.W Δ (.eval CEnv.empty eFalse vFalse) :=
    .const (ls := List.nil) (hNode eFalse) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclFalse, classOf, dFalse])) rfl
  let σ₁ := CEnv.empty.push (.rigidVar 0 vFalse)
  have hEvFalse1 : Derives S4.W Δ (.eval σ₁ eFalse vFalse) :=
    .const (ls := List.nil) (hNode eFalse) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclFalse, classOf, dFalse])) rfl
  have hInf0 : Derives S4.W Δ (.infer .full σ₁ eBound0 vFalse) :=
    .inferBound (hNode eBound0) (by rfl)
      (.vNeutral .headRigid .spineNil)
  exact .checkValueLamSame (hNode eGoodVal) (hNode eGoodTy) hEvFalse
    (cenv_empty_below 0) (cval_const_nil_below _ _ _ 0)
    (.checkValueBase (dir := true) hInf0 hEvFalse1 (fun _ => .convRefl) (fun h => by cases h))

/-- Concrete 5-step unfiltered operational trace:
`∅ → Bool → False → sorryAx → (bad : False := sorryAx.{0} False Bool.false) → (good : False → False := fun x => x)`. -/
def witnessTrace : RawOpTrace S0 S5 :=
  RawOpTrace.snocOpaque tr4 nGood dGood occGood eGoodVal true
    List.nodup_nil ⟨rfl, rfl⟩ rfl
    (by simp [S5, mkWorld, decl5]) (by simp [S5, resOcc5])
    mono45 ⟨rfl, rfl, rfl⟩
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (emptyCtx List.nil) (fun _ => rfl) rfl rfl
    (.sort (Lvl.zero.imax Lvl.zero)) Lvl.zero
    infer_goodTy (by
      have himax : Lvl.zero.imax Lvl.zero = Lvl.zero := by funext φ; rfl
      rw [himax]; exact .whnfRefl)
    (fun _ => rfl) check_goodVal

/-! #### 2.5 Pre-Erasure Closure (`PreErasureClosed witnessTrace witnessKeep`) -/

private theorem emptyKnown_clean (W : World) (S_drop : U32 → Bool) (hk : W.known = emptyKnown) :
    KnownClean W S_drop := by
  simp only [KnownClean, hk, emptyKnown]
  exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem cleanTerm_eProp (W : World) (S_drop : U32 → Bool) (hNode : W.node eProp = some (.«Sort» lZero)) :
    CleanTerm W S_drop (fun _ => False) eProp :=
  ⟨(fun m h => by cases h <;> simp [hNode] at *),
   (fun k h => by cases h <;> simp [hNode] at *),
   (fun h => by cases h <;> simp [hNode] at *)⟩

private theorem cleanTerm_eFalse (W : World) (S_drop : U32 → Bool)
    (hNode : W.node eFalse = some (.Const nFalse none)) (hKeepF : S_drop nFalse = false) :
    CleanTerm W S_drop (fun _ => False) eFalse :=
  ⟨(fun m h => by cases h with
    | const hc => rw [hNode] at hc; cases hc; exact hKeepF
    | _ => simp [hNode] at *),
   (fun k h => by cases h <;> simp [hNode] at *),
   (fun h => by cases h <;> simp [hNode] at *)⟩

private theorem cleanTerm_eBound0 (W : World) (S_drop : U32 → Bool)
    (hNode : W.node eBound0 = some (.Bound 0#u32)) :
    CleanTerm W S_drop (fun _ => False) eBound0 :=
  ⟨(fun m h => by cases h <;> simp [hNode] at *),
   (fun k h => by cases h <;> simp [hNode] at *),
   (fun h => by cases h <;> simp [hNode] at *)⟩

private theorem cleanTerm_eGoodTy (W : World) (S_drop : U32 → Bool)
    (hNodePi : W.node eGoodTy = some (.Pi eFalse eFalse))
    (hNodeF : W.node eFalse = some (.Const nFalse none)) (hKeepF : S_drop nFalse = false) :
    CleanTerm W S_drop (fun _ => False) eGoodTy :=
  have hF := cleanTerm_eFalse W S_drop hNodeF hKeepF
  ⟨(fun m h => by cases h with
    | piDom hp h' => rw [hNodePi] at hp; cases hp; exact hF.1 m h'
    | piBody hp h' => rw [hNodePi] at hp; cases hp; exact hF.1 m h'
    | _ => simp [hNodePi] at *),
   (fun k h => by cases h with
    | piDom hp h' => rw [hNodePi] at hp; cases hp; exact hF.2.1 k h'
    | piBody hp h' => rw [hNodePi] at hp; cases hp; exact hF.2.1 k h'
    | _ => simp [hNodePi] at *),
   (fun h => by cases h with
    | piDom hp h' => rw [hNodePi] at hp; cases hp; exact hF.2.2 h'
    | piBody hp h' => rw [hNodePi] at hp; cases hp; exact hF.2.2 h'
    | _ => simp [hNodePi] at *)⟩

private theorem cleanTerm_eGoodVal (W : World) (S_drop : U32 → Bool)
    (hNodeLam : W.node eGoodVal = some (.Lam eFalse eBound0))
    (hNodeF : W.node eFalse = some (.Const nFalse none))
    (hNodeB : W.node eBound0 = some (.Bound 0#u32)) (hKeepF : S_drop nFalse = false) :
    CleanTerm W S_drop (fun _ => False) eGoodVal :=
  have hF := cleanTerm_eFalse W S_drop hNodeF hKeepF
  have hB := cleanTerm_eBound0 W S_drop hNodeB
  ⟨(fun m h => by cases h with
    | lamDom hl h' => rw [hNodeLam] at hl; cases hl; exact hF.1 m h'
    | lamBody hl h' => rw [hNodeLam] at hl; cases hl; exact hB.1 m h'
    | _ => simp [hNodeLam] at *),
   (fun k h => by cases h with
    | lamDom hl h' => rw [hNodeLam] at hl; cases hl; exact hF.2.1 k h'
    | lamBody hl h' => rw [hNodeLam] at hl; cases hl; exact hB.2.1 k h'
    | _ => simp [hNodeLam] at *),
   (fun h => by cases h with
    | lamDom hl h' => rw [hNodeLam] at hl; cases hl; exact hF.2.2 h'
    | lamBody hl h' => rw [hNodeLam] at hl; cases hl; exact hB.2.2 h'
    | _ => simp [hNodeLam] at *)⟩

private theorem statePreErasureClosed_S0 : StatePreErasureClosed S0 witnessKeep :=
  fun _ _ hd => by cases hd

private theorem statePreErasureClosed_S0n : StatePreErasureClosed S0n witnessKeep :=
  fun _ _ hd => by cases hd

private theorem statePreErasureClosed_S1 : StatePreErasureClosed S1 witnessKeep := by
  intro n d hd hdrop
  simp only [S1, mkWorld, decl1] at hd
  by_cases hB : n = nBool
  · subst hB; simp [dropOfKeep, KeepName, S1, resOcc1, witnessKeep, occBool, occFalse, occGood] at hdrop
  · simp only [ite_eq_right hB] at hd
    by_cases hBF : n = nBoolFalse
    · subst hBF; simp [dropOfKeep, KeepName, S1, resOcc1, witnessKeep, nBool, nBoolFalse, occBoolFalse, occFalse, occGood] at hdrop
    · simp only [ite_eq_right hBF] at hd
      by_cases hBT : n = nBoolTrue
      · subst hBT; simp [dropOfKeep, KeepName, S1, resOcc1, witnessKeep, nBool, nBoolFalse, nBoolTrue, occBoolTrue, occFalse, occGood] at hdrop
      · simp [ite_eq_right hBT] at hd

private theorem statePreErasureClosed_onlyFalse {S : RawState}
    (hOnly : ∀ n d, S.W.decl n = some d → dropOfKeep S.resOcc witnessKeep n = false → n = nFalse ∧ d = dFalse)
    (hNode : S.W.node eProp = some (.«Sort» lZero))
    (hKeepF : dropOfKeep S.resOcc witnessKeep nFalse = false) :
    StatePreErasureClosed S witnessKeep := by
  intro n d hd hdrop
  obtain ⟨rfl, rfl⟩ := hOnly n d hd hdrop
  have hP := cleanTerm_eProp S.W (dropOfKeep S.resOcc witnessKeep) hNode
  refine ⟨fun m hedge => ?_, hP.1, hP.2.1, hP.2.2,
    (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
  cases hedge with
  | ty h1 h2 => rw [hd] at h1; cases h1; exact hP.1 m h2
  | defVal h1 _ h2 _ => rw [hd] at h1; cases h1; cases h2
  | recRuleCtor h1 h2 _ => rw [hd] at h1; cases h1; cases h2
  | recRuleRhs h1 h2 _ _ => rw [hd] at h1; cases h1; cases h2
  | ctorInduct h1 h2 => rw [hd] at h1; cases h1; cases h2
  | recInduct h1 h2 => rw [hd] at h1; cases h1; cases h2
  | indCtor h1 h2 h3 => rw [hd] at h1; cases h1; cases h2; simp [vec0] at h3
  | indAll h1 h2 h3 => rw [hd] at h1; cases h1; cases h2; simp [vec1] at h3; subst h3; exact hKeepF

private theorem statePreErasureClosed_S2 : StatePreErasureClosed S2 witnessKeep :=
  statePreErasureClosed_onlyFalse
    (fun n d hd hdrop => by
      simp only [S2, mkWorld, decl2, decl1] at hd
      by_cases hF : n = nFalse
      · simp only [hF, ↓reduceIte, Option.some.injEq] at hd; exact ⟨hF, hd.symm⟩
      · simp only [ite_eq_right hF] at hd
        by_cases hB : n = nBool
        · subst hB; simp [dropOfKeep, KeepName, S2, resOcc2, resOcc1, witnessKeep, nBool, nFalse, occBool, occFalse, occGood] at hdrop
        · simp only [ite_eq_right hB] at hd
          by_cases hBF : n = nBoolFalse
          · subst hBF; simp [dropOfKeep, KeepName, S2, resOcc2, resOcc1, witnessKeep, nBoolFalse, nBool, nFalse, occBoolFalse, occFalse, occGood] at hdrop
          · simp only [ite_eq_right hBF] at hd
            by_cases hBT : n = nBoolTrue
            · subst hBT; simp [dropOfKeep, KeepName, S2, resOcc2, resOcc1, witnessKeep, nBoolTrue, nBoolFalse, nBool, nFalse, occBoolTrue, occFalse, occGood] at hdrop
            · simp [ite_eq_right hBT] at hd)
    rfl (by simp [dropOfKeep, KeepName, S2, resOcc2, witnessKeep])

private theorem statePreErasureClosed_S3 : StatePreErasureClosed S3 witnessKeep :=
  statePreErasureClosed_onlyFalse
    (fun n d hd hdrop => by
      simp only [S3, mkWorld, decl3, decl2, decl1] at hd
      by_cases hS : n = nSorry
      · subst hS; simp [dropOfKeep, KeepName, S3, resOcc3, witnessKeep, occSorry, occFalse, occGood] at hdrop
      · simp only [ite_eq_right hS] at hd
        by_cases hF : n = nFalse
        · simp only [hF, ↓reduceIte, Option.some.injEq] at hd; exact ⟨hF, hd.symm⟩
        · simp only [ite_eq_right hF] at hd
          by_cases hB : n = nBool
          · subst hB; simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, resOcc1, witnessKeep, nBool, nFalse, nSorry, occBool, occFalse, occGood] at hdrop
          · simp only [ite_eq_right hB] at hd
            by_cases hBF : n = nBoolFalse
            · subst hBF; simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, resOcc1, witnessKeep, nBoolFalse, nBool, nFalse, nSorry, occBoolFalse, occFalse, occGood] at hdrop
            · simp only [ite_eq_right hBF] at hd
              by_cases hBT : n = nBoolTrue
              · subst hBT; simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, resOcc1, witnessKeep, nBoolTrue, nBoolFalse, nBool, nFalse, nSorry, occBoolTrue, occFalse, occGood] at hdrop
              · simp [ite_eq_right hBT] at hd)
    rfl (by simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, witnessKeep, nFalse, nSorry])

private theorem statePreErasureClosed_S4 : StatePreErasureClosed S4 witnessKeep :=
  statePreErasureClosed_onlyFalse
    (fun n d hd hdrop => by
      simp only [S4, mkWorld, decl4, decl3, decl2, decl1] at hd
      by_cases hBad : n = nBad
      · subst hBad; simp [dropOfKeep, KeepName, S4, resOcc4, witnessKeep, occBad, occFalse, occGood] at hdrop
      · simp only [ite_eq_right hBad] at hd
        by_cases hS : n = nSorry
        · subst hS; simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, witnessKeep, nSorry, nBad, occSorry, occFalse, occGood] at hdrop
        · simp only [ite_eq_right hS] at hd
          by_cases hF : n = nFalse
          · simp only [hF, ↓reduceIte, Option.some.injEq] at hd; exact ⟨hF, hd.symm⟩
          · simp only [ite_eq_right hF] at hd
            by_cases hB : n = nBool
            · subst hB; simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, resOcc1, witnessKeep, nBool, nFalse, nSorry, nBad, occBool, occFalse, occGood] at hdrop
            · simp only [ite_eq_right hB] at hd
              by_cases hBF : n = nBoolFalse
              · subst hBF; simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, resOcc1, witnessKeep, nBoolFalse, nBool, nFalse, nSorry, nBad, occBoolFalse, occFalse, occGood] at hdrop
              · simp only [ite_eq_right hBF] at hd
                by_cases hBT : n = nBoolTrue
                · subst hBT; simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, resOcc1, witnessKeep, nBoolTrue, nBoolFalse, nBool, nFalse, nSorry, nBad, occBoolTrue, occFalse, occGood] at hdrop
                · simp [ite_eq_right hBT] at hd)
    rfl (by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, witnessKeep, nFalse, nSorry, nBad])

theorem witness_preErasureClosed : PreErasureClosed witnessTrace witnessKeep := by
  refine ⟨⟨⟨⟨⟨statePreErasureClosed_S0, statePreErasureClosed_S0n, statePreErasureClosed_S1,
    fun r₁ hr₁ r₂ hr₂ => by
      simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
      rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl <;> rfl,
    fun r₀ hr₀ hk => by
      simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr₀
      rcases hr₀ with rfl | rfl | rfl <;>
        simp [witnessKeep, occBool, occBoolFalse, occBoolTrue, occFalse, occGood] at hk⟩,
    statePreErasureClosed_S1, statePreErasureClosed_S2,
    fun r₁ hr₁ r₂ hr₂ => by
      simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
      subst hr₁; subst hr₂; rfl,
    fun r₀ hr₀ _ =>
      ⟨(fun r hr _ => by
        simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        exact ⟨cleanTerm_eProp _ _ rfl, .inl (emptyKnown_clean _ _ rfl)⟩),
       (fun _ hc => by cases hc)⟩⟩,
    statePreErasureClosed_S2,
    fun hk => by simp [witnessKeep, occSorry, occFalse, occGood] at hk⟩,
    statePreErasureClosed_S3,
    fun hk => by simp [witnessKeep, occBad, occFalse, occGood] at hk⟩,
    statePreErasureClosed_S4,
    fun _ =>
      ⟨cleanTerm_eGoodTy _ _ rfl rfl (by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, witnessKeep, nFalse, nSorry, nBad]),
       cleanTerm_eGoodVal _ _ rfl rfl rfl (by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, witnessKeep, nFalse, nSorry, nBad]),
       .inl (emptyKnown_clean _ _ rfl)⟩⟩

/-! #### 2.6 Headline Non-Vacuous `sorryAx` Witness Theorem -/

private theorem exprDenotes_eFalse_eq {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {ηF : Head ζ (.inductive False.sig)} {T : Expr ζ 0 0}
    (hF : nodes eFalse.val = some (.Const nFalse none))
    (hRes : B.resolve nFalse = some occFalse)
    (hCo : B.coord occFalse = some (.ind ηF ⟨0, by decide⟩))
    (hden : ExprDenotes E .all B nodes srcLevels List.nil List.nodup_nil .nil (fun _ => none) eFalse T) :
    T = Expr.false ηF := by
  cases hden with
  | const hnd hres hco hus hdc =>
    rw [hF] at hnd; cases hnd
    rw [hRes] at hres; cases hres
    rw [hCo] at hco; cases hco
    simp only [UniverseArgs.toList] at hus; cases hus
    dsimp only [denoteCoord] at hdc
    have hlf : listToFinFun (List.nil : List (Level 0)) 0 = some Fin.elim0 := by
      unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
      congr 1; funext i; exact Fin.elim0 i
    rw [hlf, Option.map_some, Option.some.injEq] at hdc
    subst hdc
    dsimp [Expr.false, Expr.wkClosed, indHeadSpec, HeadSpec.term]
    rw [ctx_lam_zero]
    congr 1 <;> (funext i; exact Fin.elim0 i)
  | _ => simp [hF] at *

private theorem exprDenotes_eGoodTy_unique {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {T₁ T₂ : Expr ζ 0 0}
    (hPi : nodes eGoodTy.val = some (.Pi eFalse eFalse))
    (hF : nodes eFalse.val = some (.Const nFalse none))
    (h1 : ExprDenotes E .all B nodes srcLevels List.nil List.nodup_nil .nil (fun _ => none) eGoodTy T₁)
    (h2 : ExprDenotes E .all B nodes srcLevels List.nil List.nodup_nil .nil (fun _ => none) eGoodTy T₂) :
    T₁ = T₂ := by
  cases h1 with
  | pi hnd1 hd1 hb1 =>
    cases h2 with
    | pi hnd2 hd2 hb2 =>
      rw [hPi] at hnd1 hnd2; cases hnd1; cases hnd2
      cases hd1 with
      | const hnd1 hres1 hco1 hus1 hdc1 =>
        cases hd2 with
        | const hnd2 hres2 hco2 hus2 hdc2 =>
          rw [hF] at hnd1 hnd2; cases hnd1; cases hnd2
          rw [hres1] at hres2; cases hres2
          rw [hco1] at hco2; cases hco2
          simp only [UniverseArgs.toList] at hus1 hus2; cases hus1; cases hus2
          rw [hdc1] at hdc2; cases hdc2
          cases hb1 with
          | const hnd1' hres1' hco1' hus1' hdc1' =>
            cases hb2 with
            | const hnd2' hres2' hco2' hus2' hdc2' =>
              rw [hF] at hnd1' hnd2'; cases hnd1'; cases hnd2'
              rw [hres1'] at hres2'; cases hres2'
              rw [hco1'] at hco2'; cases hco2'
              simp only [UniverseArgs.toList] at hus1' hus2'; cases hus1'; cases hus2'
              rw [hdc1'] at hdc2'; cases hdc2'; rfl
            | _ => simp [hF] at *
          | _ => simp [hF] at *
        | _ => simp [hF] at *
      | _ => simp [hF] at *
    | _ => simp [hPi] at *
  | _ => simp [hPi] at *

private theorem indSig_eq_falseSig {ι : IndSig}
    (hnl : ι.nlevels = 0) (hnp : ι.nparams = 0) (hns : ι.nsorts = 1) (hnn : ι.nnested = 0)
    (hni : ∀ s : Fin ι.nsorts, ι.nindices s = 0) (hnc : ∀ s : Fin ι.nsorts, ι.nctors s = 0) :
    ι = False.sig := by
  cases ι with
  | mk nlevels nparams nsorts nnested nindices nctors ctors auxNindices auxNctors auxCtors =>
    dsimp only at hnl hnp hns hnn hni hnc
    subst hnl; subst hnp; subst hns; subst hnn
    have hni' : nindices = fun _ => 0 := funext hni
    have hnc' : nctors = fun _ => 0 := funext hnc
    have hauxNi : auxNindices = Fin.elim0 := funext fun a => Fin.elim0 a
    have hauxNc : auxNctors = Fin.elim0 := funext fun a => Fin.elim0 a
    subst hni'; subst hnc'; subst hauxNi; subst hauxNc
    dsimp [False.sig]
    congr 1
    · funext s c; exact Fin.elim0 c
    · funext a; exact Fin.elim0 a

private theorem roleCoord_sig_eq_of_entryIndex {ζ : Sigs} {sig : Sig}
    {rc : RoleCoord (ζ := ζ)} {η : Head ζ sig} (h : rc.entryIndex = η.position) :
    (match rc with
     | .const k nl _ => sig = .const k nl
     | .ind (ι := ι) _ _ => sig = .inductive ι
     | .ctor (ι := ι) _ _ _ => sig = .inductive ι
     | .recr (ι := ι) _ _ => sig = .inductive ι
     | .quotTy _ => sig = .quot
     | .quotMk _ => sig = .quot
     | .quotLift _ => sig = .quot
     | .quotInd _ => sig = .quot) := by
  cases rc with
  | const k nl η' => exact (head_position_inj h).1.symm
  | ind η' s => exact (head_position_inj h).1.symm
  | ctor η' s c => exact (head_position_inj h).1.symm
  | recr η' s => exact (head_position_inj h).1.symm
  | quotTy η' => exact (head_position_inj h).1.symm
  | quotMk η' => exact (head_position_inj h).1.symm
  | quotLift η' => exact (head_position_inj h).1.symm
  | quotInd η' => exact (head_position_inj h).1.symm

private theorem witness_kept_cases {n : U32} {occ : Occurrence}
    (hro : S5.resOcc n = some occ) (hk : witnessKeep occ = true) :
    (n = nFalse ∧ occ = occFalse) ∨ (n = nGood ∧ occ = occGood) := by
  simp only [S5, resOcc5, resOcc4, resOcc3, resOcc2, resOcc1] at hro
  by_cases hG : n = nGood
  · subst hG; simp at hro; exact .inr ⟨rfl, hro.symm⟩
  · simp only [ite_eq_right hG] at hro
    by_cases hBad : n = nBad
    · subst hBad; simp at hro; subst hro; simp [witnessKeep, occBad, occFalse, occGood] at hk
    · simp only [ite_eq_right hBad] at hro
      by_cases hS : n = nSorry
      · subst hS; simp at hro; subst hro; simp [witnessKeep, occSorry, occFalse, occGood] at hk
      · simp only [ite_eq_right hS] at hro
        by_cases hF : n = nFalse
        · subst hF; simp at hro; exact .inl ⟨rfl, hro.symm⟩
        · simp only [ite_eq_right hF] at hro
          by_cases hB : n = nBool
          · subst hB; simp at hro; subst hro; simp [witnessKeep, occBool, occFalse, occGood] at hk
          · simp only [ite_eq_right hB] at hro
            by_cases hBF : n = nBoolFalse
            · subst hBF; simp at hro; subst hro; simp [witnessKeep, occBoolFalse, occFalse, occGood] at hk
            · simp only [ite_eq_right hBF] at hro
              by_cases hBT : n = nBoolTrue
              · subst hBT; simp at hro; subst hro; simp [witnessKeep, occBoolTrue, occFalse, occGood] at hk
              · simp [ite_eq_right hBT] at hro

/-- **Non-vacuous `sorryAx` Footprint Witness (`sorryAx_footprint_witness`):**
On the concrete 5-step trace `witnessTrace` (`Bool`, `False`, `sorryAx`, `bad : False`, `good : False → False`)
with `witnessKeep = {False, good}`:
1. `sorryAx` and `bad` are dropped (`witnessKeep occSorry = false`, `witnessKeep occBad = false`,
   `R.B'.resolve nSorry = none`, `R.B'.resolve nBad = none`);
2. The **full** realized environment `R.E` IS genuinely inconsistent (`∃ ηF_full e_bad, R.E[.nil] ⊢ e_bad : Expr.false ηF_full`,
   witnessed by the admitted `bad : False`);
3. The **restricted** realized environment `R.E'` satisfies `PreModeledOn R.pre'` and IS provably
   consistent (`R.E'.Con`, `¬ ∃ e, R.E'[.nil] ⊢ e : Expr.falseTy`, AND
   `¬ ∃ e, R.E'[.nil] ⊢ e : Expr.false ηF'` for the kept `False` head `ηF'`);
4. The `sorry`-free theorem `good : False → False := fun x => x` IS kept (`R.B'.resolve nGood = some occGood`),
   inhabits its restricted type `T_good'` in `R.E'`, and its pre-erasure proof `v_good'` transports
   identically along `R.ι.toHeadRen` to a well-typed proof of `T_good'.mapHead R.ι.toHeadRen` in `R.E`. -/
theorem sorryAx_footprint_witness :
    let R := footprint_structural_restriction witnessTrace witnessKeep witnessSeed' witness_preErasureClosed
    -- 1. `sorryAx` and `bad` are absent from the restricted world
    witnessKeep occSorry = false ∧
    witnessKeep occBad = false ∧
    R.B'.resolve nSorry = none ∧
    R.B'.resolve nBad = none ∧
    -- 2. The full world `R.E` IS literally inconsistent (inhabits `False` via `bad`)
    (∃ (ηF_full : Head R.ζ (.inductive False.sig)) (e_bad : Expr R.ζ 0 0),
      R.B.coord occFalse = some (.ind ηF_full ⟨0, by decide⟩) ∧
      (R.E[.nil] ⊢ e_bad : Expr.false ηF_full)) ∧
    -- 3. The restricted world `R.E'` IS provably consistent and excludes both `Expr.falseTy` and `False`
    (∃ (_m' : Env.Model.{0} R.E') (ηF' : Head R.ζ' (.inductive False.sig)),
      R.B'.coord occFalse = some (.ind ηF' ⟨0, by decide⟩) ∧
      R.E'.Con ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF')) ∧
    -- 4. `good` is kept, typed in `R.E'`, and its pre-erasure proof transports cleanly along `R.ι`
    (R.B'.resolve nGood = some occGood ∧
     ∃ (T_good' v_good' e_good' : Expr R.ζ' 0 0),
       ExprDenotes R.E' .all R.B' S5.nodes S5.srcLevels List.nil List.nodup_nil .nil (fun _ => none) eGoodTy T_good' ∧
       ExprDenotes R.E' .all R.B' S5.nodes S5.srcLevels List.nil List.nodup_nil .nil (fun _ => none) eGoodVal v_good' ∧
       (R.E'[.nil] ⊢ e_good' : T_good') ∧
       (R.E'[.nil] ⊢ v_good' : T_good') ∧
       ExprDenotes R.E .all R.B S5.nodes S5.srcLevels List.nil List.nodup_nil .nil (fun _ => none) eGoodVal
         (v_good'.mapHead R.ι.toHeadRen) ∧
       (R.E[.nil] ⊢ v_good'.mapHead R.ι.toHeadRen : T_good'.mapHead R.ι.toHeadRen)) := by
  intro R
  have hDropSorry : witnessKeep occSorry = false := by decide
  have hDropBad : witnessKeep occBad = false := by decide
  have hKeepFalse : witnessKeep occFalse = true := by decide
  have hKeepGood : witnessKeep occGood = true := by decide
  have hResSorryNone : R.B'.resolve nSorry = none := by
    cases h : R.B'.resolve nSorry with
    | none => rfl
    | some o =>
      have ⟨hFull, hKo⟩ := (R.hResKeep nSorry o).mp h
      have hro := ((R.hResOcc nSorry o).mp hFull).1
      simp [S5, resOcc5, resOcc4, resOcc3, nSorry, nGood, nBad] at hro
      subst hro; rw [hDropSorry] at hKo; cases hKo
  have hResBadNone : R.B'.resolve nBad = none := by
    cases h : R.B'.resolve nBad with
    | none => rfl
    | some o =>
      have ⟨hFull, hKo⟩ := (R.hResKeep nBad o).mp h
      have hro := ((R.hResOcc nBad o).mp hFull).1
      simp [S5, resOcc5, resOcc4, nBad, nGood] at hro
      subst hro; rw [hDropBad] at hKo; cases hKo
  have hResFalseFull : R.B.resolve nFalse = some occFalse :=
    (R.hResOcc nFalse occFalse).mpr
      ⟨by simp [S5, resOcc5, resOcc4, resOcc3, resOcc2, nFalse, nSorry, nBad, nGood],
       dFalse, by simp [S5, mkWorld, decl5, decl4, decl3, decl2, nFalse, nSorry, nBad, nGood], ⟨rfl, rfl⟩⟩
  have hResFalse' : R.B'.resolve nFalse = some occFalse :=
    (R.hResKeep nFalse occFalse).mpr ⟨hResFalseFull, hKeepFalse⟩
  -- Extract kept `False` coordinate in `R.B'` directly from `R.hAgrees'.declSound` (zero unfolding of `R`)
  have hDeclFalse' : (maskWorld S5.W (dropOfKeep S5.resOcc witnessKeep)).decl nFalse = some dFalse := by
    simp [maskWorld, dropOfKeep, KeepName, S5, resOcc5, resOcc4, resOcc3, resOcc2, witnessKeep,
      mkWorld, decl5, decl4, decl3, decl2, nFalse, nSorry, nBad, nGood]
  have hRowFalse' := R.hAgrees'.declSound nFalse dFalse occFalse hDeclFalse' hResFalse'
  obtain ⟨rcF', _, _, _, hcoF', _, _, _, _, _, hIndF', _, _, _⟩ := hRowFalse'
  obtain ⟨ιF, ηF0', sF', _, hrcF', _, hnpF, hniF, hnsF, ⟨hctF, _⟩, hrecF, _, _, ⟨_, hnlF, _, _⟩⟩ :=
    hIndF' 0#usize 0#usize vec0 false false 0#usize (vec1 nFalse) lZero 0#u32 rfl
  subst hrcF'
  have hιF : ιF = False.sig :=
    indSig_eq_falseSig hnlF hnpF.symm (by simpa [vec1] using hnsF.symm) (hrecF rfl).1
      (fun s => by
        have hs : s = sF' := by
          apply Fin.ext; have h1 := s.isLt; have h2 := sF'.isLt
          have hns1 : ιF.nsorts = 1 := by simpa [vec1] using hnsF.symm
          omega
        subst hs; exact hniF.symm)
      (fun s => by
        have hs : s = sF' := by
          apply Fin.ext; have h1 := s.isLt; have h2 := sF'.isLt
          have hns1 : ιF.nsorts = 1 := by simpa [vec1] using hnsF.symm
          omega
        subst hs; simpa [vec0] using hctF.symm)
  subst hιF
  have hsF0 : sF' = ⟨0, by decide⟩ := by
    have hlt := sF'.isLt
    change sF'.val < 1 at hlt
    exact Fin.ext (by dsimp only; omega)
  subst hsF0
  -- Full-world inconsistency witness via `bad : False`
  have hFullInconsistent :
      ∃ (ηF_full : Head R.ζ (.inductive False.sig)) (e_bad : Expr R.ζ 0 0),
        R.B.coord occFalse = some (.ind ηF_full ⟨0, by decide⟩) ∧
        (R.E[.nil] ⊢ e_bad : Expr.false ηF_full) := by
    have hResBadFull : R.B.resolve nBad = some occBad :=
      (R.hResOcc nBad occBad).mpr
        ⟨by simp [S5, resOcc5, resOcc4, nBad, nGood],
         dBad, by simp [S5, mkWorld, decl5, decl4, nBad, nGood], ⟨rfl, rfl⟩⟩
    have hCoFFull : R.B.coord occFalse = some (.ind (R.ι.toHeadRen.apply ηF0') ⟨0, by decide⟩) :=
      R.hCoordMap occFalse (.ind ηF0' ⟨0, by decide⟩) hcoF'
    have hRowBad := R.hAgrees.declSound nBad dBad occBad
      (by simp [S5, mkWorld, decl5, decl4, nBad, nGood]) hResBadFull
    obtain ⟨rcB, _, tyB, _, _, hdenB, _, _, hdenCB, _⟩ := hRowBad
    obtain ⟨e_bad, _, hty_bad⟩ := hdenCB List.nil rfl
    have hTyEq : tyB = Expr.false (R.ι.toHeadRen.apply ηF0') :=
      exprDenotes_eFalse_eq rfl hResFalseFull hCoFFull hdenB
    subst hTyEq
    exact ⟨R.ι.toHeadRen.apply ηF0', e_bad, hCoFFull, by simpa [Expr.instL_param] using hty_bad⟩
  -- `PreModeledOn R.pre'` via black-box `preModeledOn_of_entriesCovered` (zero unfolding of `R`)
  have hResGoodFull : R.B.resolve nGood = some occGood :=
    (R.hResOcc nGood occGood).mpr
      ⟨by simp [S5, resOcc5], dGood, by simp [S5, mkWorld, decl5], ⟨rfl, rfl⟩⟩
  have hResGood' : R.B'.resolve nGood = some occGood :=
    (R.hResKeep nGood occGood).mpr ⟨hResGoodFull, hKeepGood⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hInstG, _⟩ :=
    R.hPreBody nGood dGood eGoodVal (.inl ⟨rfl, rfl, rfl⟩) occGood hResGoodFull hKeepGood
  have hSupp' : PreModeledOn R.pre' :=
    preModeledOn_of_entriesCovered R fun {sig} η' n occ rc' hres hk hco hidx {ζ₁} {E₁} e q _ => by
      have hro := ((R.hResOcc n occ).mp ((R.hResKeep n occ).mp hres).1).1
      rcases witness_kept_cases hro hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hcoF'] at hco; cases hco
        have hsig : sig = .inductive False.sig := roleCoord_sig_eq_of_entryIndex hidx
        subst hsig
        cases e with
        | «inductive» I => exact Or.inl ⟨rfl, fun _ c => Fin.elim0 c, fun _ c => Fin.elim0 c⟩
      · rcases hInstG with ⟨_, ηG', hcoG', _⟩ | ⟨_, ηG', hcoG', _⟩
        · rw [hcoG'] at hco; cases hco
          have hsig : sig = .const .opaque 0 := roleCoord_sig_eq_of_entryIndex hidx
          subst hsig; cases e; trivial
        · rw [hcoG'] at hco; cases hco
          have hsig : sig = .const .def 0 := roleCoord_sig_eq_of_entryIndex hidx
          subst hsig; cases e; trivial
  obtain ⟨m', hCon', hNoFalseTy', hNoFalse', _, _⟩ :=
    footprint_relative_soundness_and_consistency witnessTrace witnessKeep witnessSeed'
      witness_preErasureClosed punitModel hSupp'
  have hTarget := footprint_target_entry_and_body witnessTrace witnessKeep witnessSeed'
    witness_preErasureClosed (th := nGood) (d := dGood) (occ := occGood)
    (by simp [S5, mkWorld, decl5]) hResGoodFull hKeepGood
  obtain ⟨_, _, _, _, T_good', e_good', _, _, _, _, hdenT', _, _, _, _, heTy', hPB⟩ := hTarget
  obtain ⟨_, _, T₂', v_good', hdenT2', hdenV', _, hvTy', _, _, hdenVFull, hvTyFull, _, _, _⟩ := hPB eGoodVal (.inl ⟨rfl, rfl, rfl⟩)
  have hTeq : T₂' = T_good' := exprDenotes_eGoodTy_unique rfl rfl hdenT2' hdenT'
  subst hTeq
  exact ⟨hDropSorry, hDropBad, hResSorryNone, hResBadNone, hFullInconsistent,
    ⟨m', ηF0', hcoF', hCon', hNoFalseTy', hNoFalse' ηF0'⟩,
    ⟨hResGood', T₂', v_good', e_good', hdenT2', hdenV', heTy', hvTy', hdenVFull, hvTyFull⟩⟩

end SorryAxWitness

/-! ### 3. Concrete Non-Vacuous `String.ofList` Witness (`StringOfListWitness`) -/

namespace StringOfListWitness

private theorem usize_max_ge_2 : 2 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h]
  · rw [U32.max_eq]; decide
  · rw [U64.max_eq]; decide

private def vec0 {α : Type} : alloc.vec.Vec α :=
  alloc.vec.Vec.from [] (by simp)

private def vec1 {α : Type} (x : α) : alloc.vec.Vec α :=
  alloc.vec.Vec.from [x] (by have := usize_max_ge_2; simp; omega)

def lZero : U32 := 0#u32
def lParamU : U32 := 1#u32
def pU : U32 := 10#u32

def nString : U32 := 1#u32
def nStrOfList : U32 := 2#u32
def nSorry : U32 := 3#u32

def occString : Occurrence := ⟨0, 0, 0⟩
def occStrOfList : Occurrence := ⟨0, 1, 0⟩
def occSorry : Occurrence := ⟨0, 2, 0⟩

def eProp : U32 := 0#u32
def eSortU : U32 := 1#u32
def eBound0 : U32 := 2#u32
def eString : U32 := 3#u32
def eStrOfListTy : U32 := 4#u32   -- String → String
def eStrOfListVal : U32 := 5#u32  -- fun (x : String) => x
def eSorryTy : U32 := 6#u32       -- (α : Sort u) → α

def wSrcLevels : Nat → Option level_ast.Univ
  | 0 => some .Zero
  | 1 => some (.Param pU)
  | _ => none

def wLevel (l : U32) : Option Lvl :=
  if l = lZero then some Lvl.zero
  else if l = lParamU then some (Lvl.param pU)
  else none

def wNodes : Nat → Option expr_ast.Node
  | 0 => some (.«Sort» lZero)
  | 1 => some (.«Sort» lParamU)
  | 2 => some (.Bound 0#u32)
  | 3 => some (.Const nString none)
  | 4 => some (.Pi eString eString)
  | 5 => some (.Lam eString eBound0)
  | 6 => some (.Pi eSortU eBound0)
  | _ => none

def dString : DeclInfo :=
  ⟨List.nil, eProp, .Inductive 0#usize 0#usize vec0 false false 0#usize (vec1 nString) lZero 0#u32, false, false⟩
def dStrOfList : DeclInfo :=
  ⟨List.nil, eStrOfListTy, .Definition eStrOfListVal (.Regular 0#u32), false, false⟩
def dSorry : DeclInfo :=
  ⟨[pU], eSorryTy, .Axiom, false, false⟩

def gen1 : GenContextC where
  resolve sp := if sp == `String then some nString else none
  domainOnly sp h := by
    have hs : sp ≠ `String := fun he => h (he ▸ by decide)
    simp [beq_iff_eq, hs]
  injective s1 s2 n h1 h2 := by
    by_cases h1s : s1 = `String <;> by_cases h2s : s2 = `String
    · exact h1s.trans h2s.symm
    · simp [beq_iff_eq, h2s] at h2
    · simp [beq_iff_eq, h1s] at h1
    · simp [beq_iff_eq, h1s] at h1

def gen2 : GenContextC where
  resolve sp :=
    if sp == `String then some nString
    else if sp == `String.ofList then some nStrOfList
    else none
  domainOnly sp h := by
    have hs : sp ≠ `String := fun he => h (he ▸ by decide)
    have ho : sp ≠ `String.ofList := fun he => h (he ▸ by decide)
    simp [beq_iff_eq, hs, ho]
  injective s1 s2 n h1 h2 := by
    by_cases h1s : s1 = `String
    · subst h1s; simp at h1; subst h1
      by_cases h2s : s2 = `String
      · exact h2s.symm
      · by_cases h2o : s2 = `String.ofList
        · subst h2o; simp [nString, nStrOfList] at h2
        · simp [beq_iff_eq, h2s, h2o] at h2
    · by_cases h1o : s1 = `String.ofList
      · subst h1o; simp at h1; subst h1
        by_cases h2s : s2 = `String
        · subst h2s; simp [nString, nStrOfList] at h2
        · by_cases h2o : s2 = `String.ofList
          · exact h2o.symm
          · simp [beq_iff_eq, h2s, h2o] at h2
      · simp [beq_iff_eq, h1s, h1o] at h1

def known1 : nbe.Known := { emptyKnown with string := some nString }
def known2 : nbe.Known := { known1 with string_of_list := some nStrOfList }

def mkWorld (hasNodes : Bool) (decl : U32 → Option DeclInfo) (kn : nbe.Known) : World where
  node e := if hasNodes then wNodes e.val else none
  srcLevel l := wSrcLevels l.val
  level l := wLevel l
  decl := decl
  known := kn
  natOp _ := none
  authorized _ := False

def decl0 : U32 → Option DeclInfo := fun _ => none
def decl1 (n : U32) : Option DeclInfo := if n = nString then some dString else none
def decl2 (n : U32) : Option DeclInfo := if n = nStrOfList then some dStrOfList else decl1 n
def decl3 (n : U32) : Option DeclInfo := if n = nSorry then some dSorry else decl2 n

def resOcc0 : U32 → Option Occurrence := fun _ => none
def resOcc1 (n : U32) : Option Occurrence := if n = nString then some occString else none
def resOcc2 (n : U32) : Option Occurrence := if n = nStrOfList then some occStrOfList else resOcc1 n
def resOcc3 (n : U32) : Option Occurrence := if n = nSorry then some occSorry else resOcc2 n

def S0 : RawState := RawState.empty wSrcLevels (mkWorld false decl0 emptyKnown)
def S0n : RawState := ⟨mkWorld true decl0 emptyKnown, emptyGen, wNodes, wSrcLevels, resOcc0,
  fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
def S1 : RawState := ⟨mkWorld true decl1 known1, gen1, wNodes, wSrcLevels, resOcc1,
  fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
def S2 : RawState := ⟨mkWorld true decl2 known2, gen2, wNodes, wSrcLevels, resOcc2,
  fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
def S3 : RawState := ⟨mkWorld true decl3 known2, gen2, wNodes, wSrcLevels, resOcc3,
  fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩

def strKeep (o : Occurrence) : Bool := o == occString || o == occStrOfList

private theorem wLevel_eval (l : U32) (u : Lvl) (h : wLevel l = some u) :
    RawUnivEval wSrcLevels l u := by
  unfold wLevel at h
  split at h
  · next h0 => subst h0; cases h; exact .zero rfl
  · split at h
    · next h1 => subst h1; cases h; exact .param rfl
    · cases h

def strSeed : SeedData S0 :=
  SeedData.ofEmpty (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h) wLevel_eval rfl

def strSeed' : RestrictedSeed strSeed strKeep :=
  RestrictedSeed.ofEmpty (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h) wLevel_eval rfl strKeep

private def emptyCtx (ps : List U32) : Ctx where
  depth := 0; params := ps; scope := 0; unsafe_ := false; partial_ := false
  locals _ := none; context := 0

private def decStr {ζ : Sigs} {E : Env ζ} :
    IndBlockDecor (E.snoc (.inductive (Metalean.False.block (ζ := ζ)))) .here where
  ctorPerm | .inl _, c => Fin.elim0 c | .inr a, _ => Fin.elim0 a
  srcFields | .inl _, c => Fin.elim0 c | .inr a, _ => Fin.elim0 a
  onlyProp := false

def strRows : List (U32 × DeclInfo × Occurrence × IndBlockRole False.sig) :=
  [(nString, dString, occString, .ind ⟨0, by decide⟩)]

private theorem mono00n : RawStepMono S0 S0n (fun _ => False) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => h.elim),
   (fun _ _ h => by cases h), (fun _ _ h => h), (fun _ _ => Iff.rfl), (fun _ _ h => h),
   wLevel_eval,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ _ => ⟨rfl, Iff.rfl⟩),
   (fun _ _ h => by cases h), (fun _ _ => rfl), (fun _ h => h.elim),
   (fun _ _ _ h => by cases h)⟩

private theorem mono01 : RawStepMono S0n S1 (fun n => n = nString) :=
  ⟨(fun _ _ h => by cases h),
   (fun n d h => by
     right; simp only [S1, mkWorld, decl1] at h
     by_cases hn : n = nString
     · exact hn
     · simp [hn] at h),
   (fun _ _ => ⟨rfl, rfl⟩),
   (fun _ _ h => h), (fun _ _ h => h), (fun _ _ => Iff.rfl), (fun _ _ h => h), wLevel_eval,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   (fun _ _ h => by cases h),
   (fun _ _ _ _ => rfl),
   (fun _ _ _ => ⟨rfl, Iff.rfl⟩),
   (fun _ _ h => by cases h),
   (fun n hne => by simp [S0n, S1, resOcc0, resOcc1, hne]),
   (fun _ _ _ _ h => by cases h),
   (fun n₁ n₂ o h1 h2 => by
     simp only [S1, resOcc1] at h1 h2
     by_cases a1 : n₁ = nString <;> by_cases a2 : n₂ = nString
     · exact a1.trans a2.symm
     · simp [a2] at h2
     · simp [a1] at h1
     · simp [a1] at h1)⟩

private theorem mono12 : RawStepMono S1 S2 (· = nStrOfList) :=
  ⟨(fun n d h => by
     simp only [S1, mkWorld, decl1] at h
     by_cases hn : n = nString
     · subst hn; simp at h; subst h; simp [S2, mkWorld, decl2, decl1, nString, nStrOfList]
     · simp [hn] at h),
   (fun n d h => by
     simp only [S2, mkWorld, decl2] at h
     by_cases hn : n = nStrOfList
     · exact .inr hn
     · simp only [ite_eq_right hn] at h; exact .inl h),
   (fun n hn => by subst hn; simp [S1, mkWorld, decl1, resOcc1, nString, nStrOfList]),
   (fun _ _ h => h), (fun _ _ h => h), (fun _ _ => Iff.rfl), (fun _ _ h => h), wLevel_eval,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   (fun sp n h => by
     by_cases hs : sp = `String
     · subst hs; simp [S1, gen1] at h; subst h; simp [S2, gen2]
     · simp [S1, gen1, beq_iff_eq, hs] at h),
   (fun sp n h2 h1 => by
     by_cases hs : sp = `String
     · subst hs; simp [S1, gen1] at h1
     · by_cases ho : sp = `String.ofList
       · subst ho; simp [S2, gen2] at h2; subst h2; simp [S1, mkWorld, decl1, nString, nStrOfList]
       · simp [S2, gen2, beq_iff_eq, hs, ho] at h2),
   (fun _ _ _ => ⟨rfl, Iff.rfl⟩),
   (fun n o h => by
     simp only [S1, resOcc1] at h
     by_cases hn : n = nString
     · subst hn; simp at h; subst h; simp [S2, resOcc2, resOcc1, nString, nStrOfList]
     · simp [hn] at h),
   (fun n hne => by simp [S1, S2, resOcc2, hne]),
   (fun n hn m o hm hEq => by
     subst hn; simp [S2, resOcc2] at hEq; subst hEq
     simp only [S1, resOcc1] at hm
     by_cases hm1 : m = nString
     · subst hm1; simp [occString, occStrOfList] at hm
     · simp [hm1] at hm),
   (fun n₁ n₂ o h1 h2 => by
     simp only [S2, resOcc2, resOcc1] at h1 h2
     by_cases a1 : n₁ = nStrOfList <;> by_cases a2 : n₂ = nStrOfList
     · exact a1.trans a2.symm
     · simp only [a1, ↓reduceIte, Option.some.injEq] at h1; subst h1
       simp only [ite_eq_right a2] at h2
       by_cases b2 : n₂ = nString
       · simp [b2, occString, occStrOfList] at h2
       · simp [b2] at h2
     · simp only [a2, ↓reduceIte, Option.some.injEq] at h2; subst h2
       simp only [ite_eq_right a1] at h1
       by_cases b1 : n₁ = nString
       · simp [b1, occString, occStrOfList] at h1
       · simp [b1] at h1
     · simp only [ite_eq_right a1] at h1; simp only [ite_eq_right a2] at h2
       by_cases b1 : n₁ = nString <;> by_cases b2 : n₂ = nString
       · exact b1.trans b2.symm
       · simp [b2] at h2
       · simp [b1] at h1
       · simp [b1] at h1)⟩

private theorem mono23 : RawStepMono S2 S3 (· = nSorry) :=
  ⟨(fun n d h => by
     simp only [S3, mkWorld, decl3]
     by_cases hn : n = nSorry
     · subst hn; simp [S2, mkWorld, decl2, decl1, nSorry, nStrOfList, nString] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n d h => by
     simp only [S3, mkWorld, decl3] at h
     by_cases hn : n = nSorry
     · exact .inr hn
     · simp only [ite_eq_right hn] at h; exact .inl h),
   (fun n hn => by subst hn; simp [S2, mkWorld, decl2, decl1, resOcc2, resOcc1, nSorry, nStrOfList, nString]),
   (fun _ _ h => h), (fun _ _ h => h), (fun _ _ => Iff.rfl), (fun _ _ h => h), wLevel_eval,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   (fun _ _ h => h), (fun sp n h2 h1 => by
     change gen2.resolve sp = some n at h2; change gen2.resolve sp = none at h1; rw [h1] at h2; cases h2),
   (fun _ _ _ => ⟨rfl, Iff.rfl⟩),
   (fun n o h => by
     simp only [S3, resOcc3]
     by_cases hn : n = nSorry
     · subst hn; simp [S2, resOcc2, resOcc1, nSorry, nStrOfList, nString] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n hne => by simp [S2, S3, resOcc3, hne]),
   (fun n hn m o hm hEq => by
     subst hn; simp [S3, resOcc3] at hEq; subst hEq
     simp only [S2, resOcc2, resOcc1] at hm
     by_cases m1 : m = nStrOfList
     · simp [m1, occStrOfList, occSorry] at hm
     · simp only [ite_eq_right m1] at hm
       by_cases m2 : m = nString
       · simp [m2, occString, occSorry] at hm
       · simp [m2] at hm),
   (fun n₁ n₂ o h1 h2 => by
     simp only [S3, resOcc3] at h1 h2
     by_cases a1 : n₁ = nSorry <;> by_cases a2 : n₂ = nSorry
     · exact a1.trans a2.symm
     · simp only [a1, ↓reduceIte, Option.some.injEq] at h1; subst h1
       simp only [ite_eq_right a2] at h2
       simp only [resOcc2, resOcc1] at h2
       by_cases b : n₂ = nStrOfList
       · simp [b, occStrOfList, occSorry] at h2
       · simp only [ite_eq_right b] at h2
         by_cases c : n₂ = nString
         · simp [c, occString, occSorry] at h2
         · simp [c] at h2
     · simp only [a2, ↓reduceIte, Option.some.injEq] at h2; subst h2
       simp only [ite_eq_right a1] at h1
       simp only [resOcc2, resOcc1] at h1
       by_cases b : n₁ = nStrOfList
       · simp [b, occStrOfList, occSorry] at h1
       · simp only [ite_eq_right b] at h1
         by_cases c : n₁ = nString
         · simp [c, occString, occSorry] at h1
         · simp [c] at h1
     · simp only [ite_eq_right a1] at h1; simp only [ite_eq_right a2] at h2
       exact mono12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 n₁ n₂ o h1 h2)⟩

private theorem infer_const_str (W : World) (Δ : Ctx) (σ : CEnv)
    (hNode : ∀ e, W.node e = wNodes e.val) (hLvl : ∀ l, W.level l = wLevel l)
    (hDecl : W.decl nString = some dString) :
    Derives W Δ (.infer .full σ eString (.sort Lvl.zero)) :=
  .inferConst (ls := List.nil) (hNode eString) (by simp [World.args, UniverseArgs.toList]) hDecl rfl
    (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩)
    (.constType (σ₀ := CEnv.empty) hDecl rfl ⟨rfl, by funext φ x; rfl⟩
      (.sort (hNode eProp) (hLvl lZero) rfl))

private def tr0 : RawOpTrace S0 S0n :=
  RawOpTrace.snocFlagged (.nil S0) (fun _ => False) (fun _ _ h => h.elim) (fun _ => rfl)
    mono00n ⟨rfl, rfl, rfl⟩

private theorem inv_denotes_sort0_str {L : LogicalWorld} {hps : (List.nil : List U32).Nodup}
    {e : U32} {t : Expr L.ζ 0 0}
    (hnd : L.nodes e.val = some (.«Sort» lZero))
    (hsl : L.srcLevels lZero.val = some .Zero)
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels List.nil hps .nil (fun _ => none) e t) :
    t = .sort .zero := by
  cases h with
  | sort h1 hu =>
    rw [hnd] at h1; cases h1
    obtain ⟨lv, hlv, rfl⟩ := hu
    cases hlv with
    | zero _ => rfl
    | param hs _ | succ hs _ | max hs _ _ | imax hs _ _ => rw [hsl] at hs; cases hs
  | bound _ h1 | free h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _ | lam h1 _ _
  | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ _ => rw [hnd] at h1; cases h1

private def tr1 : RawOpTrace S0 S1 :=
  RawOpTrace.snocInductive tr0 False.sig strRows
    (by decide) (by simp [strRows]) (by simp [strRows]) (by simp [strRows])
    (fun r hr => by
      simp only [strRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ⟨⟨rfl, rfl⟩, List.nodup_nil, by simp [S1, mkWorld, decl1], by simp [S1, resOcc1]⟩)
    (fun r hr _ _ hrc => by simp only [strRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; cases hrc)
    (fun r hr _ _ hk => by simp only [strRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; cases hk)
    (fun r hr => by simp only [strRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; simp [S1, gen1])
    (fun _ _ _ _ hauth => hauth.elim)
    (by have hP : (fun n => ∃ r ∈ strRows, r.1 = n) = (fun n => n = nString) := by funext n; simp [strRows, eq_comm]
        rw [hP]; exact mono01)
    none ⟨rfl, rfl, fun _ _ => by simp [S1, S0n]⟩
    (fun r hr _ => by
      simp only [strRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ⟨emptyCtx List.nil, .sort Lvl.zero.succ, Lvl.zero.succ, (fun _ => rfl), rfl, rfl,
        Derives.inferSort (W := S0n.W) (e := eProp) (j := lZero) (u := Lvl.zero) rfl rfl
          (fun _ => ⟨fun _ _ _ => rfl, fun _ => .zero rfl⟩),
        .whnfRefl⟩)
    List.nil
    (fun _ W₂_cur L₀ _ _ hndL hslL _ _ _ _ _ =>
      ⟨Metalean.False.block, decStr, Metalean.False.wf L₀.E,
       propProjMotiveOKMapStable_of_not_single_unindexed Metalean.False.block (fun _ c _ _ => Fin.elim0 c),
       (fun _ _ h => by cases h),
       fun hRoleInj hBlock => by
         refine ⟨fun r hr s hrl lv ty₀ hden₀ _ => ?_, fun r hr hnot => ?_,
           (fun _ _ h => by simp [S1, gen1] at h),
           (fun _ _ h => by simp [S1, gen1] at h),
           (fun _ _ h => by simp [S1, gen1] at h),
           (fun _ _ h => by simp [S1, gen1] at h)⟩
         · simp only [strRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
           have hs : s = ⟨0, by decide⟩ := by cases hrl; rfl
           subst hs
           have htyEq : ty₀ = .sort .zero :=
             inv_denotes_sort0_str (by rw [hndL]; rfl) (by rw [hslL]; rfl) hden₀
           subst htyEq
           let B₁ := extendBindingSnocInd L₀.B Metalean.False.block decStr gen1 W₂_cur strRows hRoleInj
           let E₁ := L₀.E.snoc (.inductive Metalean.False.block)
           have hDen : ∀ {ℓ : Nat}, denoteCoord E₁ B₁ (.ind .here ⟨0, by decide⟩) (List.nil : List (Level ℓ)) =
               some (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0) := by
             intro ℓ; dsimp only [denoteCoord]
             have hlf : listToFinFun (List.nil : List (Level ℓ)) 0 = some Fin.elim0 := by
               unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
               congr 1; funext i; exact Fin.elim0 i
             rw [hlf, Option.map_some]; congr 1
             dsimp [indHeadSpec, HeadSpec.term]
             have hcz : ∀ {Δ : Metalean.Ctx _ ℓ 0 0} (e : Expr (L₀.ζ.snoc (.inductive False.sig)) ℓ 0),
                 Ctx.lam e Δ = e := fun {Δ} _ => by cases Δ; rfl
             rw [hcz]; congr 1 <;> (funext i; exact Fin.elim0 i)
           have hTy : ∀ {ℓ : Nat}, E₁[.nil] ⊢
               (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 : Expr _ ℓ 0) : .sort .zero :=
             fun {ℓ} => DefeqR.indDF (K := .all) (hK := trivial) (E := E₁) (Γ := .nil) (η := .here)
               (s := ⟨0, by decide⟩) (ls := Fin.elim0) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0)
               (is₁ := Fin.elim0) (is₂ := Fin.elim0) (fun p => p.elim0) (fun i => i.elim0)
           refine ⟨(fun ls hlen => by
               cases ls with
               | nil => exact ⟨_, hDen, by simpa [Expr.map] using hTy (ℓ := _)⟩
               | cons _ _ => cases hlen),
             (fun _ _ _ _ _ _ _ _ _ hk => by
               cases hk
               exact ⟨rfl, rfl, rfl, ⟨rfl, fun j hj => by simp [vec0] at hj⟩,
                 (fun _ => ⟨rfl, fun _ c => Fin.elim0 c⟩),
                 (fun c => Fin.elim0 c), (fun hne => (hne rfl).elim),
                 ⟨Lvl.zero, rfl, .zero rfl, .zero⟩⟩),
             (fun _ _ _ hk => by cases hk),
             (fun _ _ _ _ _ _ _ hk => by cases hk),
             (fun _ hk => by cases hk)⟩
         · simp only [strRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
           exact (hnot ⟨0, by decide⟩ rfl).elim⟩)

private def tr2 : RawOpTrace S0 S2 :=
  RawOpTrace.snocDef tr1 nStrOfList dStrOfList occStrOfList eStrOfListVal (.Regular 0#u32)
    List.nodup_nil ⟨rfl, rfl⟩ rfl
    (by simp [S2, mkWorld, decl2]) (by simp [S2, resOcc2])
    mono12 ⟨rfl, rfl, rfl⟩
    ⟨by simp [S2, gen2], by simp [S2, gen2], by simp [S2, gen2],
     by simp [S2, gen2], by simp [S2, gen2], by simp [S2, gen2]⟩
    (emptyCtx List.nil) (fun _ => rfl) rfl rfl
    (.sort (Lvl.zero.imax Lvl.zero)) Lvl.zero
    (by
      let vStr : CVal := .neutral (.const nString List.nil .Inductive) List.nil
      have hEvStr : Derives S1.W (emptyCtx List.nil) (.eval CEnv.empty eString vStr) :=
        .const (ls := List.nil) rfl (by simp [World.args, UniverseArgs.toList])
          (.inl (by simp [World.cls, S1, mkWorld, decl1, classOf, dString])) rfl
      exact .inferPi (W := S1.W) rfl
        (infer_const_str S1.W (emptyCtx List.nil) CEnv.empty (fun _ => rfl) (fun _ => rfl) (by simp [S1, mkWorld, decl1]))
        .whnfRefl hEvStr
        (CEnv.Below.mk fun _ h => nomatch h)
        (.neutral .const fun _ h => nomatch h)
        (infer_const_str S1.W (emptyCtx List.nil) (CEnv.empty.push (.rigidVar 0 vStr))
          (fun _ => rfl) (fun _ => rfl) (by simp [S1, mkWorld, decl1]))
        .whnfRefl)
    (by have h0 : Lvl.zero.imax Lvl.zero = Lvl.zero := by funext φ; rfl
        rw [h0]; exact .whnfRefl)
    (by
      let vStr : CVal := .neutral (.const nString List.nil .Inductive) List.nil
      have hEvStr : Derives S1.W (emptyCtx List.nil) (.eval CEnv.empty eString vStr) :=
        .const (ls := List.nil) rfl (by simp [World.args, UniverseArgs.toList])
          (.inl (by simp [World.cls, S1, mkWorld, decl1, classOf, dString])) rfl
      let σ₁ := CEnv.empty.push (.rigidVar 0 vStr)
      have hEvStr1 : Derives S1.W (emptyCtx List.nil) (.eval σ₁ eString vStr) :=
        .const (ls := List.nil) rfl (by simp [World.args, UniverseArgs.toList])
          (.inl (by simp [World.cls, S1, mkWorld, decl1, classOf, dString])) rfl
      exact .checkValueLamSame (W := S1.W) rfl rfl hEvStr
        (CEnv.Below.mk fun _ h => nomatch h)
        (.neutral .const fun _ h => nomatch h)
        (.checkValueBase (dir := true)
          (.inferBound rfl (by rfl) (.vNeutral .headRigid .spineNil))
          hEvStr1 (fun _ => .convRefl) (fun h => by cases h)))
    -- Non-vacuous `hStrOfList` witness (actually fires since `S2.g.resolve `String.ofList = some nStrOfList`!):
    (fun _ => ⟨nString, dString, eString, eString, none,
      by simp [S1, mkWorld, decl1], ⟨rfl, rfl⟩, rfl, rfl, by simp [S2, gen2],
      rfl, rfl, by simp [UniverseArgs.toList]⟩)
    (fun hauth => hauth.elim)

def strTrace : RawOpTrace S0 S3 :=
  RawOpTrace.snocAxiom tr2 nSorry dSorry occSorry (List.nodup_singleton pU) ⟨rfl, rfl⟩ rfl
    (by simp [S3, mkWorld, decl3]) (by simp [S3, resOcc3])
    mono23 ⟨rfl, rfl, rfl⟩
    ⟨by simp [S3, gen2], by simp [S3, gen2], by simp [S3, gen2],
     by simp [S3, gen2], by simp [S3, gen2], by simp [S3, gen2],
     by simp [S3, gen2, nStrOfList, nSorry]⟩
    (emptyCtx [pU]) (fun _ => rfl) rfl rfl
    (.sort ((Lvl.param pU).succ.imax (Lvl.param pU)))
    ((Lvl.param pU).succ.imax (Lvl.param pU))
    (.inferPi (W := S2.W) (k := 0) rfl
      (.inferSort rfl rfl (fun _ => ⟨fun _ _ h => h pU (List.mem_singleton.mpr rfl),
        fun _ => .param rfl (by simp [emptyCtx])⟩))
      .whnfRefl
      (.sort rfl rfl rfl)
      (CEnv.Below.mk (k := 0) fun _ h => nomatch h) (CVal.Below.sort (k := 0))
      (.inferBound rfl (by rfl) (.vNeutral .headRigid .spineNil)) .whnfRefl)
    .whnfRefl

private theorem cleanTerm_eProp (W : World) (S_drop : U32 → Bool) (hNode : W.node eProp = some (.«Sort» lZero)) :
    CleanTerm W S_drop (fun _ => False) eProp :=
  ⟨(fun _ h => by cases h <;> simp [hNode] at *),
   (fun _ h => by cases h <;> simp [hNode] at *),
   (fun h => by cases h <;> simp [hNode] at *)⟩

private theorem cleanTerm_eString (W : World) (S_drop : U32 → Bool)
    (hNode : W.node eString = some (.Const nString none)) (hKeep : S_drop nString = false) :
    CleanTerm W S_drop (fun _ => False) eString :=
  ⟨(fun _ h => by cases h with | const hc => rw [hNode] at hc; cases hc; exact hKeep | _ => simp [hNode] at *),
   (fun _ h => by cases h <;> simp [hNode] at *),
   (fun h => by cases h <;> simp [hNode] at *)⟩

private theorem cleanTerm_eStrOfListTy (W : World) (S_drop : U32 → Bool)
    (hPi : W.node eStrOfListTy = some (.Pi eString eString))
    (hStr : W.node eString = some (.Const nString none)) (hKeep : S_drop nString = false) :
    CleanTerm W S_drop (fun _ => False) eStrOfListTy :=
  have hS := cleanTerm_eString W S_drop hStr hKeep
  ⟨(fun m h => by cases h with
    | piDom hp h' => rw [hPi] at hp; cases hp; exact hS.1 m h'
    | piBody hp h' => rw [hPi] at hp; cases hp; exact hS.1 m h'
    | _ => simp [hPi] at *),
   (fun k h => by cases h with
    | piDom hp h' => rw [hPi] at hp; cases hp; exact hS.2.1 k h'
    | piBody hp h' => rw [hPi] at hp; cases hp; exact hS.2.1 k h'
    | _ => simp [hPi] at *),
   (fun h => by cases h with
    | piDom hp h' => rw [hPi] at hp; cases hp; exact hS.2.2 h'
    | piBody hp h' => rw [hPi] at hp; cases hp; exact hS.2.2 h'
    | _ => simp [hPi] at *)⟩

private theorem cleanTerm_eStrOfListVal (W : World) (S_drop : U32 → Bool)
    (hLam : W.node eStrOfListVal = some (.Lam eString eBound0))
    (hStr : W.node eString = some (.Const nString none))
    (hB0 : W.node eBound0 = some (.Bound 0#u32)) (hKeep : S_drop nString = false) :
    CleanTerm W S_drop (fun _ => False) eStrOfListVal :=
  have hS := cleanTerm_eString W S_drop hStr hKeep
  have hB : CleanTerm W S_drop (fun _ => False) eBound0 :=
    ⟨(fun _ h => by cases h <;> simp [hB0] at *),
     (fun _ h => by cases h <;> simp [hB0] at *),
     (fun h => by cases h <;> simp [hB0] at *)⟩
  ⟨(fun m h => by cases h with
    | lamDom hl h' => rw [hLam] at hl; cases hl; exact hS.1 m h'
    | lamBody hl h' => rw [hLam] at hl; cases hl; exact hB.1 m h'
    | _ => simp [hLam] at *),
   (fun k h => by cases h with
    | lamDom hl h' => rw [hLam] at hl; cases hl; exact hS.2.1 k h'
    | lamBody hl h' => rw [hLam] at hl; cases hl; exact hB.2.1 k h'
    | _ => simp [hLam] at *),
   (fun h => by cases h with
    | lamDom hl h' => rw [hLam] at hl; cases hl; exact hS.2.2 h'
    | lamBody hl h' => rw [hLam] at hl; cases hl; exact hB.2.2 h'
    | _ => simp [hLam] at *)⟩

private theorem stateClosed_S0 : StatePreErasureClosed S0 strKeep := fun _ _ h => by cases h
private theorem stateClosed_S0n : StatePreErasureClosed S0n strKeep := fun _ _ h => by cases h

private theorem stateClosed_S1 : StatePreErasureClosed S1 strKeep := by
  intro n d hd hdrop
  simp only [S1, mkWorld, decl1] at hd
  by_cases hn : n = nString
  · subst hn; simp at hd; subst hd
    have hP := cleanTerm_eProp S1.W (dropOfKeep S1.resOcc strKeep) rfl
    refine ⟨fun m hedge => ?_, hP.1, hP.2.1, hP.2.2,
      (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
    have hdS1 : S1.W.decl nString = some dString := by simp [S1, mkWorld, decl1]
    cases hedge with
    | ty h1 h2 => rw [hdS1] at h1; cases h1; exact hP.1 m h2
    | indCtor h1 h2 h3 => rw [hdS1] at h1; cases h1; cases h2; simp [vec0] at h3
    | indAll h1 h2 h3 =>
      rw [hdS1] at h1; cases h1; cases h2
      simp [vec1] at h3; subst h3; exact hdrop
    | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | ctorInduct h1 h2 | recInduct h1 h2 =>
      rw [hdS1] at h1; cases h1; cases h2
  · simp [hn] at hd

private theorem stateClosed_S2 : StatePreErasureClosed S2 strKeep := by
  intro n d hd hdrop
  have hKeepS : dropOfKeep S2.resOcc strKeep nString = false := by
    simp [dropOfKeep, KeepName, S2, resOcc2, resOcc1, strKeep, nString, nStrOfList]
  simp only [S2, mkWorld, decl2, decl1] at hd
  by_cases ho : n = nStrOfList
  · subst ho; simp at hd; subst hd
    have hT := cleanTerm_eStrOfListTy S2.W (dropOfKeep S2.resOcc strKeep) rfl rfl hKeepS
    have hV := cleanTerm_eStrOfListVal S2.W (dropOfKeep S2.resOcc strKeep) rfl rfl rfl hKeepS
    have hdO2 : S2.W.decl nStrOfList = some dStrOfList := by simp [S2, mkWorld, decl2]
    refine ⟨fun m hedge => ?_, hT.1, hT.2.1, hT.2.2,
      (fun val hints hk => by cases hk; exact ⟨hV.1, hV.2.1, hV.2.2⟩),
      (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
    cases hedge with
    | ty h1 h2 => rw [hdO2] at h1; cases h1; exact hT.1 m h2
    | defVal h1 _ h2 h3 => rw [hdO2] at h1; cases h1; cases h2; exact hV.1 m h3
    | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | ctorInduct h1 h2 | recInduct h1 h2 | indCtor h1 h2 _ | indAll h1 h2 _ =>
      rw [hdO2] at h1; cases h1; cases h2
  · simp only [ite_eq_right ho] at hd
    by_cases hs : n = nString
    · subst hs; simp at hd; subst hd
      have hP := cleanTerm_eProp S2.W (dropOfKeep S2.resOcc strKeep) rfl
      have hdS2 : S2.W.decl nString = some dString := by simp [S2, mkWorld, decl2, decl1, nString, nStrOfList]
      refine ⟨fun m hedge => ?_, hP.1, hP.2.1, hP.2.2,
        (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
      cases hedge with
      | ty h1 h2 => rw [hdS2] at h1; cases h1; exact hP.1 m h2
      | indCtor h1 h2 h3 => rw [hdS2] at h1; cases h1; cases h2; simp [vec0] at h3
      | indAll h1 h2 h3 =>
        rw [hdS2] at h1; cases h1; cases h2
        simp [vec1] at h3; subst h3; exact hKeepS
      | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | ctorInduct h1 h2 | recInduct h1 h2 =>
        rw [hdS2] at h1; cases h1; cases h2
    · simp [hs] at hd

theorem str_preErasureClosed : PreErasureClosed strTrace strKeep := by
  refine ⟨⟨⟨stateClosed_S0, stateClosed_S0n, stateClosed_S1,
    (fun r₁ hr₁ r₂ hr₂ => by
      simp only [strRows, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
      subst hr₁; subst hr₂; rfl),
    (fun r₀ hr₀ _ =>
      ⟨(fun r hr _ => by
        simp only [strRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        exact ⟨cleanTerm_eProp _ _ rfl,
          .inl ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
                (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩),
       (fun _ hc => by cases hc)⟩)⟩,
    stateClosed_S1, stateClosed_S2,
    (fun _ => by
      have hKeepS1 : dropOfKeep S1.resOcc strKeep nString = false := by
        simp [dropOfKeep, KeepName, S1, resOcc1, strKeep]
      exact ⟨cleanTerm_eStrOfListTy _ _ rfl rfl hKeepS1,
       cleanTerm_eStrOfListVal _ _ rfl rfl rfl hKeepS1,
       (fun hauth => hauth.elim),
       .inl ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
             (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩)⟩,
    stateClosed_S2,
    (fun hk => by simp [strKeep, occSorry, occString, occStrOfList] at hk)⟩

/-- **Non-vacuous `String.ofList` witness:** exercises `snocDef.hStrOfList` non-trivially
(`S2.g.resolve `String.ofList = some nStrOfList`, `S2.g.resolve `String = some nString`) while
dropping `sorryAx`, proving `WorldAgreesC.reservedBuiltins.string_of_list_ok` in BOTH `R.E'` and
`R.E`, together with model existence and consistency of `R.E'`. -/
theorem stringOfList_footprint_witness :
    let R := footprint_structural_restriction strTrace strKeep strSeed' str_preErasureClosed
    strKeep occSorry = false ∧
    R.B'.resolve nSorry = none ∧
    R.B'.resolve nStrOfList = some occStrOfList ∧
    (∃ (ofL' strT' A' : Expr R.ζ' 0 0),
      litC R.E' R.B' `String.ofList List.nil = some ofL' ∧
      litC R.E' R.B' `String List.nil = some strT' ∧
      (R.E'[.nil] ⊢ ofL' : .forallE A' strT'.wk)) ∧
    (∃ (ofL strT A : Expr R.ζ 0 0),
      litC R.E R.B `String.ofList List.nil = some ofL ∧
      litC R.E R.B `String List.nil = some strT ∧
      (R.E[.nil] ⊢ ofL : .forallE A strT.wk)) ∧
    (∃ (_m' : Env.Model.{0} R.E'),
      R.E'.Con ∧ ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) := by
  intro R
  have hDropSorry : strKeep occSorry = false := by decide
  have hKeepStr : strKeep occString = true := by decide
  have hKeepOfL : strKeep occStrOfList = true := by decide
  have hResSorryNone : R.B'.resolve nSorry = none := by
    cases h : R.B'.resolve nSorry with
    | none => rfl
    | some o =>
      have ⟨hF, hK⟩ := (R.hResKeep nSorry o).mp h
      have hro := ((R.hResOcc nSorry o).mp hF).1
      simp [S3, resOcc3] at hro; subst hro; rw [hDropSorry] at hK; cases hK
  have hResStrFull : R.B.resolve nString = some occString :=
    (R.hResOcc nString occString).mpr
      ⟨by simp [S3, resOcc3, resOcc2, resOcc1, nString, nStrOfList, nSorry],
       dString, by simp [S3, mkWorld, decl3, decl2, decl1, nString, nStrOfList, nSorry], ⟨rfl, rfl⟩⟩
  have hResStr' : R.B'.resolve nString = some occString := (R.hResKeep nString occString).mpr ⟨hResStrFull, hKeepStr⟩
  have hResOfLFull : R.B.resolve nStrOfList = some occStrOfList :=
    (R.hResOcc nStrOfList occStrOfList).mpr
      ⟨by simp [S3, resOcc3, resOcc2, nStrOfList, nSorry],
       dStrOfList, by simp [S3, mkWorld, decl3, decl2, nStrOfList, nSorry], ⟨rfl, rfl⟩⟩
  have hResOfL' : R.B'.resolve nStrOfList = some occStrOfList :=
    (R.hResKeep nStrOfList occStrOfList).mpr ⟨hResOfLFull, hKeepOfL⟩
  have hDeclOfL' : (maskWorld S3.W (dropOfKeep S3.resOcc strKeep)).decl nStrOfList = some dStrOfList := by
    simp [maskWorld, dropOfKeep, KeepName, S3, resOcc3, resOcc2, strKeep, mkWorld, decl3, decl2, nStrOfList, nSorry]
  have hDeclStr' : (maskWorld S3.W (dropOfKeep S3.resOcc strKeep)).decl nString = some dString := by
    simp [maskWorld, dropOfKeep, KeepName, S3, resOcc3, resOcc2, resOcc1, strKeep, mkWorld, decl3, decl2, decl1, nString, nStrOfList, nSorry]
  obtain ⟨rcO', _, _, _, hcoO', _, _, _, hdenO', _⟩ := R.hAgrees'.declSound nStrOfList dStrOfList occStrOfList hDeclOfL' hResOfL'
  have hcoO'1 : R.B'.coord occStrOfList = some rcO' := hcoO'
  obtain ⟨ofL', hdenOfL', _⟩ := hdenO' (ℓ := 0) List.nil rfl
  have hSupOfL' : R.B'.support `String.ofList = some occStrOfList := by
    rw [R.hSupportEq']
    change supportOf gen2 (maskWorld S3.W (dropOfKeep S3.resOcc strKeep)) R.B'.resolve `String.ofList = some occStrOfList
    have hneq : (`String.ofList == `String) = false := by decide
    simp only [supportOf, gen2, hneq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      hDeclOfL', dStrOfList, and_self, hResOfL']
  have hLitOfL' : litC R.E' R.B' `String.ofList List.nil = some ofL' := by
    simp only [litC, Bind.bind, hSupOfL', hcoO'1, Option.bind_some]
    exact hdenOfL'
  obtain ⟨strT', A', hLitStr', hTyOfL'⟩ := R.hAgrees'.reservedBuiltins.2.2.2.2 ofL' hLitOfL'
  have hLitOfLFull : litC R.E R.B `String.ofList List.nil = some (ofL'.mapHead R.ι.toHeadRen) :=
    litC_mapHead R.hSub.toEnvMap R.hBMap hLitOfL'
  obtain ⟨strT, A, hLitStrFull, hTyOfLFull⟩ := R.hAgrees.reservedBuiltins.2.2.2.2 _ hLitOfLFull
  -- Discharge `PreModeledOn R.pre'` cleanly via `preModeledOn_of_entriesCovered`:
  obtain ⟨rcS', _, _, _, hcoS', _, _, _, _, _, hIndS', _, _, _⟩ := R.hAgrees'.declSound nString dString occString hDeclStr' hResStr'
  obtain ⟨ιS, ηS', sS', _, hrcS', _, hnpS, hniS, hnsS, ⟨hctS, _⟩, hrecS, _, _, ⟨_, hnlS, _, _⟩⟩ :=
    hIndS' 0#usize 0#usize vec0 false false 0#usize (vec1 nString) lZero 0#u32 rfl
  subst hrcS'
  have hιS : ιS = False.sig := by
    cases ιS with
    | mk nl np ns nn ni nc cts ani anc acts =>
      dsimp only at hnlS hnpS hnsS hrecS hniS hctS
      have hns1 : ns = 1 := by simpa [vec1] using hnsS.symm
      have hnn0 : nn = 0 := (hrecS rfl).1
      subst hnlS; cases hnpS; subst hns1; subst hnn0
      have hni' : ni = fun _ => 0 := funext fun s => by
        have hs : s = sS' := Fin.ext (by have h1 := s.isLt; have h2 := sS'.isLt; dsimp only at h1 h2; omega)
        subst hs; exact hniS.symm
      have hnc' : nc = fun _ => 0 := funext fun s => by
        have hs : s = sS' := Fin.ext (by have h1 := s.isLt; have h2 := sS'.isLt; dsimp only at h1 h2; omega)
        subst hs; simpa [vec0] using hctS.symm
      have h1 : ani = Fin.elim0 := funext fun a => Fin.elim0 a
      have h2 : anc = Fin.elim0 := funext fun a => Fin.elim0 a
      subst hni'; subst hnc'; subst h1; subst h2
      dsimp [False.sig]; congr 1
      · funext s c; exact Fin.elim0 c
      · funext a; exact Fin.elim0 a
  subst hιS
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hInstO, _⟩ :=
    R.hPreBody nStrOfList dStrOfList eStrOfListVal (.inl ⟨rfl, rfl, rfl⟩) occStrOfList hResOfLFull hKeepOfL
  have hSupp' : PreModeledOn R.pre' :=
    preModeledOn_of_entriesCovered R fun {sig} η' n occ rc' hres hk hco hidx {ζ₁} {E₁} e q _ => by
      have hro := ((R.hResOcc n occ).mp ((R.hResKeep n occ).mp hres).1).1
      simp only [S3, resOcc3, resOcc2, resOcc1] at hro
      by_cases hS : n = nSorry
      · subst hS; simp at hro; subst hro; rw [hDropSorry] at hk; cases hk
      · simp only [ite_eq_right hS] at hro
        by_cases hO : n = nStrOfList
        · subst hO; simp at hro; subst hro
          rcases hInstO with ⟨_, ηO', hcoO'2, _⟩ | ⟨_, ηO', hcoO'2, _⟩
          · rw [hcoO'2] at hco; cases hco
            have hsig : sig = .const .opaque 0 := (head_position_inj hidx).1.symm
            subst hsig; cases e; trivial
          · rw [hcoO'2] at hco; cases hco
            have hsig : sig = .const .def 0 := (head_position_inj hidx).1.symm
            subst hsig; cases e; trivial
        · simp only [ite_eq_right hO] at hro
          by_cases hSt : n = nString
          · subst hSt; simp at hro; subst hro
            rw [hcoS'] at hco; cases hco
            have hsig : sig = .inductive False.sig := (head_position_inj hidx).1.symm
            subst hsig
            cases e with
            | «inductive» I => exact Or.inl ⟨rfl, fun _ c => Fin.elim0 c, fun _ c => Fin.elim0 c⟩
          · simp [hSt] at hro
  obtain ⟨m', hCon', hNoFalse', _, _, _⟩ :=
    footprint_relative_soundness_and_consistency strTrace strKeep strSeed' str_preErasureClosed punitModel hSupp'
  exact ⟨hDropSorry, hResSorryNone, hResOfL', ⟨ofL', strT', A', hLitOfL', hLitStr', hTyOfL'⟩,
    ⟨ofL'.mapHead R.ι.toHeadRen, strT, A, hLitOfLFull, hLitStrFull, hTyOfLFull⟩, ⟨m', hCon', hNoFalse'⟩⟩

end StringOfListWitness

/-! ### 4. Concrete Non-Vacuous 4-Role `Eq + Quot + Quot.mk + Quot.lift + Quot.ind` Witness (`QuotWitness`) -/

namespace QuotWitness

private theorem usize_max_ge_2 : 2 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h]
  · rw [U32.max_eq]; decide
  · rw [U64.max_eq]; decide

private def vec1 {α : Type} (x : α) : alloc.vec.Vec α :=
  alloc.vec.Vec.from [x] (by have := usize_max_ge_2; simp; omega)

def lZero : U32 := 0#u32
def lParamU : U32 := 1#u32
def lParamV : U32 := 2#u32
def pU : U32 := 10#u32
def pV : U32 := 11#u32

def nEq : U32 := 1#u32
def nEqRefl : U32 := 2#u32
def nQuot : U32 := 3#u32
def nQuotMk : U32 := 4#u32
def nQuotLift : U32 := 5#u32
def nQuotInd : U32 := 6#u32
def nSorry : U32 := 7#u32

-- `Eq` and `Eq.refl` share one inductive journal event (`eventIdx = 0`)
def occEq : Occurrence := ⟨0, 0, 0⟩
def occEqRefl : Occurrence := ⟨0, 0, 1⟩
def occQuot : Occurrence := ⟨0, 1, 0⟩
def occQuotMk : Occurrence := ⟨0, 2, 0⟩
def occQuotLift : Occurrence := ⟨0, 3, 0⟩
def occQuotInd : Occurrence := ⟨0, 4, 0⟩
def occSorry : Occurrence := ⟨0, 5, 0⟩

-- Nodes:
def eProp : U32 := 0#u32          -- Sort 0
def eSortU : U32 := 1#u32         -- Sort u
def eB0 : U32 := 2#u32            -- #0
def eB1 : U32 := 3#u32            -- #1
def eB2 : U32 := 4#u32            -- #2
def eEqPi2 : U32 := 5#u32         -- #1 → Prop  (under α : Sort u, a : #0)
def eEqPi1 : U32 := 6#u32         -- #0 → (#1 → Prop)
def eEqTy : U32 := 7#u32          -- (α : Sort u) → (a : #0) → (b : #1) → Prop
def eEqConst : U32 := 8#u32       -- Eq.{u}
def eEqA : U32 := 9#u32           -- Eq.{u} #1
def eEqAA : U32 := 10#u32         -- Eq.{u} #1 #0
def eEqAAA : U32 := 11#u32        -- Eq.{u} #1 #0 #0
def eEqReflPi1 : U32 := 12#u32    -- (a : #0) → Eq.{u} #1 #0 #0
def eEqReflTy : U32 := 13#u32     -- (α : Sort u) → (a : #0) → Eq.{u} #1 #0 #0
def eRelPi : U32 := 14#u32        -- #0 → (#1 → Prop)
def eQuotPi1 : U32 := 15#u32      -- (r : #0 → #1 → Prop) → Sort u
def eQuotTy : U32 := 16#u32       -- (α : Sort u) → (r : #0 → #1 → Prop) → Sort u
def eQuotConst : U32 := 17#u32    -- Quot.{u}
def eQuotA : U32 := 18#u32        -- Quot.{u} #2
def eQuotAR : U32 := 19#u32       -- Quot.{u} #2 #1
def eQuotMkPi2 : U32 := 20#u32    -- (a : #1) → Quot.{u} #2 #1
def eQuotMkPi1 : U32 := 21#u32    -- (r : #0 → #1 → Prop) → (a : #1) → Quot.{u} #2 #1
def eQuotMkTy : U32 := 22#u32     -- (α : Sort u) → (r : #0 → #1 → Prop) → (a : #1) → Quot.{u} #2 #1
def eSorryTy : U32 := 23#u32      -- (α : Sort u) → #0
-- `Quot.lift.{u, v}` nodes (`24..46`):
def eSortV : U32 := 24#u32        -- Sort v
def eB3 : U32 := 25#u32           -- #3
def eB4 : U32 := 26#u32           -- #4
def eLiftF : U32 := 27#u32        -- #2 → #1   (`α → β` under `[α, r, β]`)
def eEqV : U32 := 28#u32          -- Eq.{v}
def eEqVβ : U32 := 29#u32         -- Eq.{v} #4
def eFA : U32 := 30#u32           -- #3 #2     (`f a` under `[α, r, β, f, a, b, h]`)
def eFB : U32 := 31#u32           -- #3 #1     (`f b` under `[α, r, β, f, a, b, h]`)
def eEqVβFA : U32 := 32#u32       -- Eq.{v} #4 (#3 #2)
def eEqVβFAFB : U32 := 33#u32     -- Eq.{v} #4 (#3 #2) (#3 #1)
def eRA : U32 := 34#u32           -- #4 #1     (`r a` under `[α, r, β, f, a, b]`)
def eRAB : U32 := 35#u32          -- #4 #1 #0  (`r a b` under `[α, r, β, f, a, b]`)
def eCompatPi3 : U32 := 36#u32    -- r a b → Eq.{v} β (f a) (f b)
def eCompatPi2 : U32 := 37#u32    -- (b : #4) → r a b → Eq.{v} β (f a) (f b)
def eCompatPi1 : U32 := 38#u32    -- (a : #3) → (b : #4) → r a b → Eq.{v} β (f a) (f b)
def eLiftQuotA : U32 := 39#u32    -- Quot.{u} #4
def eLiftQuotAR : U32 := 40#u32   -- Quot.{u} #4 #3
def eLiftPi5 : U32 := 41#u32      -- (q : Quot.{u} #4 #3) → #3
def eLiftPi4 : U32 := 42#u32      -- compat → (q : Quot.{u} α r) → β
def eLiftPi3 : U32 := 43#u32      -- (f : α → β) → compat → Quot.{u} α r → β
def eLiftPi2 : U32 := 44#u32      -- (β : Sort v) → ...
def eLiftPi1 : U32 := 45#u32      -- (r : α → α → Prop) → ...
def eQuotLiftTy : U32 := 46#u32   -- (α : Sort u) → ...
-- `Quot.ind.{u}` nodes (`47..63`):
def eIndQuotA2 : U32 := 47#u32    -- Quot.{u} #1
def eIndQuotAR2 : U32 := 48#u32   -- Quot.{u} #1 #0
def eIndMotive : U32 := 49#u32    -- (q : Quot.{u} #1 #0) → Prop
def eQuotMkConst : U32 := 50#u32  -- Quot.mk.{u}
def eMkA : U32 := 51#u32          -- Quot.mk.{u} #3
def eMkAR : U32 := 52#u32         -- Quot.mk.{u} #3 #2
def eMkARA : U32 := 53#u32        -- Quot.mk.{u} #3 #2 #0
def eBetaMk : U32 := 54#u32       -- #1 (Quot.mk.{u} #3 #2 #0)
def eIndMinor : U32 := 55#u32     -- (a : #2) → #1 (Quot.mk.{u} #3 #2 #0)
def eIndQuotA4 : U32 := 56#u32    -- Quot.{u} #3
def eIndQuotAR4 : U32 := 57#u32   -- Quot.{u} #3 #2
def eBetaQ : U32 := 58#u32        -- #2 #0
def eIndPi4 : U32 := 59#u32       -- (q : Quot.{u} #3 #2) → #2 #0
def eIndPi3 : U32 := 60#u32       -- (mk : ...) → (q : Quot.{u} α r) → β q
def eIndPi2 : U32 := 61#u32       -- (β : Quot.{u} α r → Prop) → ...
def eIndPi1 : U32 := 62#u32       -- (r : α → α → Prop) → ...
def eQuotIndTy : U32 := 63#u32    -- (α : Sort u) → ...

def wSrcLevels : Nat → Option level_ast.Univ
  | 0 => some .Zero
  | 1 => some (.Param pU)
  | 2 => some (.Param pV)
  | _ => none

def wLevel (l : U32) : Option Lvl :=
  if l = lZero then some Lvl.zero
  else if l = lParamU then some (Lvl.param pU)
  else if l = lParamV then some (Lvl.param pV)
  else none

def wNodes : Nat → Option expr_ast.Node
  | 0 => some (.«Sort» lZero)
  | 1 => some (.«Sort» lParamU)
  | 2 => some (.Bound 0#u32)
  | 3 => some (.Bound 1#u32)
  | 4 => some (.Bound 2#u32)
  | 5 => some (.Pi eB1 eProp)
  | 6 => some (.Pi eB0 eEqPi2)
  | 7 => some (.Pi eSortU eEqPi1)
  | 8 => some (.Const nEq (some (vec1 lParamU)))
  | 9 => some (.App eEqConst eB1)
  | 10 => some (.App eEqA eB0)
  | 11 => some (.App eEqAA eB0)
  | 12 => some (.Pi eB0 eEqAAA)
  | 13 => some (.Pi eSortU eEqReflPi1)
  | 14 => some (.Pi eB0 eEqPi2)
  | 15 => some (.Pi eRelPi eSortU)
  | 16 => some (.Pi eSortU eQuotPi1)
  | 17 => some (.Const nQuot (some (vec1 lParamU)))
  | 18 => some (.App eQuotConst eB2)
  | 19 => some (.App eQuotA eB1)
  | 20 => some (.Pi eB1 eQuotAR)
  | 21 => some (.Pi eRelPi eQuotMkPi2)
  | 22 => some (.Pi eSortU eQuotMkPi1)
  | 23 => some (.Pi eSortU eB0)
  | 24 => some (.«Sort» lParamV)
  | 25 => some (.Bound 3#u32)
  | 26 => some (.Bound 4#u32)
  | 27 => some (.Pi eB2 eB1)
  | 28 => some (.Const nEq (some (vec1 lParamV)))
  | 29 => some (.App eEqV eB4)
  | 30 => some (.App eB3 eB2)
  | 31 => some (.App eB3 eB1)
  | 32 => some (.App eEqVβ eFA)
  | 33 => some (.App eEqVβFA eFB)
  | 34 => some (.App eB4 eB1)
  | 35 => some (.App eRA eB0)
  | 36 => some (.Pi eRAB eEqVβFAFB)
  | 37 => some (.Pi eB4 eCompatPi3)
  | 38 => some (.Pi eB3 eCompatPi2)
  | 39 => some (.App eQuotConst eB4)
  | 40 => some (.App eLiftQuotA eB3)
  | 41 => some (.Pi eLiftQuotAR eB3)
  | 42 => some (.Pi eCompatPi1 eLiftPi5)
  | 43 => some (.Pi eLiftF eLiftPi4)
  | 44 => some (.Pi eSortV eLiftPi3)
  | 45 => some (.Pi eRelPi eLiftPi2)
  | 46 => some (.Pi eSortU eLiftPi1)
  | 47 => some (.App eQuotConst eB1)
  | 48 => some (.App eIndQuotA2 eB0)
  | 49 => some (.Pi eIndQuotAR2 eProp)
  | 50 => some (.Const nQuotMk (some (vec1 lParamU)))
  | 51 => some (.App eQuotMkConst eB3)
  | 52 => some (.App eMkA eB2)
  | 53 => some (.App eMkAR eB0)
  | 54 => some (.App eB1 eMkARA)
  | 55 => some (.Pi eB2 eBetaMk)
  | 56 => some (.App eQuotConst eB3)
  | 57 => some (.App eIndQuotA4 eB2)
  | 58 => some (.App eB2 eB0)
  | 59 => some (.Pi eIndQuotAR4 eBetaQ)
  | 60 => some (.Pi eIndMinor eIndPi4)
  | 61 => some (.Pi eIndMotive eIndPi3)
  | 62 => some (.Pi eRelPi eIndPi2)
  | 63 => some (.Pi eSortU eIndPi1)
  | _ => none

def dEq : DeclInfo :=
  ⟨[pU], eEqTy, .Inductive 2#usize 1#usize (vec1 nEqRefl) false false 0#usize (vec1 nEq) lZero 0#u32, false, false⟩
def dEqRefl : DeclInfo :=
  ⟨[pU], eEqReflTy, .Constructor nEq 2#usize 0#usize, false, false⟩
def dQuot : DeclInfo := ⟨[pU], eQuotTy, .Quot "type", false, false⟩
def dQuotMk : DeclInfo := ⟨[pU], eQuotMkTy, .Quot "ctor", false, false⟩
def dQuotLift : DeclInfo := ⟨[pU, pV], eQuotLiftTy, .Quot "lift", false, false⟩
def dQuotInd : DeclInfo := ⟨[pU], eQuotIndTy, .Quot "ind", false, false⟩
def dSorry : DeclInfo := ⟨[pU], eSorryTy, .Axiom, false, false⟩

def mkWorld (hasNodes : Bool) (decl : U32 → Option DeclInfo) : World where
  node e := if hasNodes then wNodes e.val else none
  srcLevel l := wSrcLevels l.val
  level l := wLevel l
  decl := decl
  known := emptyKnown
  natOp _ := none
  authorized _ := False

def decl0 : U32 → Option DeclInfo := fun _ => none
def decl1 (n : U32) : Option DeclInfo :=
  if n = nEq then some dEq else if n = nEqRefl then some dEqRefl else none
def decl2 (n : U32) : Option DeclInfo := if n = nQuot then some dQuot else decl1 n
def decl3 (n : U32) : Option DeclInfo := if n = nQuotMk then some dQuotMk else decl2 n
def decl4 (n : U32) : Option DeclInfo := if n = nQuotLift then some dQuotLift else decl3 n
def decl5 (n : U32) : Option DeclInfo := if n = nQuotInd then some dQuotInd else decl4 n
def decl6 (n : U32) : Option DeclInfo := if n = nSorry then some dSorry else decl5 n

def resOcc0 : U32 → Option Occurrence := fun _ => none
def resOcc1 (n : U32) : Option Occurrence :=
  if n = nEq then some occEq else if n = nEqRefl then some occEqRefl else none
def resOcc2 (n : U32) : Option Occurrence := if n = nQuot then some occQuot else resOcc1 n
def resOcc3 (n : U32) : Option Occurrence := if n = nQuotMk then some occQuotMk else resOcc2 n
def resOcc4 (n : U32) : Option Occurrence := if n = nQuotLift then some occQuotLift else resOcc3 n
def resOcc5 (n : U32) : Option Occurrence := if n = nQuotInd then some occQuotInd else resOcc4 n
def resOcc6 (n : U32) : Option Occurrence := if n = nSorry then some occSorry else resOcc5 n

def eqAt1 (nE : U32) (oE : Occurrence) : Prop := nE = nEq ∧ oE = occEq
def quotAt2 (nQ : U32) (oQ : Occurrence) (nE : U32) (oE : Occurrence) : Prop :=
  nQ = nQuot ∧ oQ = occQuot ∧ nE = nEq ∧ oE = occEq
def quotMkAt3 (nM : U32) (oM : Occurrence) (nQ : U32) (oQ : Occurrence) : Prop :=
  nM = nQuotMk ∧ oM = occQuotMk ∧ nQ = nQuot ∧ oQ = occQuot

def S0 : RawState := RawState.empty wSrcLevels (mkWorld false decl0)
def S0n : RawState := ⟨mkWorld true decl0, emptyGen, wNodes, wSrcLevels, resOcc0,
  fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
def S1 : RawState := ⟨mkWorld true decl1, emptyGen, wNodes, wSrcLevels, resOcc1,
  eqAt1, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
def S2 : RawState := ⟨mkWorld true decl2, emptyGen, wNodes, wSrcLevels, resOcc2,
  eqAt1, quotAt2, fun _ _ _ _ => False⟩
def S3 : RawState := ⟨mkWorld true decl3, emptyGen, wNodes, wSrcLevels, resOcc3,
  eqAt1, quotAt2, quotMkAt3⟩
def S4 : RawState := ⟨mkWorld true decl4, emptyGen, wNodes, wSrcLevels, resOcc4,
  eqAt1, quotAt2, quotMkAt3⟩
def S5 : RawState := ⟨mkWorld true decl5, emptyGen, wNodes, wSrcLevels, resOcc5,
  eqAt1, quotAt2, quotMkAt3⟩
def S6 : RawState := ⟨mkWorld true decl6, emptyGen, wNodes, wSrcLevels, resOcc6,
  eqAt1, quotAt2, quotMkAt3⟩

def quotKeep (o : Occurrence) : Bool :=
  o == occEq || o == occEqRefl || o == occQuot || o == occQuotMk || o == occQuotLift || o == occQuotInd

private theorem wLevel_eval (l : U32) (u : Lvl) (h : wLevel l = some u) :
    RawUnivEval wSrcLevels l u := by
  unfold wLevel at h
  split at h
  · next h0 => subst h0; cases h; exact .zero rfl
  · split at h
    · next h1 => subst h1; cases h; exact .param rfl
    · split at h
      · next h2 => subst h2; cases h; exact .param rfl
      · cases h

def qSeed : SeedData S0 :=
  SeedData.ofEmpty (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h) wLevel_eval rfl

def qSeed' : RestrictedSeed qSeed quotKeep :=
  RestrictedSeed.ofEmpty (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h) wLevel_eval rfl quotKeep

private def emptyCtx (ps : List U32) : Ctx where
  depth := 0; params := ps; scope := 0; unsafe_ := false; partial_ := false
  locals _ := none; context := 0

private def decEq {ζ : Sigs} {E : Env ζ} :
    IndBlockDecor (E.snoc (.inductive (Metalean.Eq.block (ζ := ζ)))) .here where
  ctorPerm | .inl ⟨0, _⟩, ⟨0, _⟩ => Perm.id 0 | .inr a, _ => Fin.elim0 a
  srcFields | .inl ⟨0, _⟩, ⟨0, _⟩ => .nil | .inr a, _ => Fin.elim0 a
  onlyProp := false

def eqRows : List (U32 × DeclInfo × Occurrence × IndBlockRole Eq.sig) :=
  [(nEq, dEq, occEq, .ind ⟨0, by decide⟩),
   (nEqRefl, dEqRefl, occEqRefl, .ctor ⟨0, by decide⟩ ⟨0, by decide⟩)]

private theorem genKnownMatch_empty (hasNodes : Bool) (decl : U32 → Option DeclInfo) :
    GenKnownMatch (mkWorld hasNodes decl) emptyGen :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mono00n : RawStepMono S0 S0n (fun _ => False) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => h.elim),
   (fun _ _ h => by cases h), (fun _ _ h => h), (fun _ _ => Iff.rfl), (fun _ _ h => h),
   wLevel_eval, genKnownMatch_empty true decl0,
   (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ _ => ⟨rfl, Iff.rfl⟩),
   (fun _ _ h => by cases h), (fun _ _ => rfl), (fun _ h => h.elim),
   (fun _ _ _ h => by cases h)⟩

private theorem resOcc1_inj : ∀ n₁ n₂ o, resOcc1 n₁ = some o → resOcc1 n₂ = some o → n₁ = n₂ := by
  intro n₁ n₂ o h1 h2
  simp only [resOcc1] at h1 h2
  by_cases a1 : n₁ = nEq <;> by_cases a2 : n₂ = nEq
  · exact a1.trans a2.symm
  · simp only [a1, ↓reduceIte, Option.some.injEq] at h1; subst h1
    simp only [ite_eq_right a2] at h2
    by_cases b2 : n₂ = nEqRefl
    · simp [b2, occEq, occEqRefl] at h2
    · simp [b2] at h2
  · simp only [a2, ↓reduceIte, Option.some.injEq] at h2; subst h2
    simp only [ite_eq_right a1] at h1
    by_cases b1 : n₁ = nEqRefl
    · simp [b1, occEq, occEqRefl] at h1
    · simp [b1] at h1
  · simp only [ite_eq_right a1] at h1; simp only [ite_eq_right a2] at h2
    by_cases b1 : n₁ = nEqRefl <;> by_cases b2 : n₂ = nEqRefl
    · exact b1.trans b2.symm
    · simp [b2] at h2
    · simp [b1] at h1
    · simp [b1] at h1

private theorem resOcc_ext_fresh {f : U32 → Option Occurrence} {nNew : U32} {occNew : Occurrence}
    (hNone : ∀ m, f m ≠ some occNew) :
    ∀ n, n = nNew → ∀ m o, f m = some o → (if n = nNew then some occNew else f n) ≠ some o := by
  intro n hn m o hm hEq; subst hn; simp at hEq; subst hEq; exact hNone m hm

private theorem resOcc_ext_inj {f : U32 → Option Occurrence} {nNew : U32} {occNew : Occurrence}
    (hInj : ∀ n₁ n₂ o, f n₁ = some o → f n₂ = some o → n₁ = n₂) (hNone : ∀ m, f m ≠ some occNew) :
    ∀ n₁ n₂ o, (if n₁ = nNew then some occNew else f n₁) = some o →
      (if n₂ = nNew then some occNew else f n₂) = some o → n₁ = n₂ := by
  intro n₁ n₂ o h1 h2
  by_cases a1 : n₁ = nNew <;> by_cases a2 : n₂ = nNew
  · exact a1.trans a2.symm
  · simp only [a1, ↓reduceIte, Option.some.injEq] at h1; simp only [ite_eq_right a2] at h2
    exact (hNone n₂ (h1 ▸ h2)).elim
  · simp only [ite_eq_right a1] at h1; simp only [a2, ↓reduceIte, Option.some.injEq] at h2
    exact (hNone n₁ (h2 ▸ h1)).elim
  · simp only [ite_eq_right a1] at h1; simp only [ite_eq_right a2] at h2; exact hInj n₁ n₂ o h1 h2

private theorem mono01 : RawStepMono S0n S1 (fun n => n = nEq ∨ n = nEqRefl) :=
  ⟨(fun _ _ h => by cases h),
   (fun n d h => by
     right; simp only [S1, mkWorld, decl1] at h
     by_cases a : n = nEq
     · exact .inl a
     · simp only [ite_eq_right a] at h
       by_cases b : n = nEqRefl
       · exact .inr b
       · simp [b] at h),
   (fun _ _ => ⟨rfl, rfl⟩), (fun _ _ h => h), (fun _ _ h => h), (fun _ _ => Iff.rfl), (fun _ _ h => h),
   wLevel_eval, genKnownMatch_empty true decl1,
   (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ _ => ⟨rfl, Iff.rfl⟩),
   (fun _ _ h => by cases h),
   (fun n hnot => by
     have h1 : n ≠ nEq := fun h => hnot (.inl h)
     have h2 : n ≠ nEqRefl := fun h => hnot (.inr h)
     simp [S0n, S1, resOcc0, resOcc1, h1, h2]),
   (fun _ _ _ _ h => by cases h), resOcc1_inj⟩

private theorem resOcc1_ne (o : Occurrence) (h1 : o ≠ occEq) (h2 : o ≠ occEqRefl) :
    ∀ m, resOcc1 m ≠ some o := by
  intro m hm; simp only [resOcc1] at hm
  by_cases a : m = nEq
  · simp [a] at hm; exact h1 hm.symm
  · simp only [ite_eq_right a] at hm
    by_cases b : m = nEqRefl
    · simp [b] at hm; exact h2 hm.symm
    · simp [b] at hm

private theorem mono12 : RawStepMono S1 S2 (· = nQuot) :=
  have hnf := resOcc1_ne occQuot (by decide) (by decide)
  ⟨(fun n d h => by
     simp only [S2, mkWorld, decl2]
     by_cases hn : n = nQuot
     · subst hn; simp [S1, mkWorld, decl1, nQuot, nEq, nEqRefl] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n d h => by
     simp only [S2, mkWorld, decl2] at h
     by_cases hn : n = nQuot
     · exact .inr hn
     · simp only [ite_eq_right hn] at h; exact .inl h),
   (fun n hn => by subst hn; simp [S1, mkWorld, decl1, resOcc1, nQuot, nEq, nEqRefl]),
   (fun _ _ h => h), (fun _ _ h => h), (fun _ _ => Iff.rfl), (fun _ _ h => h), wLevel_eval,
   genKnownMatch_empty true decl2, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ _ => ⟨rfl, Iff.rfl⟩),
   (fun n o h => by
     simp only [S2, resOcc2]
     by_cases hn : n = nQuot
     · subst hn; simp [S1, resOcc1, nQuot, nEq, nEqRefl] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n hne => by simp [S1, S2, resOcc2, hne]),
   resOcc_ext_fresh hnf, resOcc_ext_inj resOcc1_inj hnf⟩

private theorem resOcc2_inj : ∀ n₁ n₂ o, resOcc2 n₁ = some o → resOcc2 n₂ = some o → n₁ = n₂ :=
  resOcc_ext_inj resOcc1_inj (resOcc1_ne occQuot (by decide) (by decide))

private theorem resOcc2_ne (o : Occurrence) (h0 : o ≠ occQuot) (h1 : o ≠ occEq) (h2 : o ≠ occEqRefl) :
    ∀ m, resOcc2 m ≠ some o := by
  intro m hm; simp only [resOcc2] at hm
  by_cases a : m = nQuot
  · simp [a] at hm; exact h0 hm.symm
  · simp only [ite_eq_right a] at hm; exact resOcc1_ne o h1 h2 m hm

private theorem mono23 : RawStepMono S2 S3 (· = nQuotMk) :=
  have hnf := resOcc2_ne occQuotMk (by decide) (by decide) (by decide)
  ⟨(fun n d h => by
     simp only [S3, mkWorld, decl3]
     by_cases hn : n = nQuotMk
     · subst hn; simp [S2, mkWorld, decl2, decl1, nQuotMk, nQuot, nEq, nEqRefl] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n d h => by
     simp only [S3, mkWorld, decl3] at h
     by_cases hn : n = nQuotMk
     · exact .inr hn
     · simp only [ite_eq_right hn] at h; exact .inl h),
   (fun n hn => by subst hn; simp [S2, mkWorld, decl2, decl1, resOcc2, resOcc1, nQuotMk, nQuot, nEq, nEqRefl]),
   (fun _ _ h => h), (fun _ _ h => h), (fun _ _ => Iff.rfl), (fun _ _ h => h), wLevel_eval,
   genKnownMatch_empty true decl3, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ _ => ⟨rfl, Iff.rfl⟩),
   (fun n o h => by
     simp only [S3, resOcc3]
     by_cases hn : n = nQuotMk
     · subst hn; simp [S2, resOcc2, resOcc1, nQuotMk, nQuot, nEq, nEqRefl] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n hne => by simp [S2, S3, resOcc3, hne]),
   resOcc_ext_fresh hnf, resOcc_ext_inj resOcc2_inj hnf⟩

private theorem resOcc3_inj : ∀ n₁ n₂ o, resOcc3 n₁ = some o → resOcc3 n₂ = some o → n₁ = n₂ :=
  resOcc_ext_inj resOcc2_inj (resOcc2_ne occQuotMk (by decide) (by decide) (by decide))

private theorem resOcc3_ne (o : Occurrence) (h0 : o ≠ occQuotMk) (h1 : o ≠ occQuot) (h2 : o ≠ occEq) (h3 : o ≠ occEqRefl) :
    ∀ m, resOcc3 m ≠ some o := by
  intro m hm; simp only [resOcc3] at hm
  by_cases a : m = nQuotMk
  · simp [a] at hm; exact h0 hm.symm
  · simp only [ite_eq_right a] at hm; exact resOcc2_ne o h1 h2 h3 m hm

private theorem mono34 : RawStepMono S3 S4 (· = nQuotLift) :=
  have hnf := resOcc3_ne occQuotLift (by decide) (by decide) (by decide) (by decide)
  ⟨(fun n d h => by
     simp only [S4, mkWorld, decl4]
     by_cases hn : n = nQuotLift
     · subst hn; simp [S3, mkWorld, decl3, decl2, decl1, nQuotLift, nQuotMk, nQuot, nEq, nEqRefl] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n d h => by
     simp only [S4, mkWorld, decl4] at h
     by_cases hn : n = nQuotLift
     · exact .inr hn
     · simp only [ite_eq_right hn] at h; exact .inl h),
   (fun n hn => by subst hn; simp [S3, mkWorld, decl3, decl2, decl1, resOcc3, resOcc2, resOcc1, nQuotLift, nQuotMk, nQuot, nEq, nEqRefl]),
   (fun _ _ h => h), (fun _ _ h => h), (fun _ _ => Iff.rfl), (fun _ _ h => h), wLevel_eval,
   genKnownMatch_empty true decl4, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ _ => ⟨rfl, Iff.rfl⟩),
   (fun n o h => by
     simp only [S4, resOcc4]
     by_cases hn : n = nQuotLift
     · subst hn; simp [S3, resOcc3, resOcc2, resOcc1, nQuotLift, nQuotMk, nQuot, nEq, nEqRefl] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n hne => by simp [S3, S4, resOcc4, hne]),
   resOcc_ext_fresh hnf, resOcc_ext_inj resOcc3_inj hnf⟩

private theorem resOcc4_inj : ∀ n₁ n₂ o, resOcc4 n₁ = some o → resOcc4 n₂ = some o → n₁ = n₂ :=
  resOcc_ext_inj resOcc3_inj (resOcc3_ne occQuotLift (by decide) (by decide) (by decide) (by decide))

private theorem resOcc4_ne (o : Occurrence) (hL : o ≠ occQuotLift) (h0 : o ≠ occQuotMk)
    (h1 : o ≠ occQuot) (h2 : o ≠ occEq) (h3 : o ≠ occEqRefl) :
    ∀ m, resOcc4 m ≠ some o := by
  intro m hm; simp only [resOcc4] at hm
  by_cases a : m = nQuotLift
  · simp [a] at hm; exact hL hm.symm
  · simp only [ite_eq_right a] at hm; exact resOcc3_ne o h0 h1 h2 h3 m hm

private theorem mono45 : RawStepMono S4 S5 (· = nQuotInd) :=
  have hnf := resOcc4_ne occQuotInd (by decide) (by decide) (by decide) (by decide) (by decide)
  ⟨(fun n d h => by
     simp only [S5, mkWorld, decl5]
     by_cases hn : n = nQuotInd
     · subst hn; simp [S4, mkWorld, decl4, decl3, decl2, decl1, nQuotInd, nQuotLift, nQuotMk, nQuot, nEq, nEqRefl] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n d h => by
     simp only [S5, mkWorld, decl5] at h
     by_cases hn : n = nQuotInd
     · exact .inr hn
     · simp only [ite_eq_right hn] at h; exact .inl h),
   (fun n hn => by subst hn; simp [S4, mkWorld, decl4, decl3, decl2, decl1, resOcc4, resOcc3, resOcc2, resOcc1, nQuotInd, nQuotLift, nQuotMk, nQuot, nEq, nEqRefl]),
   (fun _ _ h => h), (fun _ _ h => h), (fun _ _ => Iff.rfl), (fun _ _ h => h), wLevel_eval,
   genKnownMatch_empty true decl5, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ _ => ⟨rfl, Iff.rfl⟩),
   (fun n o h => by
     simp only [S5, resOcc5]
     by_cases hn : n = nQuotInd
     · subst hn; simp [S4, resOcc4, resOcc3, resOcc2, resOcc1, nQuotInd, nQuotLift, nQuotMk, nQuot, nEq, nEqRefl] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n hne => by simp [S4, S5, resOcc5, hne]),
   resOcc_ext_fresh hnf, resOcc_ext_inj resOcc4_inj hnf⟩

private theorem resOcc5_inj : ∀ n₁ n₂ o, resOcc5 n₁ = some o → resOcc5 n₂ = some o → n₁ = n₂ :=
  resOcc_ext_inj resOcc4_inj (resOcc4_ne occQuotInd (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem resOcc5_ne (o : Occurrence) (hI : o ≠ occQuotInd) (hL : o ≠ occQuotLift)
    (h0 : o ≠ occQuotMk) (h1 : o ≠ occQuot) (h2 : o ≠ occEq) (h3 : o ≠ occEqRefl) :
    ∀ m, resOcc5 m ≠ some o := by
  intro m hm; simp only [resOcc5] at hm
  by_cases a : m = nQuotInd
  · simp [a] at hm; exact hI hm.symm
  · simp only [ite_eq_right a] at hm; exact resOcc4_ne o hL h0 h1 h2 h3 m hm

private theorem mono56 : RawStepMono S5 S6 (· = nSorry) :=
  have hnf := resOcc5_ne occSorry (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  ⟨(fun n d h => by
     simp only [S6, mkWorld, decl6]
     by_cases hn : n = nSorry
     · subst hn; simp [S5, mkWorld, decl5, decl4, decl3, decl2, decl1, nSorry, nQuotInd, nQuotLift, nQuotMk, nQuot, nEq, nEqRefl] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n d h => by
     simp only [S6, mkWorld, decl6] at h
     by_cases hn : n = nSorry
     · exact .inr hn
     · simp only [ite_eq_right hn] at h; exact .inl h),
   (fun n hn => by subst hn; simp [S5, mkWorld, decl5, decl4, decl3, decl2, decl1, resOcc5, resOcc4, resOcc3, resOcc2, resOcc1, nSorry, nQuotInd, nQuotLift, nQuotMk, nQuot, nEq, nEqRefl]),
   (fun _ _ h => h), (fun _ _ h => h), (fun _ _ => Iff.rfl), (fun _ _ h => h), wLevel_eval,
   genKnownMatch_empty true decl6, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ _ => ⟨rfl, Iff.rfl⟩),
   (fun n o h => by
     simp only [S6, resOcc6]
     by_cases hn : n = nSorry
     · subst hn; simp [S5, resOcc5, resOcc4, resOcc3, resOcc2, resOcc1, nSorry, nQuotInd, nQuotLift, nQuotMk, nQuot, nEq, nEqRefl] at h
     · simp only [ite_eq_right hn]; exact h),
   (fun n hne => by simp [S5, S6, resOcc6, hne]),
   resOcc_ext_fresh hnf, resOcc_ext_inj resOcc5_inj hnf⟩

-- Reusable `Derives` helpers in any world with `wNodes`/`wLevel`:
private theorem allows_mem {ps : List U32} {p : U32} (hp : p ∈ ps) : (emptyCtx ps).Allows (Lvl.param p) :=
  fun _ _ h => h p hp

private theorem allows_param (p : U32) : (emptyCtx [p]).Allows (Lvl.param p) :=
  allows_mem (List.mem_singleton.mpr rfl)

private theorem allows_zero (ps : List U32) : (emptyCtx ps).Allows Lvl.zero :=
  fun _ _ _ => rfl

private theorem cenv_empty_below (k : Nat) : CEnv.empty.Below k :=
  CEnv.Below.mk fun _ h => nomatch h

private theorem cenv_push_below {σ : CEnv} {v : CVal} {k : Nat}
    (hσ : σ.Below k) (hv : v.Below k) : (σ.push v).Below k := by
  cases hσ with
  | mk hc =>
    exact .mk fun a ha => by
      simp only [List.mem_cons, Option.some.injEq] at ha
      rcases ha with rfl | ha'
      · exact hv
      · exact hc a ha'

private theorem empty_isRoot_pU :
    CEnv.empty.IsRoot (List.singleton pU) (List.singleton (Lvl.param pU)) := by
  refine ⟨rfl, ?_⟩
  funext φ x
  simp only [CEnv.subst, CEnv.empty, CEnv.substOpt, Option.getD_none, id_eq, substOf,
    List.singleton, List.zip]
  by_cases h : x = pU
  · subst h; simp [Lvl.param]
  · simp [Ne.symm h]

private theorem infer_relPi_ctx (W : World) (ps : List U32) (hU : pU ∈ ps)
    (hNode : ∀ e, W.node e = wNodes e.val)
    (hSrcLvl : ∀ l, W.srcLevel l = wSrcLevels l.val) (hLvl : ∀ l, W.level l = wLevel l)
    (ePi : U32) (hePi : wNodes ePi.val = some (.Pi eB0 eEqPi2)) :
    let Δ := emptyCtx ps
    let σ₁ := CEnv.empty.push (.rigidVar 0 (.sort (Lvl.param pU)))
    Derives W Δ (.infer .full σ₁ ePi (.sort ((Lvl.param pU).imax ((Lvl.param pU).imax Lvl.zero.succ)))) := by
  let _ := hU
  intro Δ σ₁
  have hEvB0 : Derives W Δ (.eval σ₁ eB0 (.rigidVar 0 (.sort (Lvl.param pU)))) :=
    .bound (hNode eB0) rfl
  have hInfB0 : Derives W Δ (.infer .full σ₁ eB0 (.sort (Lvl.param pU))) :=
    .inferBound (hNode eB0) rfl (.vNeutral .headRigid .spineNil)
  let σ₂ := σ₁.push (.rigidVar 1 (.rigidVar 0 (.sort (Lvl.param pU))))
  have hEvB1 : Derives W Δ (.eval σ₂ eB1 (.rigidVar 0 (.sort (Lvl.param pU)))) :=
    .bound (hNode eB1) rfl
  have hInfB1 : Derives W Δ (.infer .full σ₂ eB1 (.sort (Lvl.param pU))) :=
    .inferBound (hNode eB1) rfl (.vNeutral .headRigid .spineNil)
  let σ₃ := σ₂.push (.rigidVar 2 (.rigidVar 0 (.sort (Lvl.param pU))))
  have hInfProp : Derives W Δ (.infer .full σ₃ eProp (.sort Lvl.zero.succ)) :=
    .inferSort (hNode eProp) (hLvl lZero) (fun _ => ⟨allows_zero ps, fun _ => .zero (hSrcLvl lZero)⟩)
  have hB1 : CEnv.Below 1 σ₁ :=
    cenv_push_below (cenv_empty_below 1) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)
  have hV0_1 : CVal.Below 1 (.rigidVar 0 (.sort (Lvl.param pU))) :=
    .neutral (.rigid (by omega) .sort) fun _ h => nomatch h
  have hB2 : CEnv.Below 2 σ₂ :=
    cenv_push_below (cenv_push_below (cenv_empty_below 2)
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)) fun _ h => nomatch h)
  have hV0_2 : CVal.Below 2 (.rigidVar 0 (.sort (Lvl.param pU))) :=
    .neutral (.rigid (by omega) .sort) fun _ h => nomatch h
  have hInner : Derives W Δ (.infer .full σ₂ eEqPi2 (.sort ((Lvl.param pU).imax Lvl.zero.succ))) :=
    .inferPi (hNode eEqPi2) hInfB1 .whnfRefl hEvB1 hB2 hV0_2 hInfProp .whnfRefl
  exact .inferPi (by rw [hNode ePi, hePi]) hInfB0 .whnfRefl hEvB0 hB1 hV0_1 hInner .whnfRefl

private theorem infer_relPi (W : World) (hNode : ∀ e, W.node e = wNodes e.val)
    (hSrcLvl : ∀ l, W.srcLevel l = wSrcLevels l.val) (hLvl : ∀ l, W.level l = wLevel l)
    (ePi : U32) (hePi : wNodes ePi.val = some (.Pi eB0 eEqPi2)) :
    let Δ := emptyCtx [pU]
    let σ₁ := CEnv.empty.push (.rigidVar 0 (.sort (Lvl.param pU)))
    Derives W Δ (.infer .full σ₁ ePi (.sort ((Lvl.param pU).imax ((Lvl.param pU).imax Lvl.zero.succ)))) :=
  infer_relPi_ctx W (List.cons pU List.nil) (List.mem_singleton.mpr rfl) hNode hSrcLvl hLvl ePi hePi

private theorem infer_eqTy :
    Derives S0n.W (emptyCtx [pU])
      (.infer .full CEnv.empty eEqTy
        (.sort ((Lvl.param pU).succ.imax ((Lvl.param pU).imax ((Lvl.param pU).imax Lvl.zero.succ))))) :=
  .inferPi (W := S0n.W) rfl
    (.inferSort rfl rfl (fun _ => ⟨allows_param pU, fun _ => .param rfl (by simp [emptyCtx])⟩))
    .whnfRefl (.sort rfl rfl rfl) (cenv_empty_below 0) .sort
    (infer_relPi S0n.W (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) eEqPi1 rfl) .whnfRefl

private theorem infer_eqReflTy :
    Derives S1.W (emptyCtx [pU])
      (.infer .full CEnv.empty eEqReflTy
        (.sort ((Lvl.param pU).succ.imax ((Lvl.param pU).imax Lvl.zero)))) := by
  let Δ := emptyCtx [pU]
  have hNode : ∀ e, S1.W.node e = wNodes e.val := fun _ => rfl
  have hLvl : ∀ l, S1.W.level l = wLevel l := fun _ => rfl
  have hDeclEq : S1.W.decl nEq = some dEq := by simp [S1, mkWorld, decl1]
  let σ₁ := CEnv.empty.push (.rigidVar 0 (.sort (Lvl.param pU)))
  let vα : CVal := .rigidVar 0 (.sort (Lvl.param pU))
  let σ₂ := σ₁.push (.rigidVar 1 vα)
  let va : CVal := .rigidVar 1 vα
  have hEqConstTy : Derives S1.W Δ (.infer .full σ₂ eEqConst (.pi eSortU CEnv.empty eEqPi1)) :=
    .inferConst (ls := List.singleton (Lvl.param pU)) (hNode eEqConst)
      (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lParamU, lZero, List.singleton])
      hDeclEq rfl
      (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩),
        (fun u hu => by simp [List.singleton] at hu; subst hu; exact allows_param pU),
        (fun _ j hj => by simp [UniverseArgs.toList, vec1] at hj; subst hj; exact .param rfl (by simp [Δ, emptyCtx]))⟩)
      (.constType hDeclEq rfl empty_isRoot_pU
        (.pi (hNode eEqTy) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  have hEvα : Derives S1.W Δ (.eval σ₂ eB1 vα) := .bound (hNode eB1) rfl
  have hInfα : Derives S1.W Δ (.infer .full σ₂ eB1 (.sort (Lvl.param pU))) :=
    .inferBound (hNode eB1) rfl (.vNeutral .headRigid .spineNil)
  have hEva : Derives S1.W Δ (.eval σ₂ eB0 va) := .bound (hNode eB0) rfl
  have hInfa : Derives S1.W Δ (.infer .full σ₂ eB0 vα) :=
    .inferBound (hNode eB0) rfl (.vNeutral .headRigid .spineNil)
  have hInfEqA : Derives S1.W Δ (.infer .full σ₂ eEqA (.pi eB0 σ₁ eEqPi2)) :=
    .appFullUses (dir := true) (hNode eEqA) hEqConstTy .whnfRefl trivial
      (.domPi (.sort (hNode eSortU) (hLvl lParamU) rfl))
      hInfα (fun _ => .convRefl) (fun h => by cases h) hEvα
      (.instPi (.pi (hNode eEqPi1) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  have hInfEqAA : Derives S1.W Δ (.infer .full σ₂ eEqAA (.pi eB1 σ₂ eProp)) :=
    .appFullUses (dir := true) (hNode eEqAA) hInfEqA .whnfRefl trivial
      (.domPi (.bound (hNode eB0) rfl)) hInfa (fun _ => .convRefl) (fun h => by cases h) hEva
      (.instPi (.pi (hNode eEqPi2) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  have hInfEqAAA : Derives S1.W Δ (.infer .full σ₂ eEqAAA (.sort Lvl.zero)) :=
    .appFullUses (dir := true) (hNode eEqAAA) hInfEqAA .whnfRefl trivial
      (.domPi (.bound (hNode eB1) rfl)) hInfa (fun _ => .convRefl) (fun h => by cases h) hEva
      (.instPi (.sort (hNode eProp) (hLvl lZero) rfl))
  have hB1 : CEnv.Below 1 σ₁ :=
    cenv_push_below (cenv_empty_below 1) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)
  have hV0_1 : CVal.Below 1 vα := .neutral (.rigid (by omega) .sort) fun _ h => nomatch h
  have hPi1 : Derives S1.W Δ (.infer .full σ₁ eEqReflPi1 (.sort ((Lvl.param pU).imax Lvl.zero))) :=
    .inferPi (hNode eEqReflPi1)
      (.inferBound (hNode eB0) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl (.bound (hNode eB0) rfl)
      hB1 hV0_1 hInfEqAAA .whnfRefl
  exact .inferPi (hNode eEqReflTy)
    (.inferSort (hNode eSortU) (hLvl lParamU) (fun _ => ⟨allows_param pU, fun _ => .param rfl (by simp [emptyCtx])⟩))
    .whnfRefl (.sort (hNode eSortU) (hLvl lParamU) rfl) (cenv_empty_below 0) .sort hPi1 .whnfRefl

private theorem infer_quotTy :
    Derives S1.W (emptyCtx [pU])
      (.infer .full CEnv.empty eQuotTy
        (.sort ((Lvl.param pU).succ.imax (((Lvl.param pU).imax ((Lvl.param pU).imax Lvl.zero.succ)).imax (Lvl.param pU).succ)))) := by
  let Δ := emptyCtx [pU]
  let σ₁ := CEnv.empty.push (.rigidVar 0 (.sort (Lvl.param pU)))
  have hEvRel : Derives S1.W Δ (.eval σ₁ eRelPi (.pi eB0 σ₁ eEqPi2)) :=
    .pi rfl ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩
  have hB1 : CEnv.Below 1 σ₁ :=
    cenv_push_below (cenv_empty_below 1) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)
  have hVRelB : CVal.Below 1 (.pi eB0 σ₁ eEqPi2) := .pi hB1
  have hInfSortU : Derives S1.W Δ (.infer .full (σ₁.push (.rigidVar 1 (.pi eB0 σ₁ eEqPi2))) eSortU (.sort (Lvl.param pU).succ)) :=
    .inferSort (j := lParamU) (u := Lvl.param pU) rfl rfl (fun _ => ⟨allows_param pU, fun _ => .param rfl (List.mem_singleton.mpr rfl)⟩)
  have hPi1 := Derives.inferPi (W := S1.W) (e := eQuotPi1) rfl
    (infer_relPi S1.W (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) eRelPi rfl) .whnfRefl hEvRel hB1 hVRelB hInfSortU .whnfRefl
  exact .inferPi (W := S1.W) rfl
    (.inferSort (j := lParamU) (u := Lvl.param pU) rfl rfl (fun _ => ⟨allows_param pU, fun _ => .param rfl (List.mem_singleton.mpr rfl)⟩))
    .whnfRefl (.sort rfl rfl rfl) (cenv_empty_below 0) .sort hPi1 .whnfRefl

private theorem infer_quotMkTy :
    Derives S2.W (emptyCtx [pU])
      (.infer .full CEnv.empty eQuotMkTy
        (.sort ((Lvl.param pU).succ.imax (((Lvl.param pU).imax ((Lvl.param pU).imax Lvl.zero.succ)).imax ((Lvl.param pU).imax (Lvl.param pU)))))) := by
  let Δ := emptyCtx [pU]
  have hNode : ∀ e, S2.W.node e = wNodes e.val := fun _ => rfl
  have hSrcLvl : ∀ l, S2.W.srcLevel l = wSrcLevels l.val := fun _ => rfl
  have hLvl : ∀ l, S2.W.level l = wLevel l := fun _ => rfl
  have hDeclQ : S2.W.decl nQuot = some dQuot := by simp [S2, mkWorld, decl2]
  let vα : CVal := .rigidVar 0 (.sort (Lvl.param pU))
  let σ₁ := CEnv.empty.push vα
  let vRel : CVal := .pi eB0 σ₁ eEqPi2
  let vr : CVal := .rigidVar 1 vRel
  let σ₂ := σ₁.push vr
  let va : CVal := .rigidVar 2 vα
  let σ₃ := σ₂.push va
  have hQConst : Derives S2.W Δ (.infer .full σ₃ eQuotConst (.pi eSortU CEnv.empty eQuotPi1)) :=
    .inferConst (ls := List.singleton (Lvl.param pU)) (hNode eQuotConst)
      (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lParamU, lZero, List.singleton])
      hDeclQ rfl
      (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩),
        (fun u hu => by simp [List.singleton] at hu; subst hu; exact allows_param pU),
        (fun _ j hj => by simp [UniverseArgs.toList, vec1] at hj; subst hj; exact .param rfl (by simp [Δ, emptyCtx]))⟩)
      (.constType hDeclQ rfl empty_isRoot_pU (.pi (hNode eQuotTy) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  have hInfQA : Derives S2.W Δ (.infer .full σ₃ eQuotA (.pi eRelPi σ₁ eSortU)) :=
    .appFullUses (dir := true) (hNode eQuotA) hQConst .whnfRefl trivial
      (.domPi (.sort (hNode eSortU) (hLvl lParamU) rfl))
      (.inferBound (hNode eB2) rfl (.vNeutral .headRigid .spineNil))
      (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB2) rfl)
      (.instPi (.pi (hNode eQuotPi1) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  have hInfQAR : Derives S2.W Δ (.infer .full σ₃ eQuotAR (.sort (Lvl.param pU))) :=
    .appFullUses (dir := true) (hNode eQuotAR) hInfQA .whnfRefl trivial
      (.domPi (.pi (hNode eRelPi) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
      (.inferBound (hNode eB1) rfl (.vNeutral .headRigid .spineNil))
      (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB1) rfl)
      (.instPi (.sort (hNode eSortU) (hLvl lParamU) rfl))
  have hB1 : CEnv.Below 1 σ₁ :=
    cenv_push_below (cenv_empty_below 1) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)
  have hB2 : CEnv.Below 2 σ₂ :=
    cenv_push_below (cenv_push_below (cenv_empty_below 2)
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 2) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h)
  have hVα2 : CVal.Below 2 vα := .neutral (.rigid (by omega) .sort) fun _ h => nomatch h
  have hPi2 : Derives S2.W Δ (.infer .full σ₂ eQuotMkPi2 (.sort ((Lvl.param pU).imax (Lvl.param pU)))) :=
    .inferPi (hNode eQuotMkPi2)
      (.inferBound (hNode eB1) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl (.bound (hNode eB1) rfl)
      hB2 hVα2 hInfQAR .whnfRefl
  have hPi1 : Derives S2.W Δ (.infer .full σ₁ eQuotMkPi1
      (.sort (((Lvl.param pU).imax ((Lvl.param pU).imax Lvl.zero.succ)).imax ((Lvl.param pU).imax (Lvl.param pU))))) :=
    .inferPi (hNode eQuotMkPi1)
      (infer_relPi S2.W hNode hSrcLvl hLvl eRelPi rfl) .whnfRefl
      (.pi (hNode eRelPi) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩)
      hB1 (.pi hB1) hPi2 .whnfRefl
  exact .inferPi (hNode eQuotMkTy)
    (.inferSort (j := lParamU) (u := Lvl.param pU) (hNode eSortU) (hLvl lParamU) (fun _ => ⟨allows_param pU, fun _ => .param rfl (by simp [emptyCtx])⟩))
    .whnfRefl (.sort (hNode eSortU) (hLvl lParamU) rfl) (cenv_empty_below 0) .sort hPi1 .whnfRefl

private theorem infer_quotLiftTy :
    Derives S3.W (emptyCtx [pU, pV])
      (.infer .full CEnv.empty eQuotLiftTy
        (.sort ((Lvl.param pU).succ.imax (((Lvl.param pU).imax ((Lvl.param pU).imax Lvl.zero.succ)).imax
          ((Lvl.param pV).succ.imax (((Lvl.param pU).imax (Lvl.param pV)).imax
            (((Lvl.param pU).imax ((Lvl.param pU).imax (Lvl.zero.imax Lvl.zero))).imax
              ((Lvl.param pU).imax (Lvl.param pV))))))))) := by
  let Δ := emptyCtx [pU, pV]
  have hNode : ∀ e, S3.W.node e = wNodes e.val := fun _ => rfl
  have hSrcLvl : ∀ l, S3.W.srcLevel l = wSrcLevels l.val := fun _ => rfl
  have hLvl : ∀ l, S3.W.level l = wLevel l := fun _ => rfl
  have hDeclQ : S3.W.decl nQuot = some dQuot := by simp [S3, mkWorld, decl3, decl2, nQuot, nQuotMk]
  have hDeclEq : S3.W.decl nEq = some dEq := by simp [S3, mkWorld, decl3, decl2, decl1, nEq, nQuot, nQuotMk]
  have hMemU : pU ∈ ([pU, pV] : List U32) := by simp
  have hMemV : pV ∈ ([pU, pV] : List U32) := by simp
  let vα : CVal := .rigidVar 0 (.sort (Lvl.param pU))
  let σ₁ := CEnv.empty.push vα
  let vRel : CVal := .pi eB0 σ₁ eEqPi2
  let vr : CVal := .rigidVar 1 vRel
  let σ₂ := σ₁.push vr
  let vβ : CVal := .rigidVar 2 (.sort (Lvl.param pV))
  let σ₃ := σ₂.push vβ
  let vF : CVal := .pi eB2 σ₃ eB1
  let vf : CVal := .rigidVar 3 vF
  let σ₄ := σ₃.push vf
  let vCompat : CVal := .pi eB3 σ₄ eCompatPi2
  let vh : CVal := .rigidVar 4 vCompat
  let σ₅ := σ₄.push vh
  let vQ : CVal := .neutral (.const nQuot (List.cons (Lvl.param pU) List.nil) .Opaque) (List.cons vα (List.cons vr List.nil))
  let vq : CVal := .rigidVar 5 vQ
  let σ₆ := σ₅.push vq
  have hB1 : CEnv.Below 1 σ₁ := cenv_push_below (cenv_empty_below 1) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)
  have hB2 : CEnv.Below 2 σ₂ := cenv_push_below (cenv_push_below (cenv_empty_below 2)
    (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
    (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 2) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h)
  have hB3 : CEnv.Below 3 σ₃ :=
    cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 3)
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 3) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)
  have hB4 : CEnv.Below 4 σ₄ :=
    cenv_push_below (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 4)
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 4) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 4)
        (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 4) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h)
  have hB5 : CEnv.Below 5 σ₅ :=
    cenv_push_below (cenv_push_below (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 5)
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 5) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 5)
        (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 5) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 5)
        (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 5) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 5)
          (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
          (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 5) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
          (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h)))) fun _ h => nomatch h)
  -- `eLiftF : α → β` under `σ₃`:
  have hInfLiftF : Derives S3.W Δ (.infer .full σ₃ eLiftF (.sort ((Lvl.param pU).imax (Lvl.param pV)))) :=
    .inferPi (hNode eLiftF)
      (.inferBound (hNode eB2) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl (.bound (hNode eB2) rfl)
      hB3 (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)
      (.inferBound (hNode eB1) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl
  -- `eCompatPi1 : ∀ a b : α, r a b → Eq.{v} β (f a) (f b)` under `σ₄`:
  let va : CVal := .rigidVar 4 vα
  let σ₄a := σ₄.push va
  let vb : CVal := .rigidVar 5 vα
  let σ₄ab := σ₄a.push vb
  let vRAB : CVal := .neutral (.rigid 1 vRel) (List.cons va (List.cons vb List.nil))
  let vhr : CVal := .rigidVar 6 vRAB
  let σ₄abh := σ₄ab.push vhr
  have hInfRAB : Derives S3.W Δ (.infer .full σ₄ab eRAB (.sort Lvl.zero)) := by
    have hInfR : Derives S3.W Δ (.infer .full σ₄ab eB4 vRel) :=
      .inferBound (hNode eB4) rfl (.vNeutral .headRigid .spineNil)
    have hInfRA : Derives S3.W Δ (.infer .full σ₄ab eRA (.pi eB1 (σ₁.push va) eProp)) :=
      .appFullUses (dir := true) (hNode eRA) hInfR .whnfRefl trivial
        (.domPi (.bound (hNode eB0) rfl))
        (.inferBound (hNode eB1) rfl (.vNeutral .headRigid .spineNil))
        (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB1) rfl)
        (.instPi (.pi (hNode eEqPi2) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
    exact .appFullUses (dir := true) (hNode eRAB) hInfRA .whnfRefl trivial
      (.domPi (.bound (hNode eB1) rfl))
      (.inferBound (hNode eB0) rfl (.vNeutral .headRigid .spineNil))
      (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB0) rfl)
      (.instPi (.sort (hNode eProp) (hLvl lZero) rfl))
  have hEvRAB : Derives S3.W Δ (.eval σ₄ab eRAB vRAB) :=
    .app (hNode eRAB)
      (.app (hNode eRA) (.bound (hNode eB4) rfl) (.bound (hNode eB1) rfl)
        (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩))
      (.bound (hNode eB0) rfl)
      (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩)
  have hInfEqV : Derives S3.W Δ (.infer .full σ₄abh eEqVβFAFB (.sort Lvl.zero)) := by
    let σv : CEnv := CEnv.mk (some (substOf (List.cons pU List.nil) (List.cons (Lvl.param pV) List.nil))) List.nil
    have hRootV : σv.IsRoot (List.cons pU List.nil) (List.cons (Lvl.param pV) List.nil) := ⟨rfl, rfl⟩
    have hSubUV : (Lvl.param pU).under σv = Lvl.param pV := by
      funext φ; simp [Lvl.under, Lvl.param, σv, CEnv.subst, CEnv.substOpt, substOf]
    have hEqConst : Derives S3.W Δ (.infer .full σ₄abh eEqV (.pi eSortU σv eEqPi1)) :=
      .inferConst (ls := List.cons (Lvl.param pV) List.nil) (hNode eEqV)
        (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lParamV, lParamU, lZero])
        hDeclEq rfl
        (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩),
          (fun u hu => by simp at hu; subst hu; exact allows_mem hMemV),
          (fun _ j hj => by simp [UniverseArgs.toList, vec1] at hj; subst hj; exact .param rfl hMemV)⟩)
        (.constType hDeclEq rfl hRootV (.pi (hNode eEqTy) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
    have hInfEqVβ : Derives S3.W Δ (.infer .full σ₄abh eEqVβ (.pi eB0 (σv.push vβ) eEqPi2)) :=
      .appFullUses (dir := true) (hNode eEqVβ) hEqConst .whnfRefl trivial
        (.domPi (.sort (hNode eSortU) (hLvl lParamU) (congrArg CVal.sort hSubUV.symm)))
        (.inferBound (hNode eB4) rfl (.vNeutral .headRigid .spineNil))
        (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB4) rfl)
        (.instPi (.pi (hNode eEqPi1) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
    have hInfFA : Derives S3.W Δ (.infer .full σ₄abh eFA vβ) :=
      .appFullUses (dir := true) (hNode eFA)
        (.inferBound (hNode eB3) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl trivial
        (.domPi (.bound (hNode eB2) rfl))
        (.inferBound (hNode eB2) rfl (.vNeutral .headRigid .spineNil))
        (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB2) rfl)
        (.instPi (.bound (hNode eB1) rfl))
    have hInfFB : Derives S3.W Δ (.infer .full σ₄abh eFB vβ) :=
      .appFullUses (dir := true) (hNode eFB)
        (.inferBound (hNode eB3) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl trivial
        (.domPi (.bound (hNode eB2) rfl))
        (.inferBound (hNode eB1) rfl (.vNeutral .headRigid .spineNil))
        (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB1) rfl)
        (.instPi (.bound (hNode eB1) rfl))
    have hEvFA : Derives S3.W Δ (.eval σ₄abh eFA (.neutral (.rigid 3 vF) (List.cons va List.nil))) :=
      .app (hNode eFA) (.bound (hNode eB3) rfl) (.bound (hNode eB2) rfl)
        (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩)
    have hEvFB : Derives S3.W Δ (.eval σ₄abh eFB (.neutral (.rigid 3 vF) (List.cons vb List.nil))) :=
      .app (hNode eFB) (.bound (hNode eB3) rfl) (.bound (hNode eB1) rfl)
        (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩)
    have hInfEqVβFA : Derives S3.W Δ (.infer .full σ₄abh eEqVβFA
        (.pi eB1 ((σv.push vβ).push (.neutral (.rigid 3 vF) (List.cons va List.nil))) eProp)) :=
      .appFullUses (dir := true) (hNode eEqVβFA) hInfEqVβ .whnfRefl trivial
        (.domPi (.bound (hNode eB0) rfl)) hInfFA (fun _ => .convRefl) (fun h => by cases h) hEvFA
        (.instPi (.pi (hNode eEqPi2) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
    exact .appFullUses (dir := true) (hNode eEqVβFAFB) hInfEqVβFA .whnfRefl trivial
      (.domPi (.bound (hNode eB1) rfl)) hInfFB (fun _ => .convRefl) (fun h => by cases h) hEvFB
      (.instPi (.sort (hNode eProp) (hLvl lZero) rfl))
  have hB4a : CEnv.Below 5 σ₄a := cenv_push_below
    (cenv_push_below (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 5)
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 5) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 5)
        (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 5) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
    (.neutral (.rigid (by omega) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)) fun _ h => nomatch h)
  have hB4ab : CEnv.Below 6 σ₄ab := cenv_push_below
    (cenv_push_below (cenv_push_below (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 6)
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 6) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 6)
        (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 6) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)) fun _ h => nomatch h))
    (.neutral (.rigid (by omega) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)) fun _ h => nomatch h)
  have hVRAB_6 : CVal.Below 6 vRAB := .neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 6)
    (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;>
        exact .neutral (.rigid (by omega) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)) fun _ h => nomatch h)
  have hInfCompat3 : Derives S3.W Δ (.infer .full σ₄ab eCompatPi3 (.sort (Lvl.zero.imax Lvl.zero))) :=
    .inferPi (hNode eCompatPi3) hInfRAB .whnfRefl hEvRAB hB4ab hVRAB_6 hInfEqV .whnfRefl
  have hInfCompat2 : Derives S3.W Δ (.infer .full σ₄a eCompatPi2 (.sort ((Lvl.param pU).imax (Lvl.zero.imax Lvl.zero)))) :=
    .inferPi (hNode eCompatPi2)
      (.inferBound (hNode eB4) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl (.bound (hNode eB4) rfl)
      hB4a (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h) hInfCompat3 .whnfRefl
  have hInfCompat1 : Derives S3.W Δ (.infer .full σ₄ eCompatPi1 (.sort ((Lvl.param pU).imax ((Lvl.param pU).imax (Lvl.zero.imax Lvl.zero))))) :=
    .inferPi (hNode eCompatPi1)
      (.inferBound (hNode eB3) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl (.bound (hNode eB3) rfl)
      hB4 (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h) hInfCompat2 .whnfRefl
  -- `eLiftQuotAR : Quot.{u} α r` under `σ₅`:
  have hQConst5 : Derives S3.W Δ (.infer .full σ₅ eQuotConst (.pi eSortU CEnv.empty eQuotPi1)) :=
    .inferConst (ls := [Lvl.param pU]) (hNode eQuotConst)
      (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lParamU, lZero])
      hDeclQ rfl
      (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩),
        (fun u hu => by simp at hu; subst hu; exact allows_mem hMemU),
        (fun _ j hj => by simp [UniverseArgs.toList, vec1] at hj; subst hj; exact .param rfl hMemU)⟩)
      (.constType hDeclQ rfl empty_isRoot_pU (.pi (hNode eQuotTy) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  have hInfQA5 : Derives S3.W Δ (.infer .full σ₅ eLiftQuotA (.pi eRelPi σ₁ eSortU)) :=
    .appFullUses (dir := true) (hNode eLiftQuotA) hQConst5 .whnfRefl trivial
      (.domPi (.sort (hNode eSortU) (hLvl lParamU) rfl))
      (.inferBound (hNode eB4) rfl (.vNeutral .headRigid .spineNil))
      (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB4) rfl)
      (.instPi (.pi (hNode eQuotPi1) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  have hInfQAR5 : Derives S3.W Δ (.infer .full σ₅ eLiftQuotAR (.sort (Lvl.param pU))) :=
    .appFullUses (dir := true) (hNode eLiftQuotAR) hInfQA5 .whnfRefl trivial
      (.domPi (.pi (hNode eRelPi) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
      (.inferBound (hNode eB3) rfl (.vNeutral .headRigid .spineNil))
      (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB3) rfl)
      (.instPi (.sort (hNode eSortU) (hLvl lParamU) rfl))
  have hEvQAR5 : Derives S3.W Δ (.eval σ₅ eLiftQuotAR vQ) :=
    .app (hNode eLiftQuotAR)
      (.app (hNode eLiftQuotA)
        (.const (ls := List.cons (Lvl.param pU) List.nil) (c := .Opaque) (hNode eQuotConst)
          (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lParamU, lZero])
          (.inl (by simp [World.cls, hDeclQ, classOf, dQuot])) rfl)
        (.bound (hNode eB4) rfl)
        (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩))
      (.bound (hNode eB3) rfl)
      (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩)
  have hVQ5 : CVal.Below 5 vQ := .neutral .const (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .neutral (.rigid (by omega) .sort) fun _ h => nomatch h
    · exact .neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 5) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h)
  have hPi5 : Derives S3.W Δ (.infer .full σ₅ eLiftPi5 (.sort ((Lvl.param pU).imax (Lvl.param pV)))) :=
    .inferPi (hNode eLiftPi5) hInfQAR5 .whnfRefl hEvQAR5 hB5 hVQ5
      (.inferBound (hNode eB3) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl
  have hPi4 : Derives S3.W Δ (.infer .full σ₄ eLiftPi4
      (.sort (((Lvl.param pU).imax ((Lvl.param pU).imax (Lvl.zero.imax Lvl.zero))).imax ((Lvl.param pU).imax (Lvl.param pV))))) :=
    .inferPi (hNode eLiftPi4) hInfCompat1 .whnfRefl
      (.pi (hNode eCompatPi1) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩) hB4 (.pi hB4) hPi5 .whnfRefl
  have hPi3 : Derives S3.W Δ (.infer .full σ₃ eLiftPi3
      (.sort (((Lvl.param pU).imax (Lvl.param pV)).imax (((Lvl.param pU).imax ((Lvl.param pU).imax (Lvl.zero.imax Lvl.zero))).imax ((Lvl.param pU).imax (Lvl.param pV)))))) :=
    .inferPi (hNode eLiftPi3) hInfLiftF .whnfRefl
      (.pi (hNode eLiftF) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩) hB3 (.pi hB3) hPi4 .whnfRefl
  have hPi2 : Derives S3.W Δ (.infer .full σ₂ eLiftPi2 _) :=
    .inferPi (hNode eLiftPi2)
      (.inferSort (hNode eSortV) (hLvl lParamV) (fun _ => ⟨allows_mem hMemV, fun _ => .param rfl hMemV⟩))
      .whnfRefl (.sort (hNode eSortV) (hLvl lParamV) rfl) hB2 .sort hPi3 .whnfRefl
  have hPi1 : Derives S3.W Δ (.infer .full σ₁ eLiftPi1 _) :=
    .inferPi (hNode eLiftPi1) (infer_relPi_ctx S3.W (List.cons pU (List.cons pV List.nil)) hMemU hNode hSrcLvl hLvl eRelPi rfl)
      .whnfRefl (.pi (hNode eRelPi) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩) hB1 (.pi hB1) hPi2 .whnfRefl
  exact .inferPi (hNode eQuotLiftTy)
    (.inferSort (hNode eSortU) (hLvl lParamU) (fun _ => ⟨allows_mem hMemU, fun _ => .param rfl hMemU⟩))
    .whnfRefl (.sort (hNode eSortU) (hLvl lParamU) rfl) (cenv_empty_below 0) .sort hPi1 .whnfRefl

private theorem infer_quotIndTy :
    Derives S4.W (emptyCtx [pU])
      (.infer .full CEnv.empty eQuotIndTy
        (.sort ((Lvl.param pU).succ.imax (((Lvl.param pU).imax ((Lvl.param pU).imax Lvl.zero.succ)).imax
          (((Lvl.param pU).imax Lvl.zero.succ).imax
            (((Lvl.param pU).imax Lvl.zero).imax ((Lvl.param pU).imax Lvl.zero))))))) := by
  let Δ := emptyCtx [pU]
  have hNode : ∀ e, S4.W.node e = wNodes e.val := fun _ => rfl
  have hSrcLvl : ∀ l, S4.W.srcLevel l = wSrcLevels l.val := fun _ => rfl
  have hLvl : ∀ l, S4.W.level l = wLevel l := fun _ => rfl
  have hDeclQ : S4.W.decl nQuot = some dQuot := by simp [S4, mkWorld, decl4, decl3, decl2, nQuot, nQuotMk, nQuotLift]
  have hDeclMk : S4.W.decl nQuotMk = some dQuotMk := by simp [S4, mkWorld, decl4, decl3, nQuotMk, nQuotLift]
  let vα : CVal := .rigidVar 0 (.sort (Lvl.param pU))
  let σ₁ := CEnv.empty.push vα
  let vRel : CVal := .pi eB0 σ₁ eEqPi2
  let vr : CVal := .rigidVar 1 vRel
  let σ₂ := σ₁.push vr
  let vQ : CVal := .neutral (.const nQuot (List.cons (Lvl.param pU) List.nil) .Opaque) (List.cons vα (List.cons vr List.nil))
  let vMot : CVal := .pi eIndQuotAR2 σ₂ eProp
  let vβ : CVal := .rigidVar 2 vMot
  let σ₃ := σ₂.push vβ
  let vMin : CVal := .pi eB2 σ₃ eBetaMk
  let vmk : CVal := .rigidVar 3 vMin
  let σ₄ := σ₃.push vmk
  let vq : CVal := .rigidVar 4 vQ
  let σ₅ := σ₄.push vq
  have hB1 : CEnv.Below 1 σ₁ := cenv_push_below (cenv_empty_below 1) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)
  have hB2 : CEnv.Below 2 σ₂ := cenv_push_below (cenv_push_below (cenv_empty_below 2)
    (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
    (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 2) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h)
  have hB3 : CEnv.Below 3 σ₃ := cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 3)
    (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
    (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 3) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
    (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_push_below (cenv_empty_below 3)
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 3) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h)))) fun _ h => nomatch h)
  have hB4 : CEnv.Below 4 σ₄ := cenv_push_below (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 4)
    (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
    (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 4) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
    (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_push_below (cenv_empty_below 4)
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 4) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h)))) fun _ h => nomatch h))
    (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_push_below (cenv_push_below (cenv_empty_below 4)
      (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 4) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h))
      (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_push_below (cenv_empty_below 4)
        (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h))
        (.neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 4) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h)))) fun _ h => nomatch h)))) fun _ h => nomatch h)
  have hQConstOf : ∀ (σ : CEnv), σ.substOpt = none →
      Derives S4.W Δ (.infer .full σ eQuotConst (.pi eSortU CEnv.empty eQuotPi1)) := fun σ hσ =>
    have hSub : (Lvl.param pU).under σ = Lvl.param pU := by
      funext φ; simp [Lvl.under, CEnv.subst, hσ]
    .inferConst (ls := List.cons (Lvl.param pU) List.nil) (hNode eQuotConst)
      (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lParamU, lZero])
      hDeclQ rfl
      (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩),
        (fun u hu => by simp [hSub] at hu; subst hu; exact allows_param pU),
        (fun _ j hj => by simp [UniverseArgs.toList, vec1] at hj; subst hj; exact .param rfl (by simp [Δ, emptyCtx]))⟩)
      (.constType hDeclQ rfl (by simpa [dQuot, hSub, List.singleton] using empty_isRoot_pU) (.pi (hNode eQuotTy) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  have hInfQAR2 : Derives S4.W Δ (.infer .full σ₂ eIndQuotAR2 (.sort (Lvl.param pU))) :=
    .appFullUses (dir := true) (hNode eIndQuotAR2)
      (.appFullUses (dir := true) (hNode eIndQuotA2) (hQConstOf σ₂ rfl) .whnfRefl trivial
        (.domPi (.sort (hNode eSortU) (hLvl lParamU) rfl))
        (.inferBound (hNode eB1) rfl (.vNeutral .headRigid .spineNil))
        (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB1) rfl)
        (.instPi (.pi (hNode eQuotPi1) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩)))
      .whnfRefl trivial
      (.domPi (.pi (hNode eRelPi) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
      (.inferBound (hNode eB0) rfl (.vNeutral .headRigid .spineNil))
      (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB0) rfl)
      (.instPi (.sort (hNode eSortU) (hLvl lParamU) rfl))
  have hEvQAR2 : Derives S4.W Δ (.eval σ₂ eIndQuotAR2 vQ) :=
    .app (hNode eIndQuotAR2)
      (.app (hNode eIndQuotA2)
        (.const (ls := List.cons (Lvl.param pU) List.nil) (c := .Opaque) (hNode eQuotConst)
          (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lParamU, lZero])
          (.inl (by simp [World.cls, hDeclQ, classOf, dQuot])) rfl)
        (.bound (hNode eB1) rfl)
        (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩))
      (.bound (hNode eB0) rfl)
      (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩)
  have hVQ2 : CVal.Below 2 vQ := .neutral .const (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .neutral (.rigid (by omega) .sort) fun _ h => nomatch h
    · exact .neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 2) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h)
  have hInfMotive : Derives S4.W Δ (.infer .full σ₂ eIndMotive (.sort ((Lvl.param pU).imax Lvl.zero.succ))) :=
    .inferPi (hNode eIndMotive) hInfQAR2 .whnfRefl hEvQAR2 hB2 hVQ2
      (.inferSort (hNode eProp) (hLvl lZero) (fun _ => ⟨allows_zero (List.cons pU List.nil), fun _ => .zero (hSrcLvl lZero)⟩))
      .whnfRefl
  -- `eIndMinor : (a : α) → β (Quot.mk.{u} α r a)` under `σ₃`:
  let va : CVal := .rigidVar 3 vα
  let σ₃a := σ₃.push va
  have hInfMkARA : Derives S4.W Δ (.infer .full σ₃a eMkARA vQ) := by
    have hMkConst : Derives S4.W Δ (.infer .full σ₃a eQuotMkConst (.pi eSortU CEnv.empty eQuotMkPi1)) :=
      .inferConst (ls := [Lvl.param pU]) (hNode eQuotMkConst)
        (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lParamU, lZero])
        hDeclMk rfl
        (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩),
          (fun u hu => by simp at hu; subst hu; exact allows_param pU),
          (fun _ j hj => by simp [UniverseArgs.toList, vec1] at hj; subst hj; exact .param rfl (by simp [Δ, emptyCtx]))⟩)
        (.constType hDeclMk rfl empty_isRoot_pU (.pi (hNode eQuotMkTy) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
    have hInfMkA : Derives S4.W Δ (.infer .full σ₃a eMkA (.pi eRelPi σ₁ eQuotMkPi2)) :=
      .appFullUses (dir := true) (hNode eMkA) hMkConst .whnfRefl trivial
        (.domPi (.sort (hNode eSortU) (hLvl lParamU) rfl))
        (.inferBound (hNode eB3) rfl (.vNeutral .headRigid .spineNil))
        (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB3) rfl)
        (.instPi (.pi (hNode eQuotMkPi1) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
    have hInfMkAR : Derives S4.W Δ (.infer .full σ₃a eMkAR (.pi eB1 σ₂ eQuotAR)) :=
      .appFullUses (dir := true) (hNode eMkAR) hInfMkA .whnfRefl trivial
        (.domPi (.pi (hNode eRelPi) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
        (.inferBound (hNode eB2) rfl (.vNeutral .headRigid .spineNil))
        (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB2) rfl)
        (.instPi (.pi (hNode eQuotMkPi2) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
    have hEvQuotAR : Derives S4.W Δ (.eval (σ₂.push va) eQuotAR vQ) :=
      .app (hNode eQuotAR)
        (.app (hNode eQuotA)
          (.const (ls := List.cons (Lvl.param pU) List.nil) (c := .Opaque) (hNode eQuotConst)
            (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lParamU, lZero])
            (.inl (by simp [World.cls, hDeclQ, classOf, dQuot])) rfl)
          (.bound (hNode eB2) rfl)
          (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩))
        (.bound (hNode eB1) rfl)
        (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩)
    exact .appFullUses (dir := true) (hNode eMkARA) hInfMkAR .whnfRefl trivial
      (.domPi (.bound (hNode eB1) rfl))
      (.inferBound (hNode eB0) rfl (.vNeutral .headRigid .spineNil))
      (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB0) rfl)
      (.instPi hEvQuotAR)
  have hEvMkARA : Derives S4.W Δ (.eval σ₃a eMkARA (.neutral (.const nQuotMk (List.cons (Lvl.param pU) List.nil) .QuotMk) (List.cons vα (List.cons vr (List.cons va List.nil))))) :=
    .app (hNode eMkARA)
      (.app (hNode eMkAR)
        (.app (hNode eMkA)
          (.const (ls := List.cons (Lvl.param pU) List.nil) (c := .QuotMk) (hNode eQuotMkConst)
            (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lParamU, lZero])
            (.inl (by simp [World.cls, hDeclMk, classOf, dQuotMk])) rfl)
          (.bound (hNode eB3) rfl)
          (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩))
        (.bound (hNode eB2) rfl)
        (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩))
      (.bound (hNode eB0) rfl)
      (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩)
  have hInfBetaMk : Derives S4.W Δ (.infer .full σ₃a eBetaMk (.sort Lvl.zero)) :=
    .appFullUses (dir := true) (hNode eBetaMk)
      (.inferBound (hNode eB1) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl trivial
      (.domPi hEvQAR2) hInfMkARA (fun _ => .convRefl) (fun h => by cases h) hEvMkARA
      (.instPi (.sort (hNode eProp) (hLvl lZero) rfl))
  have hInfMinor : Derives S4.W Δ (.infer .full σ₃ eIndMinor (.sort ((Lvl.param pU).imax Lvl.zero))) :=
    .inferPi (hNode eIndMinor)
      (.inferBound (hNode eB2) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl (.bound (hNode eB2) rfl)
      hB3 (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h) hInfBetaMk .whnfRefl
  have hInfQAR4 : Derives S4.W Δ (.infer .full σ₄ eIndQuotAR4 (.sort (Lvl.param pU))) :=
    .appFullUses (dir := true) (hNode eIndQuotAR4)
      (.appFullUses (dir := true) (hNode eIndQuotA4) (hQConstOf σ₄ rfl) .whnfRefl trivial
        (.domPi (.sort (hNode eSortU) (hLvl lParamU) rfl))
        (.inferBound (hNode eB3) rfl (.vNeutral .headRigid .spineNil))
        (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB3) rfl)
        (.instPi (.pi (hNode eQuotPi1) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩)))
      .whnfRefl trivial
      (.domPi (.pi (hNode eRelPi) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
      (.inferBound (hNode eB2) rfl (.vNeutral .headRigid .spineNil))
      (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB2) rfl)
      (.instPi (.sort (hNode eSortU) (hLvl lParamU) rfl))
  have hEvQAR4 : Derives S4.W Δ (.eval σ₄ eIndQuotAR4 vQ) :=
    .app (hNode eIndQuotAR4)
      (.app (hNode eIndQuotA4)
        (.const (ls := List.cons (Lvl.param pU) List.nil) (c := .Opaque) (hNode eQuotConst)
          (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lParamU, lZero])
          (.inl (by simp [World.cls, hDeclQ, classOf, dQuot])) rfl)
        (.bound (hNode eB3) rfl)
        (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩))
      (.bound (hNode eB2) rfl)
      (.neutralApp ⟨(fun ⟨_, _, _, _, h, _, _⟩ => by cases h), (fun _ _ _ h _ _ => by cases h)⟩)
  have hVQ4 : CVal.Below 4 vQ := .neutral .const (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .neutral (.rigid (by omega) .sort) fun _ h => nomatch h
    · exact .neutral (.rigid (by omega) (.pi (cenv_push_below (cenv_empty_below 4) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)))) fun _ h => nomatch h)
  have hInfBetaQ : Derives S4.W Δ (.infer .full σ₅ eBetaQ (.sort Lvl.zero)) :=
    .appFullUses (dir := true) (hNode eBetaQ)
      (.inferBound (hNode eB2) rfl (.vNeutral .headRigid .spineNil)) .whnfRefl trivial
      (.domPi hEvQAR2)
      (.inferBound (hNode eB0) rfl (.vNeutral .headRigid .spineNil))
      (fun _ => .convRefl) (fun h => by cases h) (.bound (hNode eB0) rfl)
      (.instPi (.sort (hNode eProp) (hLvl lZero) rfl))
  have hPi4 : Derives S4.W Δ (.infer .full σ₄ eIndPi4 (.sort ((Lvl.param pU).imax Lvl.zero))) :=
    .inferPi (hNode eIndPi4) hInfQAR4 .whnfRefl hEvQAR4 hB4 hVQ4 hInfBetaQ .whnfRefl
  have hPi3 : Derives S4.W Δ (.infer .full σ₃ eIndPi3
      (.sort (((Lvl.param pU).imax Lvl.zero).imax ((Lvl.param pU).imax Lvl.zero)))) :=
    .inferPi (hNode eIndPi3) hInfMinor .whnfRefl
      (.pi (hNode eIndMinor) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩) hB3 (.pi hB3) hPi4 .whnfRefl
  have hPi2 : Derives S4.W Δ (.infer .full σ₂ eIndPi2 _) :=
    .inferPi (hNode eIndPi2) hInfMotive .whnfRefl
      (.pi (hNode eIndMotive) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩) hB2 (.pi hB2) hPi3 .whnfRefl
  have hPi1 : Derives S4.W Δ (.infer .full σ₁ eIndPi1 _) :=
    .inferPi (hNode eIndPi1) (infer_relPi S4.W hNode hSrcLvl hLvl eRelPi rfl)
      .whnfRefl (.pi (hNode eRelPi) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩) hB1 (.pi hB1) hPi2 .whnfRefl
  exact .inferPi (hNode eQuotIndTy)
    (.inferSort (hNode eSortU) (hLvl lParamU) (fun _ => ⟨allows_param pU, fun _ => .param rfl (by simp [emptyCtx])⟩))
    .whnfRefl (.sort (hNode eSortU) (hLvl lParamU) rfl) (cenv_empty_below 0) .sort hPi1 .whnfRefl

private def eqOpenCert : IndOpenCert S0n.W where
  Δ := emptyCtx [pU]
  hnd := List.nodup_singleton pU
  huns := rfl
  σ := CEnv.empty.push (.rigidVar 0 (.sort (Lvl.param pU)))
  d := 1
  hσB := cenv_push_below (cenv_empty_below 1) (.neutral (.rigid (by omega) .sort) fun _ h => nomatch h)
  hσNoSub := rfl
  e := eEqPi1
  τ := .sort ((Lvl.param pU).imax ((Lvl.param pU).imax Lvl.zero.succ))
  hInf := infer_relPi S0n.W (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) eEqPi1 rfl

private def tr0 : RawOpTrace S0 S0n :=
  RawOpTrace.snocFlagged (.nil S0) (fun _ => False) (fun _ _ h => h.elim) (fun _ => rfl)
    mono00n ⟨rfl, rfl, rfl⟩

private theorem eq_block_map {ζ₁ ζ₂ : Sigs} (f : ζ₁ ⟶ ζ₂) :
    Inductive.map f (Metalean.Eq.block (ζ := ζ₁)) = Metalean.Eq.block (ζ := ζ₂) := by
  unfold Inductive.map Metalean.Eq.block
  congr 1
  · funext s c; fin_cases s; fin_cases c
    unfold Metalean.Eq.ctorDecl Ctor.map
    congr 1
    · funext j; exact Fin.elim0 j
    · funext j; exact Fin.elim0 j
  · funext a; exact Fin.elim0 a

private theorem inv_denotes_pi {L : LogicalWorld} {ps : List U32} {hps : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele L.ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e d b : U32} {t : Expr L.ζ ps.length n}
    (hnd : L.nodes e.val = some (.Pi d b))
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hps Ξ φ e t) :
    ∃ (dt : Expr L.ζ ps.length n) (bt : Expr L.ζ ps.length (n + 1)),
      t = .forallE dt bt ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hps Ξ φ d dt ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hps (Ξ.snocVar dt) (liftFree φ) b bt := by
  cases h with
  | pi h1 hd hb => rw [hnd] at h1; cases h1; exact ⟨_, _, rfl, hd, hb⟩
  | bound _ h1 | free h1 _ | sort h1 _ | const h1 _ _ _ _ | app h1 _ _ | lam h1 _ _
  | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ _ => rw [hnd] at h1; cases h1

private theorem inv_denotes_app {L : LogicalWorld} {ps : List U32} {hps : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele L.ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e f a : U32} {t : Expr L.ζ ps.length n}
    (hnd : L.nodes e.val = some (.App f a))
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hps Ξ φ e t) :
    ∃ (ft at_ : Expr L.ζ ps.length n),
      t = .app ft at_ ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hps Ξ φ f ft ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hps Ξ φ a at_ := by
  cases h with
  | app h1 hf ha => rw [hnd] at h1; cases h1; exact ⟨_, _, rfl, hf, ha⟩
  | bound _ h1 | free h1 _ | sort h1 _ | const h1 _ _ _ _ | pi h1 _ _ | lam h1 _ _
  | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ _ => rw [hnd] at h1; cases h1

private theorem inv_denotes_bound {L : LogicalWorld} {ps : List U32} {hps : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele L.ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e idx : U32} {t : Expr L.ζ ps.length n}
    (hnd : L.nodes e.val = some (.Bound idx))
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hps Ξ φ e t) :
    ∃ (hlt : idx.val < n), t = .var ⟨n - 1 - idx.val, by omega⟩ := by
  cases h with
  | bound hlt h1 => rw [hnd] at h1; cases h1; exact ⟨hlt, rfl⟩
  | free h1 _ | sort h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _ | lam h1 _ _
  | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ _ => rw [hnd] at h1; cases h1

private theorem inv_denotes_sortParam {L : LogicalWorld} {ps : List U32} {hps : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele L.ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e l p : U32} {j₀ : Fin ps.length} {t : Expr L.ζ ps.length n}
    (hnd : L.nodes e.val = some (.«Sort» l))
    (hsl : L.srcLevels l.val = some (.Param p))
    (huniq : ∀ j : Fin ps.length, ps[j.val] = p → j = j₀)
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hps Ξ φ e t) :
    t = .sort (.param j₀) := by
  cases h with
  | sort h1 hu =>
    rw [hnd] at h1; cases h1
    obtain ⟨lv, hlv, rfl⟩ := hu
    cases hlv with
    | param hs hj =>
      rw [hsl] at hs; cases hs
      have hjeq := huniq _ hj
      subst hjeq; rfl
    | zero hs | succ hs _ | max hs _ _ | imax hs _ _ => rw [hsl] at hs; cases hs
  | bound _ h1 | free h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _ | lam h1 _ _
  | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ _ => rw [hnd] at h1; cases h1

private theorem inv_denotes_sortU {L : LogicalWorld} {hps : (List.cons pU List.nil).Nodup}
    {n m : Nat} {Ξ : LocalTele L.ζ (List.cons pU List.nil).length n m} {φ : U32 → Option (Var n)}
    {t : Expr L.ζ (List.cons pU List.nil).length n}
    (hnd : L.nodes eSortU.val = some (.«Sort» lParamU))
    (hsl : L.srcLevels lParamU.val = some (.Param pU))
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels (List.cons pU List.nil) hps Ξ φ eSortU t) :
    t = .sort (.param 0) :=
  inv_denotes_sortParam (j₀ := ⟨0, by decide⟩) hnd hsl
    (fun j _ => Fin.ext (by have := j.isLt; simp at this; dsimp; omega)) h

private theorem inv_denotes_prop {L : LogicalWorld} {ps : List U32} {hps : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele L.ζ ps.length n m} {φ : U32 → Option (Var n)}
    {t : Expr L.ζ ps.length n}
    (hnd : L.nodes eProp.val = some (.«Sort» lZero))
    (hsl : L.srcLevels lZero.val = some .Zero)
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hps Ξ φ eProp t) :
    t = .sort .zero := by
  cases h with
  | sort h1 hu =>
    rw [hnd] at h1; cases h1
    obtain ⟨lv, hlv, rfl⟩ := hu
    cases hlv with
    | zero _ => rfl
    | param hs _ | succ hs _ | max hs _ _ | imax hs _ _ => rw [hsl] at hs; cases hs
  | bound _ h1 | free h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _ | lam h1 _ _
  | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ _ => rw [hnd] at h1; cases h1

private theorem inv_denotes_quotConst {L : LogicalWorld} {ps : List U32} {hps : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele L.ζ ps.length n m} {φ : U32 → Option (Var n)}
    {ηq : Head L.ζ .quot} {j₀ : Fin ps.length} {t : Expr L.ζ ps.length n}
    (hnd : L.nodes eQuotConst.val = some (.Const nQuot (some (vec1 lParamU))))
    (hsl : L.srcLevels lParamU.val = some (.Param pU))
    (huniq : ∀ j : Fin ps.length, ps[j.val] = pU → j = j₀)
    (hQRes : L.B.resolve nQuot = some occQuot)
    (hQCo : L.B.coord occQuot = some (.quotTy ηq))
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hps Ξ φ eQuotConst t) :
    t = (HeadSpec.term {
      arity := 2,
      tele := #t[.sort (.param j₀ : Level ps.length), Quot.relType (.var ⟨0, by omega⟩)],
      body := .quot ηq (.param j₀) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
      ret := .sort (.param j₀) }).wkClosed := by
  cases h with
  | const h1 hr hc hus hden =>
    rw [hnd] at h1; cases h1
    rw [hQRes] at hr; cases hr
    rw [hQCo] at hc; cases hc
    simp only [UniverseArgs.toList, vec1] at hus
    cases hus with
    | cons hu1 hus' =>
      cases hus'
      obtain ⟨lv, hlv, rfl⟩ := hu1
      cases hlv with
      | param hs hj =>
        rw [hsl] at hs; cases hs
        have hjeq := huniq _ hj; subst hjeq
        simp only [denoteCoord, quotHeadSpec] at hden
        cases hden; rfl
      | zero hs | succ hs _ | max hs _ _ | imax hs _ _ => rw [hsl] at hs; cases hs
  | bound _ h1 | free h1 _ | sort h1 _ | app h1 _ _ | pi h1 _ _ | lam h1 _ _
  | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ _ => rw [hnd] at h1; cases h1

private theorem inv_denotes_eqConstV {L : LogicalWorld} {hps : (List.cons pU (List.cons pV List.nil)).Nodup}
    {n m : Nat} {Ξ : LocalTele L.ζ (List.cons pU (List.cons pV List.nil)).length n m} {φ : U32 → Option (Var n)}
    {ηeq : Head L.ζ (.inductive Eq.sig)} {t : Expr L.ζ (List.cons pU (List.cons pV List.nil)).length n}
    (hnd : L.nodes eEqV.val = some (.Const nEq (some (vec1 lParamV))))
    (hsl : L.srcLevels lParamV.val = some (.Param pV))
    (hERes : L.B.resolve nEq = some occEq)
    (hECo : L.B.coord occEq = some (.ind ηeq ⟨0, by decide⟩))
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels (List.cons pU (List.cons pV List.nil)) hps Ξ φ eEqV t) :
    t = (indHeadSpec L.E ηeq ⟨0, by decide⟩ (fun _ => .param ⟨1, by decide⟩)).term.wkClosed := by
  cases h with
  | const h1 hr hc hus hden =>
    rw [hnd] at h1; cases h1
    rw [hERes] at hr; cases hr
    rw [hECo] at hc; cases hc
    simp only [UniverseArgs.toList, vec1] at hus
    cases hus with
    | cons hu1 hus' =>
      cases hus'
      obtain ⟨lv, hlv, rfl⟩ := hu1
      cases hlv with
      | param hs hj =>
        rw [hsl] at hs; cases hs
        rename_i j
        have hj1 : j = ⟨1, by decide⟩ := by
          fin_cases j
          · simp [pU, pV] at hj
          · rfl
        subst hj1
        simp only [denoteCoord, listToFinFun, List.length_cons, List.length_nil, ↓reduceDIte, Option.map_some] at hden
        cases hden
        congr 1; congr 1; congr 1; funext i; fin_cases i; rfl
      | zero hs | succ hs _ | max hs _ _ | imax hs _ _ => rw [hsl] at hs; cases hs
  | bound _ h1 | free h1 _ | sort h1 _ | app h1 _ _ | pi h1 _ _ | lam h1 _ _
  | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ _ => rw [hnd] at h1; cases h1

private theorem inv_denotes_quotMkConst {L : LogicalWorld} {hps : (List.cons pU List.nil).Nodup}
    {n m : Nat} {Ξ : LocalTele L.ζ (List.cons pU List.nil).length n m} {φ : U32 → Option (Var n)}
    {ηq : Head L.ζ .quot} {t : Expr L.ζ (List.cons pU List.nil).length n}
    (hnd : L.nodes eQuotMkConst.val = some (.Const nQuotMk (some (vec1 lParamU))))
    (hsl : L.srcLevels lParamU.val = some (.Param pU))
    (hMkRes : L.B.resolve nQuotMk = some occQuotMk)
    (hMkCo : L.B.coord occQuotMk = some (.quotMk ηq))
    (h : ExprDenotes L.E .all L.B L.nodes L.srcLevels (List.cons pU List.nil) hps Ξ φ eQuotMkConst t) :
    t = (HeadSpec.term {
      arity := 3,
      tele := #t[.sort (.param 0 : Level 1), Quot.relType (.var ⟨0, by omega⟩), .var ⟨0, by omega⟩],
      body := .quotMk ηq (.param 0) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩),
      ret := .quot ηq (.param 0) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) }).wkClosed := by
  cases h with
  | const h1 hr hc hus hden =>
    rw [hnd] at h1; cases h1
    rw [hMkRes] at hr; cases hr
    rw [hMkCo] at hc; cases hc
    simp only [UniverseArgs.toList, vec1] at hus
    cases hus with
    | cons hu1 hus' =>
      cases hus'
      obtain ⟨lv, hlv, rfl⟩ := hu1
      cases hlv with
      | param hs hj =>
        rw [hsl] at hs; cases hs
        rename_i j
        have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; simp at this; dsimp; omega)
        subst hj0
        simp only [denoteCoord, quotHeadSpec] at hden
        cases hden; rfl
      | zero hs | succ hs _ | max hs _ _ | imax hs _ _ => rw [hsl] at hs; cases hs
  | bound _ h1 | free h1 _ | sort h1 _ | app h1 _ _ | pi h1 _ _ | lam h1 _ _
  | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ _ => rw [hnd] at h1; cases h1

private def tr1 : RawOpTrace S0 S1 :=
  RawOpTrace.snocInductive tr0 Eq.sig eqRows
    (by decide) (by simp [eqRows, nEq, nEqRefl]) (by simp [eqRows, occEq, occEqRefl]) (by simp [eqRows])
    (fun r hr => by
      simp only [eqRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        exact ⟨⟨rfl, rfl⟩, List.nodup_singleton pU, by simp [S1, mkWorld, decl1, nEq, nEqRefl],
          by simp [S1, resOcc1, nEq, nEqRefl]⟩)
    (fun r hr s c hrc => by
      simp only [eqRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · cases hrc
      · exact ⟨nEq, 2#usize, 0#usize, rfl⟩)
    (fun r hr _ _ hk => by
      simp only [eqRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> cases hk)
    (fun _ _ => nofun) (fun _ _ _ _ hauth => hauth.elim)
    (by have hP : (fun n => ∃ r ∈ eqRows, r.1 = n) = (fun n => n = nEq ∨ n = nEqRefl) := by funext n; simp [eqRows, eq_comm]
        rw [hP]; exact mono01)
    (some (nEq, occEq))
    ⟨rfl, rfl, fun nE oE => by simp [S1, S0n, eqAt1, eq_comm]⟩
    (fun r hr hEx => by
      simp only [eqRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨emptyCtx [pU], _, _, (fun _ => rfl), rfl, rfl, infer_eqTy, .whnfRefl⟩
      · rcases hEx with ⟨_, h⟩; cases h)
    (List.cons eqOpenCert List.nil)
    (fun W₁_cur W₂_cur L₀ _ _ hNodes hSrc _ _ _ _ hOpenEx =>
      -- Actively consume the universe-polymorphic `IndOpenCertSound` on `eqOpenCert` (`Δ.params = [pU]`, `d = 1`)
      -- to construct the `InductiveBlockWF` parameter and index typing directly from the open certificate:
      have hEqBlockWF : InductiveBlockWF L₀.E (Metalean.Eq.block (ζ := L₀.ζ)) := by
        obtain ⟨S_d, hOpen⟩ := hOpenEx
        let L_ps : LogicalWorld :=
          LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B L₀.nodes L₀.srcLevels (List.cons pU List.nil) (List.nodup_singleton pU) false false
        let Γ₁ : Metalean.Ctx L₀.ζ 1 0 1 := #t[.sort (.param 0)]
        let ρ₁ : VarMap L₀.ζ 1 1 := ⟨fun i => if i = 0 then some ⟨0, by decide⟩ else none, fun _ => none⟩
        let Ξ₁ : LocalTele L₀.ζ 1 1 1 := LocalTele.nil.snocVar (.sort (.param 0))
        have hΓ₁ : L₀.E[Γ₁] ⊢ ok := Tele.Forall.snoc .nil ⟨_, .sortDF⟩
        have hCtxEq : CtxEquiv L₀.E Ξ₁.toCtx Γ₁ := .snoc .nil (Relation.TransGen.single ⟨_, .sortDF⟩)
        have hSubEq : SubstEquiv L₀.E Γ₁ Subst.id Ξ₁.letSubst := fun v => Or.inl (by fin_cases v; rfl)
        have hRigidB : RigidDomBelow ρ₁.rigid 1 := fun lvl h => by
          simp only [ρ₁] at h; split at h <;> simp_all
        have hLocOK : LocalsOK W₁_cur L_ps Γ₁ ρ₁ (maskCtx W₁_cur S_d (fun _ => True) (emptyCtx (List.cons pU List.nil))).locals :=
          ⟨fun _ _ h => by simp [maskCtx, emptyCtx] at h, fun _ _ _ h => by simp [maskCtx, emptyCtx] at h⟩
        have hFreeA : FreeMapAgrees ρ₁.loc (fun _ => none) Subst.id :=
          ⟨(fun _ _ h => by cases h), (fun _ _ h => by simp [ρ₁] at h)⟩
        have hCEnv : CEnvRepOn W₁_cur L_ps Γ₁ ρ₁ (maskEnv W₁_cur S_d (fun _ => True) eqOpenCert.σ)
            (List.cons pU List.nil) (List.nodup_singleton pU) 1 Level.param Subst.id (fun i => ¬ Avoids W₁_cur eEqPi1 i) := by
          refine ⟨(fun ν φ hmatch i => by fin_cases i; exact hmatch ⟨0, Nat.zero_lt_one⟩),
            (fun v => ⟨.sort (.param 0), by
              fin_cases v
              simpa [L_ps, Γ₁, Subst.id, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₁.var ⟨0, by decide⟩⟩),
            (fun j v hv => by
              cases j with
              | zero => decide
              | succ j' =>
                simp only [eqOpenCert, maskEnv, maskCells, CEnv.push, CEnv.empty, CEnv.cell, CEnv.cells,
                  List.getElem?_cons_succ, List.getElem?_nil, Option.join] at hv
                cases hv),
            (fun i hi _ => by
              have hi0 : i = 0 := by omega
              subst hi0
              refine ⟨.rigidVar 0 (.sort (Lvl.param pU)),
                by simp [eqOpenCert, maskEnv, maskCells, CEnv.push, CEnv.empty, CEnv.cell, CEnv.cells]; exact ⟨⟨trivial, trivial⟩, rfl⟩, ?_⟩
              exact .neutral (args' := List.nil) (.rigid (by simp [ρ₁]) (by simpa [L_ps, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using
                (RepC.sort (W := W₁_cur) (L := L_ps) (Γ := Γ₁) (ρ := ρ₁) (fun ν φ hmatch => hmatch ⟨0, Nat.zero_lt_one⟩)))) rfl (fun _ hi => by cases hi))⟩
        obtain ⟨_, _, e', T', hDenE', _, _, hTyE', _⟩ :=
          hOpen eqOpenCert List.mem_cons_self Γ₁ ρ₁ Ξ₁ (fun _ => none) Subst.id
            hΓ₁ hCtxEq hSubEq hRigidB hLocOK hFreeA hCEnv
        have he'Eq : e' = .forallE (.var ⟨0, by omega⟩) (.forallE (.var ⟨0, by omega⟩) (.sort .zero)) := by
          obtain ⟨d2, b2, rfl, hd2, hb2⟩ := inv_denotes_pi (d := eB0) (b := eEqPi2) (by rw [hNodes]; rfl) hDenE'
          obtain ⟨d3, b3, rfl, hd3, hb3⟩ := inv_denotes_pi (d := eB1) (b := eProp) (by rw [hNodes]; rfl) hb2
          obtain ⟨_, hB2⟩ := inv_denotes_bound (idx := 0#u32) (by rw [hNodes]; rfl) hd2
          obtain ⟨_, hB3⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hNodes]; rfl) hd3
          have hP := inv_denotes_prop (by rw [hNodes]; rfl) (by rw [hSrc]; rfl) hb3
          rw [hB2, hB3, hP]; rfl
        have hId : Expr.subst Subst.id e' = e' := Expr.subst_id e'
        have hTyE'' : L₀.E[Γ₁] ⊢ e' : T' := by
          dsimp only [L_ps, eqOpenCert, emptyCtx] at hTyE'
          exact hId ▸ hTyE'
        have hTyPi : L₀.E[Γ₁] ⊢ .forallE (.var ⟨0, by omega⟩) (.forallE (.var ⟨0, by omega⟩) (.sort .zero)) : T' :=
          he'Eq ▸ hTyE''
        have ⟨⟨u₁, hDom1⟩, ⟨_, hBody1⟩⟩ := hTyPi.forallE_inv
        have ⟨⟨u₂, hDom2⟩, _⟩ := hBody1.forallE_inv
        refine ⟨.snoc (.snoc .nil ⟨.succ (.param 0), trivial, .sortDF⟩) ⟨u₁, trivial, hDom1⟩,
          fun ⟨s, hs⟩ => match s, hs with | 0, _ => .snoc .nil ⟨u₂, trivial, hDom2⟩,
          fun ⟨s, hs⟩ ⟨c, hc⟩ => match s, hs, c, hc with
            | 0, _, 0, _ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f,
                fun ⟨i, hi⟩ => match i, hi with
                  | 0, _ => .var (v := ⟨1, by dsimp [Eq.sig, Eq.ctorSig]; omega⟩) (.var (v := (0 : Var 2)) .sortDF)⟩,
          fun a => Fin.elim0 a⟩
      ⟨Metalean.Eq.block, decEq, hEqBlockWF,
       propProjMotiveOKMapStable_of_not_single_unindexed Metalean.Eq.block
         (fun s _ hEmpty _ => by fin_cases s; exact hEmpty.elim ⟨0, by decide⟩),
       (fun nE oE h => by
         cases h; exact ⟨rfl, dEq, List.mem_cons_self, rfl⟩),
       fun hRoleInj hBlock => by
         let B₁ := extendBindingSnocInd L₀.B Metalean.Eq.block decEq emptyGen W₂_cur eqRows hRoleInj
         let E₁ := L₀.E.snoc (.inductive Metalean.Eq.block)
         have hE₁ : EnvWF E₁ := .snoc L₀.hE (.inductive hBlock)
         have hResEq : B₁.resolve nEq = some occEq := by
           dsimp only [B₁, extendBindingSnocInd, lookupNewOcc, eqRows]; simp
         have hResRefl : B₁.resolve nEqRefl = some occEqRefl := by
           dsimp only [B₁, extendBindingSnocInd, lookupNewOcc, eqRows]; simp [nEq, nEqRefl]
         have hCoEq : B₁.coord occEq = some (.ind .here ⟨0, by decide⟩) := by
           dsimp only [B₁, extendBindingSnocInd, lookupNewRole, eqRows]; simp; rfl
         have hCoRefl : B₁.coord occEqRefl = some (.ctor .here ⟨0, by decide⟩ ⟨0, by decide⟩) := by
           dsimp only [B₁, extendBindingSnocInd, lookupNewRole, eqRows]; simp [occEq, occEqRefl]; rfl
         have hDenEq : ∀ {ℓ : Nat} (l : Level ℓ),
             denoteCoord E₁ B₁ (.ind .here ⟨0, by decide⟩) (List.cons l List.nil) =
               some (indHeadSpec E₁ .here ⟨0, by decide⟩ (fun _ => l)).term := by
           intro ℓ l; dsimp only [denoteCoord, listToFinFun]
           simp only [List.length_cons, List.length_nil, ↓reduceDIte, Option.map_some]
           congr 1; congr 1; congr 1; funext i; fin_cases i; rfl
         have hDenRefl : ∀ {ℓ : Nat} (l : Level ℓ),
             denoteCoord E₁ B₁ (.ctor .here ⟨0, by decide⟩ ⟨0, by decide⟩) (List.cons l List.nil) =
               some (ctorHeadSpec E₁ .here ⟨0, by decide⟩ ⟨0, by decide⟩ (fun _ => l) (Perm.id 0) .nil).term := by
           intro ℓ l; dsimp only [denoteCoord]
           have hdec : B₁.indDecor .here = some decEq := rfl
           have hlf : listToFinFun (List.cons l List.nil) 1 = some (fun _ => l) := by
             unfold listToFinFun; simp only [List.length_cons, List.length_nil, ↓reduceDIte]
             congr 1; funext i; fin_cases i; rfl
           simp only [hdec, hlf, Option.bind_eq_bind, Option.bind_some, pure, decEq]
           rfl
         refine ⟨?_, ?_, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
           (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
         · -- `IndFormerRowPost` for `Eq`
           intro r hr s hrs lv ty₀ hDenTy₀ _
           simp only [eqRows, List.mem_cons, List.not_mem_nil, or_false] at hr
           rcases hr with rfl | rfl
           · cases hrs
             let uP : Level 1 := .param 0
             let tyEq : Expr L₀.ζ 1 0 :=
               .forallE (.sort uP) (.forallE (.var ⟨0, by omega⟩) (.forallE (.var ⟨0, by omega⟩) (.sort .zero)))
             have hTyEq : ty₀ = tyEq := by
               obtain ⟨d1, b1, rfl, hd1, hb1⟩ := inv_denotes_pi (d := eSortU) (b := eEqPi1) (by rw [hNodes]; rfl) hDenTy₀
               obtain ⟨d2, b2, rfl, hd2, hb2⟩ := inv_denotes_pi (d := eB0) (b := eEqPi2) (by rw [hNodes]; rfl) hb1
               obtain ⟨d3, b3, rfl, hd3, hb3⟩ := inv_denotes_pi (d := eB1) (b := eProp) (by rw [hNodes]; rfl) hb2
               have hS := inv_denotes_sortU (by rw [hNodes]; rfl) (by rw [hSrc]; rfl) hd1
               obtain ⟨_, hB2⟩ := inv_denotes_bound (idx := 0#u32) (by rw [hNodes]; rfl) hd2
               obtain ⟨_, hB3⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hNodes]; rfl) hd3
               have hP := inv_denotes_prop (by rw [hNodes]; rfl) (by rw [hSrc]; rfl) hb3
               rw [hS, hB2, hB3, hP]; rfl
             subst hTyEq
             refine ⟨(fun {ℓ} ls hlen => by
               cases ls with
               | nil => cases hlen
               | cons l rest =>
                 cases rest with
                 | cons _ _ => cases hlen
                 | nil =>
                   have ⟨hTele, hBody⟩ := indHeadSpec_wf (E := E₁) (η := .here) (s := ⟨0, by decide⟩) (ls := fun _ => l) hE₁
                   have ht := HeadSpec.term_hasType (Γ := .nil) (indHeadSpec E₁ .here ⟨0, by decide⟩ (fun _ => l)) hTele hBody
                   refine ⟨_, hDenEq l, ?_⟩
                   have hEqT : (indHeadSpec E₁ .here ⟨0, by decide⟩ (fun _ => l)).type =
                       (tyEq.map (.step .refl)){fun i : Param 1 => (List.cons l List.nil : List (Level ℓ))[i.val]'(by have := i.isLt; omega)} := by
                     simp only [indHeadSpec, HeadSpec.type, E₁, Env.get, Entry.map, eq_block_map, Entry.block,
                       Metalean.Eq.block, Inductive.argTele, Ctx.pi, tyEq, uP, Expr.map]
                     rfl
                   rw [Expr.wkClosed, Expr.wkClosed, hEqT] at ht
                   exact ht),
               (fun _ _ _ _ _ _ _ _ _ hk => by
                 cases hk
                 refine ⟨rfl, rfl, rfl,
                   ⟨rfl, fun j hj => by
                     have hj0 : j = 0 := by simp [vec1] at hj; omega
                     subst hj0; exact ⟨occEqRefl, hResRefl, hCoRefl⟩⟩,
                   (fun _ => ⟨rfl, fun s c => by fin_cases s; fin_cases c; rfl⟩),
                   (fun c => by fin_cases c; exact fun f => Fin.elim0 f),
                   (fun hne => (hne rfl).elim),
                   ⟨Lvl.zero, rfl, .zero rfl, .zero⟩⟩),
               (fun _ _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk), (fun _ hk => by cases hk)⟩
           · cases hrs
         · -- Non-former rows (`Eq.refl`)
           intro r hr hnot
           simp only [eqRows, List.mem_cons, List.not_mem_nil, or_false] at hr
           rcases hr with rfl | rfl
           · exact (hnot ⟨0, by decide⟩ rfl).elim
           · let uP : Level 1 := .param 0
             let eqTerm (ℓ : Nat) (l : Level ℓ) := (indHeadSpec E₁ .here ⟨0, by decide⟩ (fun _ => l)).term
             let tyRefl : Expr (L₀.ζ.snoc (.inductive Eq.sig)) 1 0 :=
               .forallE (.sort uP) (.forallE (.var ⟨0, by omega⟩)
                 (.app (.app (.app (eqTerm 1 uP).wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)) (.var ⟨1, by omega⟩)))
             have hDenTy : ExprDenotes E₁ .all B₁ S1.nodes S1.srcLevels (List.cons pU List.nil) (List.nodup_singleton pU)
                 .nil (fun _ => none) eEqReflTy tyRefl :=
               .pi rfl (.sort rfl ⟨.param 0, .param rfl (by simp), rfl⟩)
                 (.pi rfl (.bound (idx := 0#u32) (by decide) rfl)
                   (.app rfl (.app rfl (.app rfl
                     (.const rfl hResEq hCoEq (by
                       simp only [UniverseArgs.toList, vec1]
                       exact .cons ⟨.param 0, .param rfl (by simp), rfl⟩ .nil) (hDenEq uP))
                     (.bound (idx := 1#u32) (by decide) rfl)) (.bound (idx := 0#u32) (by decide) rfl)) (.bound (idx := 0#u32) (by decide) rfl)))
             have hPTy : ExprProjTeleOK E₁ B₁ S1.nodes eEqReflTy tyRefl :=
               .pi rfl (.sort rfl) (.pi rfl (.bound rfl)
                 (.app rfl (.app rfl (.app rfl (.const rfl) (.bound rfl)) (.bound rfl)) (.bound rfl)))
             have hSatEq : ∀ {ℓ : Nat} (l : Level ℓ),
                 let Γ₂ : Metalean.Ctx _ ℓ 0 2 := #t[.sort l, .var ⟨0, by omega⟩]
                 E₁[Γ₂] ⊢ .app (.app (.app (eqTerm ℓ l).wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)) (.var ⟨1, by omega⟩) ≡
                   .ind .here ⟨0, by decide⟩ (fun _ => l) ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩] ![.var ⟨1, by omega⟩] : .sort .zero := by
               intro ℓ l Γ₂
               have h0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ ok := Tele.Forall.snoc .nil ⟨_, .sortDF⟩
               have hv0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ .var ⟨0, by omega⟩ : .sort l := by
                 simpa [Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using h0.var ⟨0, by omega⟩
               have hΓ₂ : E₁[Γ₂] ⊢ ok := h0.snoc ⟨_, hv0⟩
               have hvα : E₁[Γ₂] ⊢ .var ⟨0, by omega⟩ : .sort l := by
                 simpa [Γ₂, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₂.var ⟨0, by omega⟩
               have hva : E₁[Γ₂] ⊢ .var ⟨1, by omega⟩ : .var ⟨0, by omega⟩ := by
                 simpa [Γ₂, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₂.var ⟨1, by omega⟩
               let H := indHeadSpec E₁ .here ⟨0, by decide⟩ (fun _ => l)
               have ⟨hTele, hBody⟩ := indHeadSpec_wf (E := E₁) (η := .here) (s := ⟨0, by decide⟩) (ls := fun _ => l) hE₁
               have hHT0 := HeadSpec.term_hasType (Γ := Γ₂) H hTele hBody
               have hHT : E₁[Γ₂] ⊢ H.term.wkClosed :
                   .forallE (.sort l) (.forallE (.var ⟨2, by omega⟩) (.forallE (.var ⟨2, by omega⟩) (.sort .zero))) := by
                 have hT : (H.type.wkClosed : Expr _ ℓ 2) =
                     .forallE (.sort l) (.forallE (.var ⟨2, by omega⟩) (.forallE (.var ⟨2, by omega⟩) (.sort .zero))) := by
                   simp only [H, indHeadSpec, HeadSpec.type, E₁, Env.get, Entry.map, eq_block_map, Entry.block]
                   rfl
                 rwa [hT] at hHT0
               have hApp1 : E₁[Γ₂] ⊢ .app H.term.wkClosed (.var ⟨0, by omega⟩) :
                   .forallE (.var ⟨0, by omega⟩) (.forallE (.var ⟨0, by omega⟩) (.sort .zero)) := by
                 have ⟨_, hF⟩ := hHT.regular
                 have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
                 have h1 := DefeqR.appDF hd hc hHT hvα (hc.inst_congr hvα)
                 simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, Fin.snoc] using h1
               have hApp2 : E₁[Γ₂] ⊢ .app (.app H.term.wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩) :
                   .forallE (.var ⟨0, by omega⟩) (.sort .zero) := by
                 have ⟨_, hF⟩ := hApp1.regular
                 have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
                 have h2 := DefeqR.appDF hd hc hApp1 hva (hc.inst_congr hva)
                 simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using h2
               have hApp3 : E₁[Γ₂] ⊢ .app (.app (.app H.term.wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)) (.var ⟨1, by omega⟩) :
                   .sort .zero := by
                 have ⟨_, hF⟩ := hApp2.regular
                 have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
                 have h3 := DefeqR.appDF hd hc hApp2 hva (hc.inst_congr hva)
                 simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift] using h3
               let xs3 : Fin 3 → Expr (L₀.ζ.snoc (.inductive Eq.sig)) ℓ 2 :=
                 fun i => match i with
                   | ⟨0, _⟩ => .var ⟨0, by omega⟩
                   | ⟨1, _⟩ => .var ⟨1, by omega⟩
                   | ⟨2, _⟩ => .var ⟨1, by omega⟩
               have hSat := HeadSpec.term_saturate_defeq H (xs := xs3) hE₁ hΓ₂ (by exact hApp3)
               have hBod : H.body.subst xs3 =
                   .ind .here ⟨0, by decide⟩ (fun _ => l) ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩] ![.var ⟨1, by omega⟩] := by
                 simp only [H, indHeadSpec, Expr.subst]
                 congr 1
                 · funext p; fin_cases p <;> rfl
                 · funext i; fin_cases i; rfl
               have hSat' : E₁[Γ₂] ⊢
                   .app (.app (.app (eqTerm ℓ l).wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)) (.var ⟨1, by omega⟩) ≡
                   H.body.subst xs3 : .sort .zero := hSat
               rwa [hBod] at hSat'
             have hTyReflEq : ∀ {ℓ : Nat} (l : Level ℓ),
                 E₁[.nil] ⊢ (ctorHeadSpec E₁ .here ⟨0, by decide⟩ ⟨0, by decide⟩ (fun _ => l) (Perm.id 0) .nil).type ≡
                   tyRefl{fun i : Param 1 => (List.cons l List.nil : List (Level ℓ))[i.val]'(by have := i.isLt; omega)} :
                   .sort (.imax (.succ l) (.imax l .zero)) := fun {ℓ} l => by
               have h0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ ok := Tele.Forall.snoc .nil ⟨_, .sortDF⟩
               have hv0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ .var ⟨0, by omega⟩ : .sort l := by
                 simpa [Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using h0.var ⟨0, by omega⟩
               have hBodyEq : E₁[(#t[.sort l, .var ⟨0, by omega⟩] : Metalean.Ctx _ ℓ 0 2)] ⊢
                   .ind .here ⟨0, by decide⟩ (fun _ => l) ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩] ![.var ⟨1, by omega⟩] ≡
                   .app (.app (.app (eqTerm ℓ l).wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)) (.var ⟨1, by omega⟩) : .sort .zero :=
                 (hSatEq l).symm
               have hForall := DefeqR.forallEDF .sortDF (.forallEDF hv0 hBodyEq hBodyEq) (.forallEDF hv0 hBodyEq hBodyEq)
               have hL : (ctorHeadSpec E₁ .here ⟨0, by decide⟩ ⟨0, by decide⟩ (fun _ => l) (Perm.id 0) .nil).type =
                   .forallE (.sort l) (.forallE (.var ⟨0, by omega⟩)
                     (.ind .here ⟨0, by decide⟩ (fun _ => l) ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩] ![.var ⟨1, by omega⟩])) := by
                 simp only [ctorHeadSpec, HeadSpec.type, E₁, Env.get, Entry.map, eq_block_map, Entry.block]
                 change Expr.forallE (.sort l) (.forallE (.var ⟨0, by omega⟩) (.ind .here ⟨0, by decide⟩ (fun _ => l) _ _)) = _
                 congr 1; congr 1; congr 1
                 · funext p; fin_cases p <;> rfl
                 · funext i; fin_cases i; rfl
               have hR : tyRefl{fun i : Param 1 => (List.cons l List.nil : List (Level ℓ))[i.val]'(by have := i.isLt; omega)} =
                   .forallE (.sort l) (.forallE (.var ⟨0, by omega⟩)
                     (.app (.app (.app (eqTerm ℓ l).wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)) (.var ⟨1, by omega⟩))) := by
                 simp only [tyRefl, eqTerm, uP, indHeadSpec, HeadSpec.term, E₁, Env.get, Entry.map, eq_block_map,
                   Entry.block]
                 rfl
               rw [hL, hR]
               exact hForall
             have hTyReflWf : E₁[.nil] ⊢ tyRefl : .sort (.imax (.succ uP) (.imax uP .zero)) := by
               have h := (hTyReflEq uP).right
               have hId : tyRefl{fun i : Param 1 => (List.cons uP List.nil : List (Level 1))[i.val]'(by have := i.isLt; omega)} = tyRefl := by
                 have hf : (fun i : Param 1 => (List.cons uP List.nil : List (Level 1))[i.val]'(by have := i.isLt; omega)) = Level.param := by
                   funext i; fin_cases i; rfl
                 rw [hf, Expr.instL_param]
               rwa [hId] at h
             refine ⟨.ctor .here ⟨0, by decide⟩ ⟨0, by decide⟩, List.nodup_singleton pU, tyRefl, _, hCoRefl, hDenTy, hPTy, hTyReflWf,
               (fun {ℓ} ls hlen => by
                 cases ls with
                 | nil => cases hlen
                 | cons l rest =>
                   cases rest with
                   | cons _ _ => cases hlen
                   | nil =>
                     have h0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ ok := Tele.Forall.snoc .nil ⟨_, .sortDF⟩
                     have hv0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ .var ⟨0, by omega⟩ : .sort l := by
                       simpa [Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using h0.var ⟨0, by omega⟩
                     let fls : Fin Eq.sig.nlevels → Level ℓ := fun _ => l
                     let fNil : Ctx (L₀.ζ.snoc (.inductive Eq.sig)) ℓ 2 2 := Tele.nil
                     have hΓp : E₁[(E₁.get .here).block.params{fls} ++ fNil] ⊢ ok := by
                       have hpEq : (E₁.get .here).block.params{fls} ++ fNil =
                           (#t[.sort l, .var ⟨0, by omega⟩] : Metalean.Ctx _ ℓ 0 2) := by
                         simp only [E₁, Env.get, Entry.map, eq_block_map, Entry.block, fls, fNil, Metalean.Eq.block]
                         rfl
                       rw [hpEq]
                       exact h0.snoc ⟨_, hv0⟩
                     have ⟨hTele, hBody⟩ := ctorHeadSpec_wf (E := E₁) (η := .here) (s := ⟨0, by decide⟩) (c := ⟨0, by decide⟩)
                       (ls := fls) (p := Perm.id 0) (fields' := fNil) hE₁ hΓp (fun i => Fin.elim0 i)
                     have ht := HeadSpec.term_hasType (Γ := .nil)
                       (ctorHeadSpec E₁ .here ⟨0, by decide⟩ ⟨0, by decide⟩ fls (Perm.id 0) fNil) hTele hBody
                     exact ⟨_, hDenRefl l, .defeqDF (hTyReflEq l) (by simpa [Expr.wkClosed, fls, fNil] using ht)⟩),
               (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ _ _ hk => by cases hk),
               (fun _ _ _ hk => by
                 cases hk
                 exact ⟨Eq.sig, .here, ⟨0, by decide⟩, ⟨0, by decide⟩, occEq, rfl, hResEq, hCoEq, rfl, rfl,
                   fun _ _ hi _ _ => False.elim (hi.elim ⟨0, by decide⟩)⟩),
               (fun _ _ _ _ _ _ _ hk => by cases hk), (fun _ hk => by cases hk)⟩⟩)

private def tr2 : RawOpTrace S0 S2 :=
  RawOpTrace.snocQuotTy tr1 nQuot nEq dQuot occQuot occEq
    (List.nodup_singleton pU) ⟨rfl, rfl⟩ rfl
    (by simp [S2, mkWorld, decl2]) (by simp [S2, resOcc2])
    (by simp [S1, resOcc1]) ⟨dEq, by simp [S1, mkWorld, decl1], ⟨rfl, rfl⟩⟩ ⟨rfl, rfl⟩
    mono12 ⟨rfl, rfl, fun _ _ _ _ => by simp [S2, S1, quotAt2]⟩
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (emptyCtx [pU]) (fun _ => rfl) rfl rfl _ _ infer_quotTy .whnfRefl
    (fun L₀ ηeq hnd hsl _ _ _ ty₀ lu htyD _ {ℓ} ls hlen => by
      cases ls with
      | nil => cases hlen
      | cons l rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          refine ⟨_, rfl, ?_⟩
          let uP : Level dQuot.params.length := .param ⟨0, by decide⟩
          let tyQ : Expr L₀.ζ dQuot.params.length 0 := .forallE (.sort uP) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort uP))
          have hTyQEq : ty₀ = tyQ := by
            obtain ⟨d1, b1, rfl, hd1, hb1⟩ := inv_denotes_pi (d := eSortU) (b := eQuotPi1) (by rw [hnd]; rfl) htyD
            obtain ⟨d2, b2, rfl, hd2, hb2⟩ := inv_denotes_pi (d := eRelPi) (b := eSortU) (by rw [hnd]; rfl) hb1
            obtain ⟨d3, b3, rfl, hd3, hb3⟩ := inv_denotes_pi (d := eB0) (b := eEqPi2) (by rw [hnd]; rfl) hd2
            obtain ⟨d4, b4, rfl, hd4, hb4⟩ := inv_denotes_pi (d := eB1) (b := eProp) (by rw [hnd]; rfl) hb3
            have hS1 := inv_denotes_sortU (by rw [hnd]; rfl) (by rw [hsl]; rfl) hd1
            have hS2 := inv_denotes_sortU (by rw [hnd]; rfl) (by rw [hsl]; rfl) hb2
            obtain ⟨_, hB3⟩ := inv_denotes_bound (idx := 0#u32) (by rw [hnd]; rfl) hd3
            obtain ⟨_, hB4⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hnd]; rfl) hd4
            have hP := inv_denotes_prop (by rw [hnd]; rfl) (by rw [hsl]; rfl) hb4
            rw [hS1, hS2, hB3, hB4, hP]
            simp [tyQ, uP, Quot.relType, Expr.prop]; rfl
          subst hTyQEq
          let E₁ := L₀.E.snoc (.quot ηeq)
          have h0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ ok := Tele.Forall.snoc .nil ⟨_, .sortDF⟩
          have hv0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ .var ⟨0, by omega⟩ : .sort l := by
            simpa [Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using h0.var ⟨0, by omega⟩
          have hrel := Quot.relType_congr hv0
          have hT : E₁[.nil] ⊢ .forallE (.sort l) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort l)) :
              .sort (.imax (.succ l) (.imax (.imax l (.imax l .one)) (.succ l))) :=
            .forallEDF .sortDF (.forallEDF hrel .sortDF .sortDF) (.forallEDF hrel .sortDF .sortDF)
          have hEqT : (HeadSpec.type {
              arity := 2,
              tele := #t[.sort l, Quot.relType (.var ⟨0, by omega⟩)],
              body := .quot (Head.here : Head (L₀.ζ.snoc .quot) .quot) l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
              ret := .sort l }) =
              (tyQ.map (.step .refl)){fun i : Param dQuot.params.length => (List.cons l List.nil : List (Level ℓ))[i.val]'(by have := i.isLt; omega)} := by
            simp [HeadSpec.type, tyQ, uP, Quot.relType, Expr.map, Ctx.pi]
          have hEqL : (HeadSpec.type {
              arity := 2,
              tele := #t[.sort l, Quot.relType (.var ⟨0, by omega⟩)],
              body := .quot (Head.here : Head (L₀.ζ.snoc .quot) .quot) l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
              ret := .sort l }) =
              .forallE (.sort l) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort l)) := by
            simp [HeadSpec.type, Ctx.pi]
          rw [← hEqT, hEqL]
          exact Relation.TransGen.single ⟨_, hT⟩)

private def tr3 : RawOpTrace S0 S3 :=
  RawOpTrace.snocQuotRole tr2 nQuotMk nQuot nEq dQuotMk occQuotMk occQuot occEq "ctor" .mk (.inl ⟨rfl, rfl⟩)
    (List.nodup_singleton pU) ⟨rfl, rfl⟩ rfl
    (by simp [S3, mkWorld, decl3]) (by simp [S3, resOcc3])
    (by simp [S2, resOcc2]) ⟨dQuot, by simp [S2, mkWorld, decl2], rfl, ⟨rfl, rfl⟩⟩ ⟨rfl, rfl, rfl, rfl⟩
    (fun h => by rcases h with h | h <;> exact absurd h (by decide))
    (fun m dm hdm hq => by
      simp only [S2, mkWorld, decl2, decl1] at hdm
      by_cases a : m = nQuot
      · subst a; simp at hdm; subst hdm; simp [dQuot] at hq
      · simp only [ite_eq_right a] at hdm
        by_cases b : m = nEq
        · subst b; simp at hdm; subst hdm; cases hq
        · simp only [ite_eq_right b] at hdm
          by_cases c : m = nEqRefl
          · subst c; simp at hdm; subst hdm; cases hq
          · simp [c] at hdm)
    mono23 ⟨rfl, rfl, fun _ _ _ _ => by simp [S3, S2, quotMkAt3]⟩
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (emptyCtx [pU]) (fun _ => rfl) rfl rfl _ _ infer_quotMkTy .whnfRefl
    (fun L₀ ηq ty₀ lu hnd hsl hQRes hQCo _ _ _ htyD _ {ℓ} ls hlen => by
      cases ls with
      | nil => cases hlen
      | cons l rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          refine ⟨_, rfl, ?_⟩
          let uP : Level dQuotMk.params.length := .param ⟨0, by decide⟩
          let qTerm (ℓ' : Nat) (l' : Level ℓ') := (HeadSpec.term {
            arity := 2,
            tele := #t[.sort l', Quot.relType (.var ⟨0, by omega⟩)],
            body := .quot ηq l' (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
            ret := .sort l' })
          let tyMk : Expr L₀.ζ dQuotMk.params.length 0 :=
            .forallE (.sort uP) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.forallE (.var ⟨0, by omega⟩)
              (.app (.app (qTerm 1 uP).wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩))))
          have hTyMkEq : ty₀ = tyMk := by
            obtain ⟨d1, b1, rfl, hd1, hb1⟩ := inv_denotes_pi (d := eSortU) (b := eQuotMkPi1) (by rw [hnd]; rfl) htyD
            obtain ⟨d2, b2, rfl, hd2, hb2⟩ := inv_denotes_pi (d := eRelPi) (b := eQuotMkPi2) (by rw [hnd]; rfl) hb1
            obtain ⟨d3, b3, rfl, hd3, hb3⟩ := inv_denotes_pi (d := eB0) (b := eEqPi2) (by rw [hnd]; rfl) hd2
            obtain ⟨d4, b4, rfl, hd4, hb4⟩ := inv_denotes_pi (d := eB1) (b := eProp) (by rw [hnd]; rfl) hb3
            obtain ⟨d5, b5, rfl, hd5, hb5⟩ := inv_denotes_pi (d := eB1) (b := eQuotAR) (by rw [hnd]; rfl) hb2
            obtain ⟨f1, a1, rfl, hf1, ha1⟩ := inv_denotes_app (f := eQuotA) (a := eB1) (by rw [hnd]; rfl) hb5
            obtain ⟨f2, a2, rfl, hf2, ha2⟩ := inv_denotes_app (f := eQuotConst) (a := eB2) (by rw [hnd]; rfl) hf1
            have hS1 := inv_denotes_sortU (by rw [hnd]; rfl) (by rw [hsl]; rfl) hd1
            obtain ⟨_, hB3⟩ := inv_denotes_bound (idx := 0#u32) (by rw [hnd]; rfl) hd3
            obtain ⟨_, hB4⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hnd]; rfl) hd4
            have hP := inv_denotes_prop (by rw [hnd]; rfl) (by rw [hsl]; rfl) hb4
            obtain ⟨_, hB5⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hnd]; rfl) hd5
            obtain ⟨_, hA1⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hnd]; rfl) ha1
            obtain ⟨_, hA2⟩ := inv_denotes_bound (idx := 2#u32) (by rw [hnd]; rfl) ha2
            have hQ := inv_denotes_quotConst (j₀ := ⟨0, by decide⟩) (by rw [hnd]; rfl) (by rw [hsl]; rfl)
              (fun j _ => Fin.ext (by have := j.isLt; simp [dQuotMk] at this; dsimp; omega)) hQRes hQCo hf2
            rw [hS1, hB3, hB4, hP, hB5, hA1, hA2, hQ]
            simp [tyMk, uP, Quot.relType, Expr.prop, qTerm]; rfl
          subst hTyMkEq
          let Γ₃ : Metalean.Ctx L₀.ζ ℓ 0 3 := #t[.sort l, Quot.relType (.var ⟨0, by omega⟩), .var ⟨0, by omega⟩]
          have h0 : L₀.E[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ ok := Tele.Forall.snoc .nil ⟨_, .sortDF⟩
          have hv0 : L₀.E[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ .var ⟨0, by omega⟩ : .sort l := by
            simpa [Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using h0.var ⟨0, by omega⟩
          have hrel := Quot.relType_congr hv0
          have h1 : L₀.E[(#t[.sort l, Quot.relType (.var ⟨0, by omega⟩)] : Metalean.Ctx _ ℓ 0 2)] ⊢ ok := h0.snoc ⟨_, hrel⟩
          have hvα2 : L₀.E[(#t[.sort l, Quot.relType (.var ⟨0, by omega⟩)] : Metalean.Ctx _ ℓ 0 2)] ⊢ .var ⟨0, by omega⟩ : .sort l := by
            simpa [Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using h1.var ⟨0, by omega⟩
          have hΓ₃ : L₀.E[Γ₃] ⊢ ok := h1.snoc ⟨_, hvα2⟩
          have hvα3 : L₀.E[Γ₃] ⊢ .var ⟨0, by omega⟩ : .sort l := by
            simpa [Γ₃, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₃.var ⟨0, by omega⟩
          have hvr3 : L₀.E[Γ₃] ⊢ .var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by
            simpa [Γ₃, Ctx.get, Quot.relType, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₃.var ⟨1, by omega⟩
          let Hq : HeadSpec L₀.ζ ℓ := {
            arity := 2, tele := #t[.sort l, Quot.relType (.var ⟨0, by omega⟩)],
            body := .quot ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩), ret := .sort l }
          have ⟨hQTele, hQBody⟩ := quotHeadSpec_wf (E := L₀.E) (η := ηq) (kind := .type) (ls := List.cons l List.nil) L₀.hE rfl
          have hHT0 := HeadSpec.term_hasType (Γ := Γ₃) Hq hQTele hQBody
          have hHT : L₀.E[Γ₃] ⊢ Hq.term.wkClosed :
              .forallE (.sort l) (.forallE (Quot.relType (.var ⟨3, by omega⟩)) (.sort l)) := hHT0
          have hApp1 : L₀.E[Γ₃] ⊢ .app Hq.term.wkClosed (.var ⟨0, by omega⟩) :
              .forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort l) := by
            have ⟨_, hF⟩ := hHT.regular
            have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
            have h := DefeqR.appDF hd hc hHT hvα3 (hc.inst_congr hvα3)
            simpa [Quot.relType, Expr.prop, Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, Fin.snoc] using h
          have hApp2 : L₀.E[Γ₃] ⊢ .app (.app Hq.term.wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩) : .sort l := by
            have ⟨_, hF⟩ := hApp1.regular
            have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
            have h := DefeqR.appDF hd hc hApp1 hvr3 (hc.inst_congr hvr3)
            simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift] using h
          have hSat := (HeadSpec.term_saturate_defeq Hq (xs := ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩]) L₀.hE hΓ₃
            (by exact hApp2)).symm
          have hBodyEq : L₀.E[Γ₃] ⊢ .quot ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) ≡
              .app (.app (qTerm ℓ l).wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩) : .sort l :=
            hSat
          have hForall := DefeqR.forallEDF .sortDF
            (.forallEDF hrel (.forallEDF hvα2 hBodyEq hBodyEq) (.forallEDF hvα2 hBodyEq hBodyEq))
            (.forallEDF hrel (.forallEDF hvα2 hBodyEq hBodyEq) (.forallEDF hvα2 hBodyEq hBodyEq))
          refine Relation.TransGen.single ⟨l.succ.imax ((l.imax (l.imax Level.one)).imax (l.imax l)), ?_⟩
          convert hForall using 1
          · simp [HeadSpec.type, Ctx.pi]
          · simp [tyMk, qTerm, uP, HeadSpec.term, Quot.relType, Ctx.lam]; rfl)

private theorem wkClosed_eq_rename {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) :
    ∀ {n : Nat}, e.wkClosed (n := n) = e.rename Fin.elim0
  | 0 => by
    have h : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun x => Fin.elim0 x
    rw [h, Expr.rename_id]; rfl
  | n + 1 => by
    simp only [Expr.wkClosed, wkClosed_eq_rename e (n := n), Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1; funext x; exact Fin.elim0 x

private theorem sat_quot {L₀ : LogicalWorld} {ηq : Head L₀.ζ .quot} {ℓ n : Nat}
    {Γ : Metalean.Ctx L₀.ζ ℓ 0 n} (hΓ : L₀.E[Γ] ⊢ ok) {l : Level ℓ}
    {α r : Expr L₀.ζ ℓ n}
    (hα : L₀.E[Γ] ⊢ α : .sort l) (hr : L₀.E[Γ] ⊢ r : Quot.relType α) :
    let Hq : HeadSpec L₀.ζ ℓ := {
      arity := 2, tele := #t[.sort l, Quot.relType (.var ⟨0, by omega⟩)],
      body := .quot ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩), ret := .sort l }
    L₀.E[Γ] ⊢ .quot ηq l α r ≡ .app (.app Hq.term.wkClosed α) r : .sort l := by
  intro Hq
  have ⟨hQTele, hQBody⟩ := quotHeadSpec_wf (E := L₀.E) (η := ηq) (kind := .type) (ls := [l]) L₀.hE rfl
  have hHT0 := HeadSpec.term_hasType (Γ := Γ) Hq hQTele hQBody
  have hHT : L₀.E[Γ] ⊢ Hq.term.wkClosed :
      .forallE (.sort l) (.forallE (Quot.relType (.var (Fin.last n))) (.sort l)) := by
    have hT : Hq.type.wkClosed (n := n) =
        .forallE (.sort l) (.forallE (Quot.relType (.var (Fin.last n))) (.sort l)) := by
      simp only [Hq, HeadSpec.type, Ctx.pi, Quot.relType, Expr.prop, wkClosed_eq_rename, Expr.rename, Expr.wk, Expr.wkFrom, Ren.wkFrom, Fin.val_last, Nat.lt_succ_self, ↓reduceDIte]
      rfl
    rwa [hT] at hHT0
  have hApp1 : L₀.E[Γ] ⊢ .app Hq.term.wkClosed α : .forallE (Quot.relType α) (.sort l) := by
    have ⟨_, hF⟩ := hHT.regular
    have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
    have h := DefeqR.appDF hd hc hHT hα (hc.inst_congr hα)
    simpa [Quot.relType, Expr.prop, Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, Fin.snoc] using h
  have hApp2 : L₀.E[Γ] ⊢ .app (.app Hq.term.wkClosed α) r : .sort l := by
    have ⟨_, hF⟩ := hApp1.regular
    have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
    have h := DefeqR.appDF hd hc hApp1 hr (hc.inst_congr hr)
    simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift] using h
  have hApps : Hq.term.wkClosed.apps ![α, r] = .app (.app Hq.term.wkClosed α) r := by
    rw [Expr.apps_last, Expr.apps_last, Expr.apps_zero]; rfl
  have hSat := (HeadSpec.term_saturate_defeq Hq (xs := ![α, r]) L₀.hE hΓ (by rwa [hApps])).symm
  rw [hApps] at hSat
  simpa [Hq, Expr.subst] using hSat

private theorem sat_eq {L₀ : LogicalWorld} {ηq : Head L₀.ζ .quot} {ℓ n : Nat}
    {Γ : Metalean.Ctx L₀.ζ ℓ 0 n} (hΓ : L₀.E[Γ] ⊢ ok) {l : Level ℓ}
    {β a b : Expr L₀.ζ ℓ n}
    (hβ : L₀.E[Γ] ⊢ β : .sort l) (ha : L₀.E[Γ] ⊢ a : β) (hb : L₀.E[Γ] ⊢ b : β) :
    let He : HeadSpec L₀.ζ ℓ := indHeadSpec L₀.E (L₀.E.get ηq).eqHead ⟨0, by decide⟩ (fun _ => l)
    L₀.E[Γ] ⊢ Quot.eqApp (L₀.E.get ηq).eqHead l β a b ≡ .app (.app (.app He.term.wkClosed β) a) b : .sort .zero := by
  intro He
  have hEqB : (L₀.E.get (L₀.E.get ηq).eqHead).block = Eq.block := L₀.hE.eqBlock ηq
  have ⟨hTele, hBody⟩ := indHeadSpec_wf (E := L₀.E) (η := (L₀.E.get ηq).eqHead) (s := ⟨0, by decide⟩) (ls := fun _ => l) L₀.hE
  have hHT0 := HeadSpec.term_hasType (Γ := Γ) He hTele hBody
  have hHT : L₀.E[Γ] ⊢ He.term.wkClosed :
      .forallE (.sort l) (.forallE (.var (Fin.last n)) (.forallE (.var (Fin.last n).castSucc) (.sort .zero))) := by
    have hT0 : He.type = .forallE (.sort l) (.forallE (.var ⟨0, by omega⟩) (.forallE (.var ⟨0, by omega⟩) (.sort .zero))) := by
      simp only [He, indHeadSpec, HeadSpec.type, hEqB, Metalean.Eq.block, Inductive.argTele, Ctx.pi]; rfl
    have hT : He.type.wkClosed (n := n) =
        .forallE (.sort l) (.forallE (.var (Fin.last n)) (.forallE (.var (Fin.last n).castSucc) (.sort .zero))) := by
      rw [hT0, wkClosed_eq_rename]
      simp only [Expr.rename, Ren.lift]
      rfl
    rwa [hT] at hHT0
  have hApp1 : L₀.E[Γ] ⊢ .app He.term.wkClosed β : .forallE β (.forallE β.wk (.sort .zero)) := by
    have ⟨_, hF⟩ := hHT.regular
    have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
    have h := DefeqR.appDF hd hc hHT hβ (hc.inst_congr hβ)
    simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, Fin.snoc] using h
  have hApp2 : L₀.E[Γ] ⊢ .app (.app He.term.wkClosed β) a : .forallE β (.sort .zero) := by
    have ⟨_, hF⟩ := hApp1.regular
    have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
    have h := DefeqR.appDF hd hc hApp1 ha (hc.inst_congr ha)
    have hwk : Expr.subst (Subst.precomp (Fin.snoc Expr.var a) (Ren.wkFrom n)) β = β := by
      have : Subst.precomp (Fin.snoc Expr.var a) (Ren.wkFrom n) = Subst.id := by
        funext i; simp [Subst.precomp, Ren.wkFrom, Fin.snoc, Subst.id]
      rw [this, Expr.subst_id]
    simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, Expr.wk, Expr.wkFrom, hwk] using h
  have hApp3 : L₀.E[Γ] ⊢ .app (.app (.app He.term.wkClosed β) a) b : .sort .zero := by
    have ⟨_, hF⟩ := hApp2.regular
    have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
    have h := DefeqR.appDF hd hc hApp2 hb (hc.inst_congr hb)
    simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift] using h
  let xs3 : Fin 3 → Expr L₀.ζ ℓ n := fun i => match i with | ⟨0, _⟩ => β | ⟨1, _⟩ => a | ⟨2, _⟩ => b
  have hApps : He.term.wkClosed.apps xs3 = .app (.app (.app He.term.wkClosed β) a) b := by
    rw [Expr.apps_last, Expr.apps_last, Expr.apps_last, Expr.apps_zero]; rfl
  have hApp3' : L₀.E[Γ] ⊢ He.term.wkClosed.apps xs3 : .sort .zero := by
    rw [hApps]; exact hApp3
  have hSat0 := (HeadSpec.term_saturate_defeq He (xs := xs3) L₀.hE hΓ hApp3').symm
  have hSat : L₀.E[Γ] ⊢ He.body.subst xs3 ≡ .app (.app (.app He.term.wkClosed β) a) b : .sort .zero := by
    rw [← hApps]; exact hSat0
  have hBod : He.body.subst xs3 = Quot.eqApp (L₀.E.get ηq).eqHead l β a b := by
    simp only [He, indHeadSpec, Expr.subst, Quot.eqApp]
    congr 1
    · funext i; fin_cases i; rfl
    · funext p; fin_cases p <;> rfl
    · funext i; fin_cases i; rfl
  rw [hBod] at hSat
  exact hSat

private theorem sat_quotMk {L₀ : LogicalWorld} {ηq : Head L₀.ζ .quot} {ℓ n : Nat}
    {Γ : Metalean.Ctx L₀.ζ ℓ 0 n} (hΓ : L₀.E[Γ] ⊢ ok) {l : Level ℓ}
    {α r a : Expr L₀.ζ ℓ n}
    (hα : L₀.E[Γ] ⊢ α : .sort l) (hr : L₀.E[Γ] ⊢ r : Quot.relType α) (ha : L₀.E[Γ] ⊢ a : α) :
    let Hmk : HeadSpec L₀.ζ ℓ := {
      arity := 3, tele := #t[.sort l, Quot.relType (.var ⟨0, by omega⟩), .var ⟨0, by omega⟩],
      body := .quotMk ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩),
      ret := .quot ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) }
    L₀.E[Γ] ⊢ .quotMk ηq l α r a ≡ .app (.app (.app Hmk.term.wkClosed α) r) a : .quot ηq l α r := by
  intro Hmk
  have ⟨hTele, hBody⟩ := quotHeadSpec_wf (E := L₀.E) (η := ηq) (kind := .mk) (ls := [l]) L₀.hE rfl
  have hHT0 := HeadSpec.term_hasType (Γ := Γ) Hmk hTele hBody
  have hHT : L₀.E[Γ] ⊢ Hmk.term.wkClosed :
      .forallE (.sort l) (.forallE (Quot.relType (.var (Fin.last n)))
        (.forallE (.var (Fin.last n).castSucc) (.quot ηq l (.var (Fin.last n).castSucc.castSucc) (.var (Fin.last (n + 1)).castSucc)))) := by
    have hT : Hmk.type.wkClosed (n := n) =
        .forallE (.sort l) (.forallE (Quot.relType (.var (Fin.last n)))
          (.forallE (.var (Fin.last n).castSucc) (.quot ηq l (.var (Fin.last n).castSucc.castSucc) (.var (Fin.last (n + 1)).castSucc)))) := by
      simp only [Hmk, HeadSpec.type, Ctx.pi, Quot.relType, Expr.prop, wkClosed_eq_rename, Expr.rename, Expr.wk, Expr.wkFrom, Ren.wkFrom, Fin.val_last, Nat.lt_succ_self, ↓reduceDIte]
      rfl
    rwa [hT] at hHT0
  have hApp1 : L₀.E[Γ] ⊢ .app Hmk.term.wkClosed α :
      .forallE (Quot.relType α) (.forallE α.wk (.quot ηq l α.wk.wk (.var (Fin.last n).castSucc))) := by
    have ⟨_, hF⟩ := hHT.regular
    have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
    have h := DefeqR.appDF hd hc hHT hα (hc.inst_congr hα)
    simpa [Quot.relType, Expr.prop, Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, Fin.snoc] using h
  have hApp2 : L₀.E[Γ] ⊢ .app (.app Hmk.term.wkClosed α) r :
      .forallE α (.quot ηq l α.wk r.wk) := by
    have ⟨_, hF⟩ := hApp1.regular
    have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
    have h := DefeqR.appDF hd hc hApp1 hr (hc.inst_congr hr)
    have hwk1 : Subst.precomp (Fin.snoc Expr.var r) (Ren.wkFrom n) = Subst.id := by
      funext i; simp [Subst.precomp, Ren.wkFrom, Fin.snoc, Subst.id]
    have hwk2 : (Subst.lift (Fin.snoc Expr.var r)).precomp ((Ren.wkFrom (n + 1)).comp (Ren.wkFrom n)) =
        Subst.precomp Subst.id (Ren.wkFrom n) := by
      funext i; simp [Subst.precomp, Subst.lift, Subst.id, Ren.comp, Ren.wkFrom, Fin.snoc, Expr.wk, Expr.wkFrom, i.isLt]
    have hsub1 : Expr.subst (Subst.precomp (Fin.snoc Expr.var r) (Ren.wkFrom n)) α = α := by
      rw [hwk1, Expr.subst_id]
    have hsub2 : Expr.subst ((Subst.lift (Fin.snoc Expr.var r)).precomp ((Ren.wkFrom (n + 1)).comp (Ren.wkFrom n))) α = α.wk := by
      rw [hwk2]
      change Expr.subst (fun v => (Subst.id v).wkFrom n) α = α.wk
      rw [← Expr.subst_wkFrom, Expr.subst_id]; rfl
    simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, Expr.wk, Expr.wkFrom, hsub1, hsub2, Fin.snoc] using h
  have hApp3 : L₀.E[Γ] ⊢ .app (.app (.app Hmk.term.wkClosed α) r) a : .quot ηq l α r := by
    have ⟨_, hF⟩ := hApp2.regular
    have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
    have h := DefeqR.appDF hd hc hApp2 ha (hc.inst_congr ha)
    have hwk1 : Subst.precomp (Fin.snoc Expr.var a) (Ren.wkFrom n) = Subst.id := by
      funext i; simp [Subst.precomp, Ren.wkFrom, Fin.snoc, Subst.id]
    have hsubA : Expr.subst (Subst.precomp (Fin.snoc Expr.var a) (Ren.wkFrom n)) α = α := by
      rw [hwk1, Expr.subst_id]
    have hsubR : Expr.subst (Subst.precomp (Fin.snoc Expr.var a) (Ren.wkFrom n)) r = r := by
      rw [hwk1, Expr.subst_id]
    simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, Expr.wk, Expr.wkFrom, hsubA, hsubR] using h
  let xs3 : Fin 3 → Expr L₀.ζ ℓ n := fun i => match i with | ⟨0, _⟩ => α | ⟨1, _⟩ => r | ⟨2, _⟩ => a
  have hApps : Hmk.term.wkClosed.apps xs3 = .app (.app (.app Hmk.term.wkClosed α) r) a := by
    rw [Expr.apps_last, Expr.apps_last, Expr.apps_last, Expr.apps_zero]; rfl
  have hApp3' : L₀.E[Γ] ⊢ Hmk.term.wkClosed.apps xs3 : .quot ηq l α r := by
    rw [hApps]; exact hApp3
  have hSat := (HeadSpec.term_saturate_defeq Hmk (xs := xs3) L₀.hE hΓ hApp3').symm
  rw [hApps] at hSat
  have hBod : Hmk.body.subst xs3 = .quotMk ηq l α r a := rfl
  rw [hBod] at hSat
  exact hSat

private theorem tr4_eqTerm_instL (L₀ : LogicalWorld) (ηq : Head L₀.ζ .quot)
    {ℓ : Nat} (lu lv : Level ℓ) (n : Nat) :
    let lsF : Param 2 → Level ℓ := fun i => (List.cons lu (List.cons lv List.nil) : List (Level ℓ))[i.val]
    ((indHeadSpec L₀.E (L₀.E.get ηq).eqHead ⟨0, by decide⟩ (fun _ => (Level.param ⟨1, by decide⟩ : Level 2))).term.wkClosed (n := n)){lsF} =
    (indHeadSpec L₀.E (L₀.E.get ηq).eqHead ⟨0, by decide⟩ (fun _ => lv)).term.wkClosed (n := n) := by
  intro lsF
  rw [wkClosed_eq_rename, wkClosed_eq_rename, Expr.instL_rename]
  congr 1
  have hEqB : (L₀.E.get (L₀.E.get ηq).eqHead).block = Eq.block := L₀.hE.eqBlock ηq
  simp only [indHeadSpec, HeadSpec.term, hEqB, Metalean.Eq.block, Inductive.argTele, Ctx.lam,
    InstLevel.inst, lsF, Level.inst]
  rfl

private theorem tr4_qTerm_instL (L₀ : LogicalWorld) (ηq : Head L₀.ζ .quot)
    {ℓ : Nat} (lu lv : Level ℓ) (n : Nat) :
    let lsF : Param 2 → Level ℓ := fun i => (List.cons lu (List.cons lv List.nil) : List (Level ℓ))[i.val]
    let qTerm (ℓ' : Nat) (l' : Level ℓ') := (HeadSpec.term {
      arity := 2,
      tele := #t[.sort l', Quot.relType (.var ⟨0, by omega⟩)],
      body := .quot ηq l' (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
      ret := .sort l' })
    ((qTerm 2 (.param ⟨0, by decide⟩)).wkClosed (n := n)){lsF} = (qTerm ℓ lu).wkClosed (n := n) := by
  intro lsF qTerm
  rw [wkClosed_eq_rename, wkClosed_eq_rename, Expr.instL_rename]
  congr 1

private def tr4_qTerm (L₀ : LogicalWorld) (ηq : Head L₀.ζ .quot) (ℓ' : Nat) (l' : Level ℓ') :
    Expr L₀.ζ ℓ' 0 :=
  HeadSpec.term {
    arity := 2,
    tele := #t[.sort l', Quot.relType (.var ⟨0, by omega⟩)],
    body := .quot ηq l' (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
    ret := .sort l' }

private def tr4_eqTerm (L₀ : LogicalWorld) (ηq : Head L₀.ζ .quot) (ℓ' : Nat) (l' : Level ℓ') :
    Expr L₀.ζ ℓ' 0 :=
  (indHeadSpec L₀.E (L₀.E.get ηq).eqHead ⟨0, by decide⟩ (fun _ => l')).term

private def tr4_tyCompat (L₀ : LogicalWorld) (ηq : Head L₀.ζ .quot) (ℓ' : Nat) (l' : Level ℓ') :
    Expr L₀.ζ ℓ' 4 :=
  .forallE (.var ⟨0, by omega⟩)
    (.forallE (.var ⟨0, by omega⟩)
      (.forallE (.app (.app (.var ⟨1, by omega⟩) (.var ⟨4, by omega⟩)) (.var ⟨5, by omega⟩))
        (.app (.app (.app (tr4_eqTerm L₀ ηq ℓ' l').wkClosed (.var ⟨2, by omega⟩))
          (.app (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩)))
          (.app (.var ⟨3, by omega⟩) (.var ⟨5, by omega⟩)))))

private def tr4_tyLift (L₀ : LogicalWorld) (ηq : Head L₀.ζ .quot) : Expr L₀.ζ 2 0 :=
  .forallE (.sort (.param ⟨0, by decide⟩))
    (.forallE (Quot.relType (.var ⟨0, by omega⟩))
      (.forallE (.sort (.param ⟨1, by decide⟩))
        (.forallE (.forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))
          (.forallE (tr4_tyCompat L₀ ηq 2 (.param ⟨1, by decide⟩))
            (.forallE (.app (.app (tr4_qTerm L₀ ηq 2 (.param ⟨0, by decide⟩)).wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩))
              (.var ⟨2, by omega⟩))))))

private theorem tr4_headTy_denote (L₀ : LogicalWorld) (ηq : Head L₀.ζ .quot)
    (hnd : L₀.nodes = S3.nodes) (hsl : L₀.srcLevels = S3.srcLevels)
    (hQRes : L₀.B.resolve nQuot = some occQuot)
    (hQCo : L₀.B.coord occQuot = some (.quotTy ηq))
    (hERes : L₀.B.resolve nEq = some occEq)
    (hECo : L₀.B.coord occEq = some (.ind (L₀.E.get ηq).eqHead ⟨0, by decide⟩))
    (ty₀ : Expr L₀.ζ 2 0)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels (List.cons pU (List.cons pV List.nil))
      (by decide) LocalTele.nil (fun _ => none) eQuotLiftTy ty₀) :
    ty₀ = tr4_tyLift L₀ ηq := by
  have hUniqU : ∀ j : Fin ([pU, pV] : List U32).length, ([pU, pV] : List U32)[j.val] = pU → j = ⟨0, by decide⟩ := fun j hj => by
    fin_cases j
    · rfl
    · simp [pU, pV] at hj
  have hUniqV : ∀ j : Fin ([pU, pV] : List U32).length, ([pU, pV] : List U32)[j.val] = pV → j = ⟨1, by decide⟩ := fun j hj => by
    fin_cases j
    · simp [pU, pV] at hj
    · rfl
  obtain ⟨d1, b1, rfl, hd1, hb1⟩ := inv_denotes_pi (d := eSortU) (b := eLiftPi1) (by rw [hnd]; rfl) htyD
  obtain ⟨d2, b2, rfl, hd2, hb2⟩ := inv_denotes_pi (d := eRelPi) (b := eLiftPi2) (by rw [hnd]; rfl) hb1
  obtain ⟨d2a, b2a, rfl, hd2a, hb2a⟩ := inv_denotes_pi (d := eB0) (b := eEqPi2) (by rw [hnd]; rfl) hd2
  obtain ⟨d2b, b2b, rfl, hd2b, hb2b⟩ := inv_denotes_pi (d := eB1) (b := eProp) (by rw [hnd]; rfl) hb2a
  obtain ⟨d3, b3, rfl, hd3, hb3⟩ := inv_denotes_pi (d := eSortV) (b := eLiftPi3) (by rw [hnd]; rfl) hb2
  obtain ⟨d4, b4, rfl, hd4, hb4⟩ := inv_denotes_pi (d := eLiftF) (b := eLiftPi4) (by rw [hnd]; rfl) hb3
  obtain ⟨d4a, b4a, rfl, hd4a, hb4a⟩ := inv_denotes_pi (d := eB2) (b := eB1) (by rw [hnd]; rfl) hd4
  obtain ⟨d5, b5, rfl, hd5, hb5⟩ := inv_denotes_pi (d := eCompatPi1) (b := eLiftPi5) (by rw [hnd]; rfl) hb4
  obtain ⟨d5a, b5a, rfl, hd5a, hb5a⟩ := inv_denotes_pi (d := eB3) (b := eCompatPi2) (by rw [hnd]; rfl) hd5
  obtain ⟨d5b, b5b, rfl, hd5b, hb5b⟩ := inv_denotes_pi (d := eB4) (b := eCompatPi3) (by rw [hnd]; rfl) hb5a
  obtain ⟨d5c, b5c, rfl, hd5c, hb5c⟩ := inv_denotes_pi (d := eRAB) (b := eEqVβFAFB) (by rw [hnd]; rfl) hb5b
  obtain ⟨fR1, aR1, rfl, hfR1, haR1⟩ := inv_denotes_app (f := eRA) (a := eB0) (by rw [hnd]; rfl) hd5c
  obtain ⟨fR2, aR2, rfl, hfR2, haR2⟩ := inv_denotes_app (f := eB4) (a := eB1) (by rw [hnd]; rfl) hfR1
  obtain ⟨fE1, aE1, rfl, hfE1, haE1⟩ := inv_denotes_app (f := eEqVβFA) (a := eFB) (by rw [hnd]; rfl) hb5c
  obtain ⟨fE2, aE2, rfl, hfE2, haE2⟩ := inv_denotes_app (f := eEqVβ) (a := eFA) (by rw [hnd]; rfl) hfE1
  obtain ⟨fE3, aE3, rfl, hfE3, haE3⟩ := inv_denotes_app (f := eEqV) (a := eB4) (by rw [hnd]; rfl) hfE2
  obtain ⟨fFA, aFA, rfl, hfFA, haFA⟩ := inv_denotes_app (f := eB3) (a := eB2) (by rw [hnd]; rfl) haE2
  obtain ⟨fFB, aFB, rfl, hfFB, haFB⟩ := inv_denotes_app (f := eB3) (a := eB1) (by rw [hnd]; rfl) haE1
  obtain ⟨d6, b6, rfl, hd6, hb6⟩ := inv_denotes_pi (d := eLiftQuotAR) (b := eB3) (by rw [hnd]; rfl) hb5
  obtain ⟨fQ1, aQ1, rfl, hfQ1, haQ1⟩ := inv_denotes_app (f := eLiftQuotA) (a := eB3) (by rw [hnd]; rfl) hd6
  obtain ⟨fQ2, aQ2, rfl, hfQ2, haQ2⟩ := inv_denotes_app (f := eQuotConst) (a := eB4) (by rw [hnd]; rfl) hfQ1
  have hS1 := inv_denotes_sortParam (by rw [hnd]; rfl) (by rw [hsl]; rfl) hUniqU hd1
  obtain ⟨_, h2a⟩ := inv_denotes_bound (idx := 0#u32) (by rw [hnd]; rfl) hd2a
  obtain ⟨_, h2b⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hnd]; rfl) hd2b
  have hP := inv_denotes_prop (by rw [hnd]; rfl) (by rw [hsl]; rfl) hb2b
  have hS3 := inv_denotes_sortParam (by rw [hnd]; rfl) (by rw [hsl]; rfl) hUniqV hd3
  obtain ⟨_, h4a⟩ := inv_denotes_bound (idx := 2#u32) (by rw [hnd]; rfl) hd4a
  obtain ⟨_, h4b⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hnd]; rfl) hb4a
  obtain ⟨_, h5a⟩ := inv_denotes_bound (idx := 3#u32) (by rw [hnd]; rfl) hd5a
  obtain ⟨_, h5b⟩ := inv_denotes_bound (idx := 4#u32) (by rw [hnd]; rfl) hd5b
  obtain ⟨_, hR2f⟩ := inv_denotes_bound (idx := 4#u32) (by rw [hnd]; rfl) hfR2
  obtain ⟨_, hR2a⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hnd]; rfl) haR2
  obtain ⟨_, hR1a⟩ := inv_denotes_bound (idx := 0#u32) (by rw [hnd]; rfl) haR1
  have hEqV := inv_denotes_eqConstV (by rw [hnd]; rfl) (by rw [hsl]; rfl) hERes hECo hfE3
  obtain ⟨_, hE3a⟩ := inv_denotes_bound (idx := 4#u32) (by rw [hnd]; rfl) haE3
  obtain ⟨_, hFAf⟩ := inv_denotes_bound (idx := 3#u32) (by rw [hnd]; rfl) hfFA
  obtain ⟨_, hFAa⟩ := inv_denotes_bound (idx := 2#u32) (by rw [hnd]; rfl) haFA
  obtain ⟨_, hFBf⟩ := inv_denotes_bound (idx := 3#u32) (by rw [hnd]; rfl) hfFB
  obtain ⟨_, hFBa⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hnd]; rfl) haFB
  have hQC := inv_denotes_quotConst (by rw [hnd]; rfl) (by rw [hsl]; rfl) hUniqU hQRes hQCo hfQ2
  obtain ⟨_, hQ2a⟩ := inv_denotes_bound (idx := 4#u32) (by rw [hnd]; rfl) haQ2
  obtain ⟨_, hQ1a⟩ := inv_denotes_bound (idx := 3#u32) (by rw [hnd]; rfl) haQ1
  obtain ⟨_, hRet⟩ := inv_denotes_bound (idx := 3#u32) (by rw [hnd]; rfl) hb6
  rw [hS1, h2a, h2b, hP, hS3, h4a, h4b, h5a, h5b, hR2f, hR2a, hR1a, hEqV, hE3a,
    hFAf, hFAa, hFBf, hFBa, hQC, hQ2a, hQ1a, hRet]
  rfl

private theorem tr4_headTy_rhs (L₀ : LogicalWorld) (ηq : Head L₀.ζ .quot)
    {ℓ : Nat} (lu lv : Level ℓ) :
    (tr4_tyLift L₀ ηq){fun i : Fin 2 => (List.cons lu (List.cons lv List.nil) : List (Level ℓ))[i.val]} =
    Expr.forallE (.sort lu)
      (.forallE (Quot.relType (.var ⟨0, by omega⟩))
        (.forallE (.sort lv)
          (.forallE (.forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))
            (.forallE (tr4_tyCompat L₀ ηq ℓ lv)
              (.forallE (.app (.app (tr4_qTerm L₀ ηq ℓ lu).wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩))
                (.var ⟨2, by omega⟩)))))) := by
  let lsF : Param 2 → Level ℓ := fun i => (List.cons lu (List.cons lv List.nil) : List (Level ℓ))[i.val]
  have hqInst : Expr.instL lsF (tr4_qTerm L₀ ηq 2 (.param ⟨0, by decide⟩)).wkClosed =
      (tr4_qTerm L₀ ηq ℓ lu).wkClosed (n := 5) := tr4_qTerm_instL L₀ ηq lu lv 5
  have heqInst : Expr.instL lsF (tr4_eqTerm L₀ ηq 2 (.param ⟨1, by decide⟩)).wkClosed =
      (tr4_eqTerm L₀ ηq ℓ lv).wkClosed (n := 7) := tr4_eqTerm_instL L₀ ηq lu lv 7
  change Expr.instL lsF (tr4_tyLift L₀ ηq) = _
  simp only [tr4_tyLift, tr4_tyCompat, Quot.relType, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename,
    Ren.wkFrom, Expr.instL, lsF]
  rw [hqInst, heqInst]
  rfl

private theorem tr4_headTy (L₀ : LogicalWorld) (ηq : Head L₀.ζ .quot)
    (hnd : L₀.nodes = S3.nodes) (hsl : L₀.srcLevels = S3.srcLevels)
    (hQRes : L₀.B.resolve nQuot = some occQuot)
    (hQCo : L₀.B.coord occQuot = some (.quotTy ηq))
    (hERes : L₀.B.resolve nEq = some occEq)
    (hECo : L₀.B.coord occEq = some (.ind (L₀.E.get ηq).eqHead ⟨0, by decide⟩))
    (ty₀ : Expr L₀.ζ 2 0)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels (List.cons pU (List.cons pV List.nil))
      (by decide) LocalTele.nil (fun _ => none) eQuotLiftTy ty₀)
    {ℓ : Nat} (lu lv : Level ℓ) :
    ∃ H : HeadSpec L₀.ζ ℓ,
      quotHeadSpec L₀.E ηq .lift (List.cons lu (List.cons lv List.nil)) = some H ∧
      (L₀.E[.nil] ⊢ H.type ≡ ty₀{fun i : Fin 2 => (List.cons lu (List.cons lv List.nil) : List (Level ℓ))[i.val]} typ) := by
  refine ⟨_, rfl, ?_⟩
  have hTyLiftEq := tr4_headTy_denote L₀ ηq hnd hsl hQRes hQCo hERes hECo ty₀ htyD
  subst hTyLiftEq
  let Γ₁ : Metalean.Ctx L₀.ζ ℓ 0 1 := #t[.sort lu]
  let Γ₂ : Metalean.Ctx L₀.ζ ℓ 0 2 := Γ₁.snoc (Quot.relType (.var ⟨0, by omega⟩))
  let Γ₃ : Metalean.Ctx L₀.ζ ℓ 0 3 := Γ₂.snoc (.sort lv)
  let Γ₄ : Metalean.Ctx L₀.ζ ℓ 0 4 := Γ₃.snoc (.forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))
  let cL : Expr L₀.ζ ℓ 4 := Quot.compatType (L₀.E.get ηq).eqHead lv (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
    (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩)
  let cR : Expr L₀.ζ ℓ 4 := tr4_tyCompat L₀ ηq ℓ lv
  let Γ₅ : Metalean.Ctx L₀.ζ ℓ 0 5 := Γ₄.snoc cL
  have hΓ₁ : L₀.E[Γ₁] ⊢ ok := Tele.Forall.snoc .nil ⟨_, .sortDF⟩
  have hα1 : L₀.E[Γ₁] ⊢ .var ⟨0, by omega⟩ : .sort lu := by
    simpa [Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₁.var ⟨0, by omega⟩
  have hrel1 := Quot.relType_congr hα1
  have hΓ₂ : L₀.E[Γ₂] ⊢ ok := hΓ₁.snoc ⟨_, hrel1⟩
  have hΓ₃ : L₀.E[Γ₃] ⊢ ok := hΓ₂.snoc ⟨_, .sortDF⟩
  have hα3 : L₀.E[Γ₃] ⊢ .var ⟨0, by omega⟩ : .sort lu := by
    simpa [Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₃.var ⟨0, by omega⟩
  have hβ3 : L₀.E[Γ₃] ⊢ .var ⟨2, by omega⟩ : .sort lv := by
    simpa [Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₃.var ⟨2, by omega⟩
  have hF3 : L₀.E[Γ₃] ⊢ .forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩) : .sort (lu.imax lv) :=
    .forallEDF hα3 (by simpa [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hβ3.wk _)
      (by simpa [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hβ3.wk _)
  have hΓ₄ : L₀.E[Γ₄] ⊢ ok := hΓ₃.snoc ⟨_, hF3⟩
  have hα4 : L₀.E[Γ₄] ⊢ .var ⟨0, by omega⟩ : .sort lu := by
    simpa [Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₄.var ⟨0, by omega⟩
  have hCompatEq : L₀.E[Γ₄] ⊢ cL ≡ cR : .sort (lu.imax (lu.imax (Level.zero.imax Level.zero))) := by
    let Γ₄a := Γ₄.snoc (.var ⟨0, by omega⟩)
    have hΓ₄a : L₀.E[Γ₄a] ⊢ ok := hΓ₄.snoc ⟨_, hα4⟩
    have hα4a : L₀.E[Γ₄a] ⊢ .var ⟨0, by omega⟩ : .sort lu := by
      simpa [Γ₄a, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₄a.var ⟨0, by omega⟩
    let Γ₄ab := Γ₄a.snoc (.var ⟨0, by omega⟩)
    have hΓ₄ab : L₀.E[Γ₄ab] ⊢ ok := hΓ₄a.snoc ⟨_, hα4a⟩
    have hr4ab : L₀.E[Γ₄ab] ⊢ .var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by
      simpa [Γ₄ab, Γ₄a, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Quot.relType, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₄ab.var ⟨1, by omega⟩
    have ha4ab : L₀.E[Γ₄ab] ⊢ .var ⟨4, by omega⟩ : .var ⟨0, by omega⟩ := by
      simpa [Γ₄ab, Γ₄a, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₄ab.var ⟨4, by omega⟩
    have hb4ab : L₀.E[Γ₄ab] ⊢ .var ⟨5, by omega⟩ : .var ⟨0, by omega⟩ := by
      simpa [Γ₄ab, Γ₄a, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₄ab.var ⟨5, by omega⟩
    have hRA : L₀.E[Γ₄ab] ⊢ .app (.var ⟨1, by omega⟩) (.var ⟨4, by omega⟩) : .forallE (.var ⟨0, by omega⟩) .prop := by
      have ⟨_, hF⟩ := hr4ab.regular
      have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
      have h := DefeqR.appDF hd hc hr4ab ha4ab (hc.inst_congr ha4ab)
      simpa [Expr.prop, Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using h
    have hRAB : L₀.E[Γ₄ab] ⊢ .app (.app (.var ⟨1, by omega⟩) (.var ⟨4, by omega⟩)) (.var ⟨5, by omega⟩) : .sort .zero := by
      have ⟨_, hF⟩ := hRA.regular
      have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
      have h := DefeqR.appDF hd hc hRA hb4ab (hc.inst_congr hb4ab)
      simpa [Expr.prop, Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift] using h
    let Γ₄abh := Γ₄ab.snoc (.app (.app (.var ⟨1, by omega⟩) (.var ⟨4, by omega⟩)) (.var ⟨5, by omega⟩))
    have hΓ₄abh : L₀.E[Γ₄abh] ⊢ ok := hΓ₄ab.snoc ⟨_, hRAB⟩
    have hβ7 : L₀.E[Γ₄abh] ⊢ .var ⟨2, by omega⟩ : .sort lv := by
      simpa [Γ₄abh, Γ₄ab, Γ₄a, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₄abh.var ⟨2, by omega⟩
    have hf7 : L₀.E[Γ₄abh] ⊢ .var ⟨3, by omega⟩ : .forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩) := by
      simpa [Γ₄abh, Γ₄ab, Γ₄a, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₄abh.var ⟨3, by omega⟩
    have ha7 : L₀.E[Γ₄abh] ⊢ .var ⟨4, by omega⟩ : .var ⟨0, by omega⟩ := by
      simpa [Γ₄abh, Γ₄ab, Γ₄a, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₄abh.var ⟨4, by omega⟩
    have hb7 : L₀.E[Γ₄abh] ⊢ .var ⟨5, by omega⟩ : .var ⟨0, by omega⟩ := by
      simpa [Γ₄abh, Γ₄ab, Γ₄a, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₄abh.var ⟨5, by omega⟩
    have hFA7 : L₀.E[Γ₄abh] ⊢ .app (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩) : .var ⟨2, by omega⟩ := by
      have ⟨_, hF⟩ := hf7.regular
      have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
      have h := DefeqR.appDF hd hc hf7 ha7 (hc.inst_congr ha7)
      have h2 : ∀ x : Expr L₀.ζ ℓ 7,
          Fin.snoc (α := fun _ => Expr L₀.ζ ℓ 7) Expr.var x (2 : Fin 8) = Expr.var (2 : Fin 7) :=
        fun _ => by simp [Fin.snoc]; rfl
      simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, h2] using h
    have hFB7 : L₀.E[Γ₄abh] ⊢ .app (.var ⟨3, by omega⟩) (.var ⟨5, by omega⟩) : .var ⟨2, by omega⟩ := by
      have ⟨_, hF⟩ := hf7.regular
      have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
      have h := DefeqR.appDF hd hc hf7 hb7 (hc.inst_congr hb7)
      have h2 : ∀ x : Expr L₀.ζ ℓ 7,
          Fin.snoc (α := fun _ => Expr L₀.ζ ℓ 7) Expr.var x (2 : Fin 8) = Expr.var (2 : Fin 7) :=
        fun _ => by simp [Fin.snoc]; rfl
      simpa [Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift, h2] using h
    have hEqSat := sat_eq (L₀ := L₀) (ηq := ηq) hΓ₄abh hβ7 hFA7 hFB7
    have hP3 := DefeqR.forallEDF hRAB hEqSat hEqSat
    have hP2 := DefeqR.forallEDF hα4a hP3 hP3
    have hP1 := DefeqR.forallEDF hα4 hP2 hP2
    exact hP1
  have hΓ₅ : L₀.E[Γ₅] ⊢ ok := hΓ₄.snoc ⟨_, hCompatEq.left⟩
  have hα5 : L₀.E[Γ₅] ⊢ .var ⟨0, by omega⟩ : .sort lu := by
    simpa [Γ₅, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₅.var ⟨0, by omega⟩
  have hr5 : L₀.E[Γ₅] ⊢ .var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by
    simpa [Γ₅, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Quot.relType, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₅.var ⟨1, by omega⟩
  have hQSat := sat_quot (L₀ := L₀) (ηq := ηq) hΓ₅ hα5 hr5
  have hβ5 : L₀.E[Γ₅] ⊢ .var ⟨2, by omega⟩ : .sort lv := by
    simpa [Γ₅, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₅.var ⟨2, by omega⟩
  have hβ6L : L₀.E[Γ₅.snoc (.quot ηq lu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))] ⊢ .var ⟨2, by omega⟩ : .sort lv := by
    simpa [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hβ5.wk _
  have hPi5 := DefeqR.forallEDF hQSat hβ6L (hQSat.snocConv hβ6L)
  have hPi4 := DefeqR.forallEDF hCompatEq hPi5 (hCompatEq.snocConv hPi5)
  have hPi3 := DefeqR.forallEDF hF3 hPi4 hPi4
  have hPi2 := DefeqR.forallEDF .sortDF hPi3 hPi3
  have hPi1 := DefeqR.forallEDF hrel1 hPi2 hPi2
  have hPi0 := DefeqR.forallEDF .sortDF hPi1 hPi1
  refine Relation.TransGen.single
    ⟨lu.succ.imax ((lu.imax (lu.imax Level.one)).imax (lv.succ.imax ((lu.imax lv).imax ((lu.imax (lu.imax (Level.zero.imax Level.zero))).imax (lu.imax lv))))), ?_⟩
  convert hPi0 using 1
  · simp [HeadSpec.type, Ctx.pi, cL]
  · exact tr4_headTy_rhs L₀ ηq lu lv

private def tr4 : RawOpTrace S0 S4 :=
  RawOpTrace.snocQuotRole tr3 nQuotLift nQuot nEq dQuotLift occQuotLift occQuot occEq "lift" .lift (.inr (.inl ⟨rfl, rfl⟩))
    (by decide) ⟨rfl, rfl⟩ rfl
    (by simp [S4, mkWorld, decl4]) (by simp [S4, resOcc4])
    (by simp [S3, resOcc3, resOcc2, nQuot, nQuotMk])
    ⟨dQuot, by simp [S3, mkWorld, decl3, decl2, nQuot, nQuotMk], rfl, ⟨rfl, rfl⟩⟩
    ⟨rfl, rfl, rfl, rfl⟩
    (fun _ => ⟨nQuotMk, occQuotMk, ⟨rfl, rfl, rfl, rfl⟩⟩)
    (fun m dm hdm hq => by
      simp only [S3, mkWorld, decl3, decl2, decl1] at hdm
      by_cases a : m = nQuotMk
      · subst a; simp at hdm; subst hdm; simp [dQuotMk] at hq
      · simp only [ite_eq_right a] at hdm
        by_cases b : m = nQuot
        · subst b; simp at hdm; subst hdm; simp [dQuot] at hq
        · simp only [ite_eq_right b] at hdm
          by_cases c : m = nEq
          · subst c; simp at hdm; subst hdm; cases hq
          · simp only [ite_eq_right c] at hdm
            by_cases d1 : m = nEqRefl
            · subst d1; simp at hdm; subst hdm; cases hq
            · simp [d1] at hdm)
    mono34 ⟨rfl, rfl, fun _ _ _ _ => by simp [S4, S3]⟩
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (emptyCtx [pU, pV]) (fun _ => rfl) rfl rfl _ _ infer_quotLiftTy .whnfRefl
    (fun L₀ ηq ty₀ _ hnd hsl hQRes hQCo hERes hECo _ htyD _ {ℓ} ls hlen => by
      cases ls with
      | nil => cases hlen
      | cons lu rest =>
        cases rest with
        | nil => cases hlen
        | cons lv rest2 =>
          cases rest2 with
          | cons _ _ => cases hlen
          | nil => exact tr4_headTy L₀ ηq hnd hsl hQRes hQCo hERes hECo ty₀ htyD lu lv)

private def tr5 : RawOpTrace S0 S5 :=
  RawOpTrace.snocQuotRole tr4 nQuotInd nQuot nEq dQuotInd occQuotInd occQuot occEq "ind" .ind (.inr (.inr ⟨rfl, rfl⟩))
    (List.nodup_singleton pU) ⟨rfl, rfl⟩ rfl
    (by simp [S5, mkWorld, decl5]) (by simp [S5, resOcc5])
    (by simp [S4, resOcc4, resOcc3, resOcc2, nQuot, nQuotMk, nQuotLift])
    ⟨dQuot, by simp [S4, mkWorld, decl4, decl3, decl2, nQuot, nQuotMk, nQuotLift], rfl, ⟨rfl, rfl⟩⟩
    ⟨rfl, rfl, rfl, rfl⟩
    (fun _ => ⟨nQuotMk, occQuotMk, ⟨rfl, rfl, rfl, rfl⟩⟩)
    (fun m dm hdm hq => by
      simp only [S4, mkWorld, decl4, decl3, decl2, decl1] at hdm
      by_cases a0 : m = nQuotLift
      · subst a0; simp at hdm; subst hdm; simp [dQuotLift] at hq
      · simp only [ite_eq_right a0] at hdm
        by_cases a : m = nQuotMk
        · subst a; simp at hdm; subst hdm; simp [dQuotMk] at hq
        · simp only [ite_eq_right a] at hdm
          by_cases b : m = nQuot
          · subst b; simp at hdm; subst hdm; simp [dQuot] at hq
          · simp only [ite_eq_right b] at hdm
            by_cases c : m = nEq
            · subst c; simp at hdm; subst hdm; cases hq
            · simp only [ite_eq_right c] at hdm
              by_cases d1 : m = nEqRefl
              · subst d1; simp at hdm; subst hdm; cases hq
              · simp [d1] at hdm)
    mono45 ⟨rfl, rfl, fun _ _ _ _ => by simp [S5, S4]⟩
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (emptyCtx [pU]) (fun _ => rfl) rfl rfl _ _ infer_quotIndTy .whnfRefl
    (fun L₀ ηq ty₀ _ hnd hsl hQRes hQCo _ _ hMkFull htyD _ {ℓ} ls hlen => by
      cases ls with
      | nil => cases hlen
      | cons l rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          refine ⟨_, rfl, ?_⟩
          have ⟨hMkRes, hMkCo⟩ := hMkFull (.inr rfl) nQuotMk occQuotMk ⟨rfl, rfl, rfl, rfl⟩
          let uP : Level 1 := .param ⟨0, by decide⟩
          let qTerm (ℓ' : Nat) (l' : Level ℓ') := (HeadSpec.term {
            arity := 2,
            tele := #t[.sort l', Quot.relType (.var ⟨0, by omega⟩)],
            body := .quot ηq l' (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
            ret := .sort l' })
          let qMkTerm (ℓ' : Nat) (l' : Level ℓ') := (HeadSpec.term {
            arity := 3,
            tele := #t[.sort l', Quot.relType (.var ⟨0, by omega⟩), .var ⟨0, by omega⟩],
            body := .quotMk ηq l' (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩),
            ret := .quot ηq l' (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) })
          let tyMotR (ℓ' : Nat) (l' : Level ℓ') : Expr L₀.ζ ℓ' 2 :=
            .forallE (.app (.app (qTerm ℓ' l').wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)) (.sort .zero)
          let tyMinR (ℓ' : Nat) (l' : Level ℓ') : Expr L₀.ζ ℓ' 3 :=
            .forallE (.var ⟨0, by omega⟩)
              (.app (.var ⟨2, by omega⟩)
                (.app (.app (.app (qMkTerm ℓ' l').wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)) (.var ⟨3, by omega⟩)))
          let tyInd : Expr L₀.ζ 1 0 :=
            .forallE (.sort uP)
              (.forallE (Quot.relType (.var ⟨0, by omega⟩))
                (.forallE (tyMotR 1 uP)
                  (.forallE (tyMinR 1 uP)
                    (.forallE (.app (.app (qTerm 1 uP).wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩))
                      (.app (.var ⟨2, by omega⟩) (.var ⟨4, by omega⟩))))))
          have hTyIndEq : ty₀ = tyInd := by
            obtain ⟨d1, b1, rfl, hd1, hb1⟩ := inv_denotes_pi (d := eSortU) (b := eIndPi1) (by rw [hnd]; rfl) htyD
            obtain ⟨d2, b2, rfl, hd2, hb2⟩ := inv_denotes_pi (d := eRelPi) (b := eIndPi2) (by rw [hnd]; rfl) hb1
            obtain ⟨d2a, b2a, rfl, hd2a, hb2a⟩ := inv_denotes_pi (d := eB0) (b := eEqPi2) (by rw [hnd]; rfl) hd2
            obtain ⟨d2b, b2b, rfl, hd2b, hb2b⟩ := inv_denotes_pi (d := eB1) (b := eProp) (by rw [hnd]; rfl) hb2a
            obtain ⟨d3, b3, rfl, hd3, hb3⟩ := inv_denotes_pi (d := eIndMotive) (b := eIndPi3) (by rw [hnd]; rfl) hb2
            obtain ⟨d3a, b3a, rfl, hd3a, hb3a⟩ := inv_denotes_pi (d := eIndQuotAR2) (b := eProp) (by rw [hnd]; rfl) hd3
            obtain ⟨fQ21, aQ21, rfl, hfQ21, haQ21⟩ := inv_denotes_app (f := eIndQuotA2) (a := eB0) (by rw [hnd]; rfl) hd3a
            obtain ⟨fQ22, aQ22, rfl, hfQ22, haQ22⟩ := inv_denotes_app (f := eQuotConst) (a := eB1) (by rw [hnd]; rfl) hfQ21
            obtain ⟨d4, b4, rfl, hd4, hb4⟩ := inv_denotes_pi (d := eIndMinor) (b := eIndPi4) (by rw [hnd]; rfl) hb3
            obtain ⟨d4a, b4a, rfl, hd4a, hb4a⟩ := inv_denotes_pi (d := eB2) (b := eBetaMk) (by rw [hnd]; rfl) hd4
            obtain ⟨fBM, aBM, rfl, hfBM, haBM⟩ := inv_denotes_app (f := eB1) (a := eMkARA) (by rw [hnd]; rfl) hb4a
            obtain ⟨fMk1, aMk1, rfl, hfMk1, haMk1⟩ := inv_denotes_app (f := eMkAR) (a := eB0) (by rw [hnd]; rfl) haBM
            obtain ⟨fMk2, aMk2, rfl, hfMk2, haMk2⟩ := inv_denotes_app (f := eMkA) (a := eB2) (by rw [hnd]; rfl) hfMk1
            obtain ⟨fMk3, aMk3, rfl, hfMk3, haMk3⟩ := inv_denotes_app (f := eQuotMkConst) (a := eB3) (by rw [hnd]; rfl) hfMk2
            obtain ⟨d5, b5, rfl, hd5, hb5⟩ := inv_denotes_pi (d := eIndQuotAR4) (b := eBetaQ) (by rw [hnd]; rfl) hb4
            obtain ⟨fQ41, aQ41, rfl, hfQ41, haQ41⟩ := inv_denotes_app (f := eIndQuotA4) (a := eB2) (by rw [hnd]; rfl) hd5
            obtain ⟨fQ42, aQ42, rfl, hfQ42, haQ42⟩ := inv_denotes_app (f := eQuotConst) (a := eB3) (by rw [hnd]; rfl) hfQ41
            obtain ⟨fBQ, aBQ, rfl, hfBQ, haBQ⟩ := inv_denotes_app (f := eB2) (a := eB0) (by rw [hnd]; rfl) hb5
            have hU : ∀ j : Fin ([pU] : List U32).length, ([pU] : List U32)[j.val] = pU → j = ⟨0, by decide⟩ :=
              fun j _ => Fin.ext (by have := j.isLt; simp at this; dsimp; omega)
            have hS1 := inv_denotes_sortU (by rw [hnd]; rfl) (by rw [hsl]; rfl) hd1
            obtain ⟨_, h2a⟩ := inv_denotes_bound (idx := 0#u32) (by rw [hnd]; rfl) hd2a
            obtain ⟨_, h2b⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hnd]; rfl) hd2b
            have hP2 := inv_denotes_prop (by rw [hnd]; rfl) (by rw [hsl]; rfl) hb2b
            have hQC2 := inv_denotes_quotConst (by rw [hnd]; rfl) (by rw [hsl]; rfl) hU hQRes hQCo hfQ22
            obtain ⟨_, hQ22a⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hnd]; rfl) haQ22
            obtain ⟨_, hQ21a⟩ := inv_denotes_bound (idx := 0#u32) (by rw [hnd]; rfl) haQ21
            have hP3 := inv_denotes_prop (by rw [hnd]; rfl) (by rw [hsl]; rfl) hb3a
            obtain ⟨_, h4a⟩ := inv_denotes_bound (idx := 2#u32) (by rw [hnd]; rfl) hd4a
            obtain ⟨_, hBMf⟩ := inv_denotes_bound (idx := 1#u32) (by rw [hnd]; rfl) hfBM
            have hMkC := inv_denotes_quotMkConst (by rw [hnd]; rfl) (by rw [hsl]; rfl) hMkRes hMkCo hfMk3
            obtain ⟨_, hMk3a⟩ := inv_denotes_bound (idx := 3#u32) (by rw [hnd]; rfl) haMk3
            obtain ⟨_, hMk2a⟩ := inv_denotes_bound (idx := 2#u32) (by rw [hnd]; rfl) haMk2
            obtain ⟨_, hMk1a⟩ := inv_denotes_bound (idx := 0#u32) (by rw [hnd]; rfl) haMk1
            have hQC4 := inv_denotes_quotConst (by rw [hnd]; rfl) (by rw [hsl]; rfl) hU hQRes hQCo hfQ42
            obtain ⟨_, hQ42a⟩ := inv_denotes_bound (idx := 3#u32) (by rw [hnd]; rfl) haQ42
            obtain ⟨_, hQ41a⟩ := inv_denotes_bound (idx := 2#u32) (by rw [hnd]; rfl) haQ41
            obtain ⟨_, hBQf⟩ := inv_denotes_bound (idx := 2#u32) (by rw [hnd]; rfl) hfBQ
            obtain ⟨_, hBQa⟩ := inv_denotes_bound (idx := 0#u32) (by rw [hnd]; rfl) haBQ
            rw [hS1, h2a, h2b, hP2, hQC2, hQ22a, hQ21a, hP3, h4a, hBMf, hMkC, hMk3a, hMk2a, hMk1a,
              hQC4, hQ42a, hQ41a, hBQf, hBQa]
            rfl
          subst hTyIndEq
          let Γ₁ : Metalean.Ctx L₀.ζ ℓ 0 1 := #t[.sort l]
          let Γ₂ : Metalean.Ctx L₀.ζ ℓ 0 2 := Γ₁.snoc (Quot.relType (.var ⟨0, by omega⟩))
          let mL : Expr L₀.ζ ℓ 2 := Quot.motiveType ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
          let mR : Expr L₀.ζ ℓ 2 := tyMotR ℓ l
          let Γ₃ : Metalean.Ctx L₀.ζ ℓ 0 3 := Γ₂.snoc mL
          let minL : Expr L₀.ζ ℓ 3 := Quot.minorType ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
          let minR : Expr L₀.ζ ℓ 3 := tyMinR ℓ l
          let Γ₄ : Metalean.Ctx L₀.ζ ℓ 0 4 := Γ₃.snoc minL
          have hΓ₁ : L₀.E[Γ₁] ⊢ ok := Tele.Forall.snoc .nil ⟨_, .sortDF⟩
          have hα1 : L₀.E[Γ₁] ⊢ .var ⟨0, by omega⟩ : .sort l := by
            simpa [Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₁.var ⟨0, by omega⟩
          have hrel1 := Quot.relType_congr hα1
          have hΓ₂ : L₀.E[Γ₂] ⊢ ok := hΓ₁.snoc ⟨_, hrel1⟩
          have hα2 : L₀.E[Γ₂] ⊢ .var ⟨0, by omega⟩ : .sort l := by
            simpa [Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₂.var ⟨0, by omega⟩
          have hr2 : L₀.E[Γ₂] ⊢ .var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by
            simpa [Γ₂, Γ₁, Ctx.get, Quot.relType, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₂.var ⟨1, by omega⟩
          have hQSat2 := sat_quot (L₀ := L₀) (ηq := ηq) hΓ₂ hα2 hr2
          have hMotEq : L₀.E[Γ₂] ⊢ mL ≡ mR : .sort (l.imax .one) :=
            DefeqR.forallEDF hQSat2 .sortDF .sortDF
          have hΓ₃ : L₀.E[Γ₃] ⊢ ok := hΓ₂.snoc ⟨_, hMotEq.left⟩
          have hα3 : L₀.E[Γ₃] ⊢ .var ⟨0, by omega⟩ : .sort l := by
            simpa [Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₃.var ⟨0, by omega⟩
          have hMinEq : L₀.E[Γ₃] ⊢ minL ≡ minR : .sort (l.imax .zero) := by
            let Γ₃a := Γ₃.snoc (.var ⟨0, by omega⟩)
            have hΓ₃a : L₀.E[Γ₃a] ⊢ ok := hΓ₃.snoc ⟨_, hα3⟩
            have hα3a : L₀.E[Γ₃a] ⊢ .var ⟨0, by omega⟩ : .sort l := by
              simpa [Γ₃a, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₃a.var ⟨0, by omega⟩
            have hr3a : L₀.E[Γ₃a] ⊢ .var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by
              simpa [Γ₃a, Γ₃, Γ₂, Γ₁, Ctx.get, Quot.relType, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₃a.var ⟨1, by omega⟩
            have hβ3a : L₀.E[Γ₃a] ⊢ .var ⟨2, by omega⟩ : .forallE (.quot ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) .prop := by
              simpa [Γ₃a, Γ₃, Γ₂, Γ₁, mL, Quot.motiveType, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₃a.var ⟨2, by omega⟩
            have ha3a : L₀.E[Γ₃a] ⊢ .var ⟨3, by omega⟩ : .var ⟨0, by omega⟩ := by
              simpa [Γ₃a, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₃a.var ⟨3, by omega⟩
            have hMkSat := sat_quotMk (L₀ := L₀) (ηq := ηq) hΓ₃a hα3a hr3a ha3a
            have ⟨_, hF⟩ := hβ3a.regular
            have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
            have hBody := DefeqR.appDF hd hc hβ3a hMkSat (hc.inst_congr hMkSat)
            have hBody' : L₀.E[Γ₃a] ⊢ .app (.var ⟨2, by omega⟩) (.quotMk ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨3, by omega⟩)) ≡
                .app (.var ⟨2, by omega⟩) (.app (.app (.app (qMkTerm ℓ l).wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)) (.var ⟨3, by omega⟩)) : .sort .zero := by
              simpa [qMkTerm, Expr.prop, Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift] using hBody
            exact DefeqR.forallEDF hα3 hBody' hBody'
          have hΓ₄ : L₀.E[Γ₄] ⊢ ok := hΓ₃.snoc ⟨_, hMinEq.left⟩
          have hα4 : L₀.E[Γ₄] ⊢ .var ⟨0, by omega⟩ : .sort l := by
            simpa [Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₄.var ⟨0, by omega⟩
          have hr4 : L₀.E[Γ₄] ⊢ .var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by
            simpa [Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Quot.relType, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₄.var ⟨1, by omega⟩
          have hQSat4 := sat_quot (L₀ := L₀) (ηq := ηq) hΓ₄ hα4 hr4
          let Γ₅ := Γ₄.snoc (.quot ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
          have hΓ₅ : L₀.E[Γ₅] ⊢ ok := hΓ₄.snoc ⟨_, hQSat4.left⟩
          have hβ5 : L₀.E[Γ₅] ⊢ .var ⟨2, by omega⟩ : .forallE (.quot ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) .prop := by
            simpa [Γ₅, Γ₄, Γ₃, Γ₂, Γ₁, mL, Quot.motiveType, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₅.var ⟨2, by omega⟩
          have hq5 : L₀.E[Γ₅] ⊢ .var ⟨4, by omega⟩ : .quot ηq l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) := by
            simpa [Γ₅, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using hΓ₅.var ⟨4, by omega⟩
          have hRet5 : L₀.E[Γ₅] ⊢ .app (.var ⟨2, by omega⟩) (.var ⟨4, by omega⟩) : .sort .zero := by
            have ⟨_, hF⟩ := hβ5.regular
            have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hF.forallE_inv
            have h := DefeqR.appDF hd hc hβ5 hq5 (hc.inst_congr hq5)
            simpa [Expr.prop, Expr.inst, Expr.subst, Subst.extend, Subst.id, Subst.lift] using h
          have hPi4 := DefeqR.forallEDF hQSat4 hRet5 (hQSat4.snocConv hRet5)
          have hPi3 := DefeqR.forallEDF hMinEq hPi4 (hMinEq.snocConv hPi4)
          have hPi2 := DefeqR.forallEDF hMotEq hPi3 (hMotEq.snocConv hPi3)
          have hPi1 := DefeqR.forallEDF hrel1 hPi2 hPi2
          have hPi0 := DefeqR.forallEDF .sortDF hPi1 hPi1
          refine Relation.TransGen.single ⟨l.succ.imax ((l.imax (l.imax Level.one)).imax ((l.imax Level.one).imax ((l.imax Level.zero).imax (l.imax Level.zero)))), ?_⟩
          convert hPi0 using 1
          · simp [HeadSpec.type, Ctx.pi, mL, minL]
          · simp only [tyInd, tyMotR, tyMinR, qTerm, qMkTerm, uP, HeadSpec.term, Quot.relType, Expr.prop,
              Ctx.lam]
            rfl)

def quotTrace : RawOpTrace S0 S6 :=
  RawOpTrace.snocAxiom tr5 nSorry dSorry occSorry (List.nodup_singleton pU) ⟨rfl, rfl⟩ rfl
    (by simp [S6, mkWorld, decl6]) (by simp [S6, resOcc6])
    mono56 ⟨rfl, rfl, rfl⟩
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (emptyCtx [pU]) (fun _ => rfl) rfl rfl
    (.sort ((Lvl.param pU).succ.imax (Lvl.param pU))) ((Lvl.param pU).succ.imax (Lvl.param pU))
    (.inferPi (W := S5.W) (k := 0) rfl
      (.inferSort rfl rfl (fun _ => ⟨allows_param pU, fun _ => .param rfl (by simp [emptyCtx])⟩))
      .whnfRefl (.sort rfl rfl rfl) (cenv_empty_below 0) (CVal.Below.sort (k := 0))
      (.inferBound rfl (by rfl) (.vNeutral .headRigid .spineNil)) .whnfRefl)
    .whnfRefl

private theorem wNodes_const {k : Nat} (hk : k ≤ 63) {c us} (h : wNodes k = some (.Const c us)) :
    c = nEq ∨ c = nQuot ∨ c = nQuotMk := by
  have hall : ∀ i : Fin 64, wNodes i.val = some (.Const c us) → c = nEq ∨ c = nQuot ∨ c = nQuotMk := by
    intro i; fin_cases i <;> simp [wNodes]
    · intro hc _; exact .inl hc.symm
    · intro hc _; exact .inr (.inl hc.symm)
    · intro hc _; exact .inl hc.symm
    · intro hc _; exact .inr (.inr hc.symm)
  exact hall ⟨k, by omega⟩ h

private theorem wNodes_app {k : Nat} (hk : k ≤ 63) {f a} (h : wNodes k = some (.App f a)) :
    f.val ≤ 63 ∧ a.val ≤ 63 := by
  have hall : ∀ i : Fin 64, wNodes i.val = some (.App f a) → f.val ≤ 63 ∧ a.val ≤ 63 := by
    intro i; fin_cases i <;> simp [wNodes] <;> (rintro rfl rfl; decide)
  exact hall ⟨k, by omega⟩ h

private theorem wNodes_pi {k : Nat} (hk : k ≤ 63) {d b} (h : wNodes k = some (.Pi d b)) :
    d.val ≤ 63 ∧ b.val ≤ 63 := by
  have hall : ∀ i : Fin 64, wNodes i.val = some (.Pi d b) → d.val ≤ 63 ∧ b.val ≤ 63 := by
    intro i; fin_cases i <;> simp [wNodes] <;> (rintro rfl rfl; decide)
  exact hall ⟨k, by omega⟩ h

private theorem wNodes_no_lam {k : Nat} (hk : k ≤ 63) {d b} (h : wNodes k = some (.Lam d b)) : False := by
  have hall : ∀ i : Fin 64, wNodes i.val = some (.Lam d b) → False := by
    intro i; fin_cases i <;> simp [wNodes]
  exact hall ⟨k, by omega⟩ h

private theorem wNodes_no_let {k : Nat} (hk : k ≤ 63) {t v b} (h : wNodes k = some (.Let t v b)) : False := by
  have hall : ∀ i : Fin 64, wNodes i.val = some (.Let t v b) → False := by
    intro i; fin_cases i <;> simp [wNodes]
  exact hall ⟨k, by omega⟩ h

private theorem wNodes_no_proj {k : Nat} (hk : k ≤ 63) {o f s} (h : wNodes k = some (.Proj o f s)) : False := by
  have hall : ∀ i : Fin 64, wNodes i.val = some (.Proj o f s) → False := by
    intro i; fin_cases i <;> simp [wNodes]
  exact hall ⟨k, by omega⟩ h

private theorem wNodes_no_free {k : Nat} (hk : k ≤ 63) {fv} (h : wNodes k = some (.Free fv)) : False := by
  have hall : ∀ i : Fin 64, wNodes i.val = some (.Free fv) → False := by
    intro i; fin_cases i <;> simp [wNodes]
  exact hall ⟨k, by omega⟩ h

private theorem wNodes_no_str {k : Nat} (hk : k ≤ 63) {s} (h : wNodes k = some (.Str s)) : False := by
  have hall : ∀ i : Fin 64, wNodes i.val = some (.Str s) → False := by
    intro i; fin_cases i <;> simp [wNodes]
  exact hall ⟨k, by omega⟩ h

private theorem clean_of_no_drop {W : World} {S_drop : U32 → Bool}
    (hNode : ∀ e, W.node e = wNodes e.val)
    (hNoDrop : S_drop nEq = false ∧ S_drop nQuot = false ∧ S_drop nQuotMk = false)
    (e : U32) (he : e.val ≤ 63) : CleanTerm W S_drop (fun _ => False) e := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hct
    induction hct with
    | const hc =>
      rw [hNode] at hc
      rcases wNodes_const he hc with rfl | rfl | rfl
      · exact hNoDrop.1
      · exact hNoDrop.2.1
      · exact hNoDrop.2.2
    | appL hc _ ih => rw [hNode] at hc; exact ih (wNodes_app he hc).1
    | appR hc _ ih => rw [hNode] at hc; exact ih (wNodes_app he hc).2
    | piDom hc _ ih => rw [hNode] at hc; exact ih (wNodes_pi he hc).1
    | piBody hc _ ih => rw [hNode] at hc; exact ih (wNodes_pi he hc).2
    | lamDom hc _ _ | lamBody hc _ _ => rw [hNode] at hc; exact (wNodes_no_lam he hc).elim
    | letTy hc _ _ | letVal hc _ _ | letBody hc _ _ => rw [hNode] at hc; exact (wNodes_no_let he hc).elim
    | projRecv hc _ _ | projOwner hc => rw [hNode] at hc; exact (wNodes_no_proj he hc).elim
  · intro k hcf
    induction hcf with
    | free hc => rw [hNode] at hc; exact wNodes_no_free he hc
    | appL hc _ ih => rw [hNode] at hc; exact ih (wNodes_app he hc).1
    | appR hc _ ih => rw [hNode] at hc; exact ih (wNodes_app he hc).2
    | piDom hc _ ih => rw [hNode] at hc; exact ih (wNodes_pi he hc).1
    | piBody hc _ ih => rw [hNode] at hc; exact ih (wNodes_pi he hc).2
    | lamDom hc _ _ | lamBody hc _ _ => rw [hNode] at hc; exact wNodes_no_lam he hc
    | letTy hc _ _ | letVal hc _ _ | letBody hc _ _ => rw [hNode] at hc; exact wNodes_no_let he hc
    | projRecv hc _ _ => rw [hNode] at hc; exact wNodes_no_proj he hc
  · intro hcs; exfalso
    induction hcs with
    | str hc => rw [hNode] at hc; exact wNodes_no_str he hc
    | appL hc _ ih => rw [hNode] at hc; exact ih (wNodes_app he hc).1
    | appR hc _ ih => rw [hNode] at hc; exact ih (wNodes_app he hc).2
    | piDom hc _ ih => rw [hNode] at hc; exact ih (wNodes_pi he hc).1
    | piBody hc _ ih => rw [hNode] at hc; exact ih (wNodes_pi he hc).2
    | lamDom hc _ _ | lamBody hc _ _ => rw [hNode] at hc; exact wNodes_no_lam he hc
    | letTy hc _ _ | letVal hc _ _ | letBody hc _ _ => rw [hNode] at hc; exact wNodes_no_let he hc
    | projRecv hc _ _ => rw [hNode] at hc; exact wNodes_no_proj he hc

private theorem emptyKnown_clean (W : World) (S_drop : U32 → Bool) (hk : W.known = emptyKnown) :
    KnownClean W S_drop := by
  simp only [KnownClean, hk, emptyKnown]
  exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem stateClosed_of_allKept {S : RawState}
    (hNode : ∀ e, S.W.node e = wNodes e.val)
    (hDropEq : dropOfKeep S.resOcc quotKeep nEq = false)
    (hDropRefl : dropOfKeep S.resOcc quotKeep nEqRefl = false)
    (hDropQ : dropOfKeep S.resOcc quotKeep nQuot = false)
    (hDropMk : dropOfKeep S.resOcc quotKeep nQuotMk = false)
    (hDecls : ∀ n d, S.W.decl n = some d →
      (n = nEq ∧ d = dEq) ∨ (n = nEqRefl ∧ d = dEqRefl) ∨ (n = nQuot ∧ d = dQuot) ∨
      (n = nQuotMk ∧ d = dQuotMk) ∨ (n = nQuotLift ∧ d = dQuotLift) ∨ (n = nQuotInd ∧ d = dQuotInd)) :
    StatePreErasureClosed S quotKeep := by
  intro n d hd _
  have hClean : ∀ e : U32, e.val ≤ 63 → CleanTerm S.W (dropOfKeep S.resOcc quotKeep) (fun _ => False) e :=
    clean_of_no_drop hNode ⟨hDropEq, hDropQ, hDropMk⟩
  rcases hDecls n d hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hT := hClean eEqTy (by decide)
    refine ⟨fun m he => ?_, hT.1, hT.2.1, hT.2.2, (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
    cases he with
    | ty h1 h2 => rw [hd] at h1; cases h1; exact hT.1 m h2
    | indCtor h1 h2 h3 => rw [hd] at h1; cases h1; cases h2; simp [vec1] at h3; subst h3; exact hDropRefl
    | indAll h1 h2 h3 => rw [hd] at h1; cases h1; cases h2; simp [vec1] at h3; subst h3; exact hDropEq
    | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | ctorInduct h1 h2 | recInduct h1 h2 =>
      rw [hd] at h1; cases h1; cases h2
  · have hT := hClean eEqReflTy (by decide)
    refine ⟨fun m he => ?_, hT.1, hT.2.1, hT.2.2, (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
    cases he with
    | ty h1 h2 => rw [hd] at h1; cases h1; exact hT.1 m h2
    | ctorInduct h1 h2 => rw [hd] at h1; cases h1; cases h2; exact hDropEq
    | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | recInduct h1 h2 | indCtor h1 h2 _ | indAll h1 h2 _ =>
      rw [hd] at h1; cases h1; cases h2
  · have hT := hClean eQuotTy (by decide)
    refine ⟨fun m he => ?_, hT.1, hT.2.1, hT.2.2, (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
    cases he with
    | ty h1 h2 => rw [hd] at h1; cases h1; exact hT.1 m h2
    | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | ctorInduct h1 h2 | recInduct h1 h2 | indCtor h1 h2 _ | indAll h1 h2 _ =>
      rw [hd] at h1; cases h1; cases h2
  · have hT := hClean eQuotMkTy (by decide)
    refine ⟨fun m he => ?_, hT.1, hT.2.1, hT.2.2, (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
    cases he with
    | ty h1 h2 => rw [hd] at h1; cases h1; exact hT.1 m h2
    | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | ctorInduct h1 h2 | recInduct h1 h2 | indCtor h1 h2 _ | indAll h1 h2 _ =>
      rw [hd] at h1; cases h1; cases h2
  · have hT := hClean eQuotLiftTy (by decide)
    refine ⟨fun m he => ?_, hT.1, hT.2.1, hT.2.2, (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
    cases he with
    | ty h1 h2 => rw [hd] at h1; cases h1; exact hT.1 m h2
    | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | ctorInduct h1 h2 | recInduct h1 h2 | indCtor h1 h2 _ | indAll h1 h2 _ =>
      rw [hd] at h1; cases h1; cases h2
  · have hT := hClean eQuotIndTy (by decide)
    refine ⟨fun m he => ?_, hT.1, hT.2.1, hT.2.2, (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
    cases he with
    | ty h1 h2 => rw [hd] at h1; cases h1; exact hT.1 m h2
    | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | ctorInduct h1 h2 | recInduct h1 h2 | indCtor h1 h2 _ | indAll h1 h2 _ =>
      rw [hd] at h1; cases h1; cases h2

private theorem stateClosed_S0 : StatePreErasureClosed S0 quotKeep := fun _ _ h => by cases h
private theorem stateClosed_S0n : StatePreErasureClosed S0n quotKeep := fun _ _ h => by cases h

private theorem no_const_eEqTy {W : World} (hNode : ∀ e, W.node e = wNodes e.val) :
    ∀ m, ¬ CTermNames W.node eEqTy m := by
  have hAux : ∀ e : U32, (e = eProp ∨ e = eSortU ∨ e = eB0 ∨ e = eB1 ∨ e = eEqPi2 ∨ e = eEqPi1 ∨ e = eEqTy) →
      ∀ m, ¬ CTermNames W.node e m := by
    intro e he m hct
    induction hct with
    | const hc =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eEqPi2, eEqPi1, eEqTy] at hc
    | piDom hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eEqPi2, eEqPi1, eEqTy] at hc
      · exact ih (.inr (.inr (.inr (.inl hc.1.symm))))
      · exact ih (.inr (.inr (.inl hc.1.symm)))
      · exact ih (.inr (.inl hc.1.symm))
    | piBody hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eEqPi2, eEqPi1, eEqTy] at hc
      · exact ih (.inl hc.2.symm)
      · exact ih (.inr (.inr (.inr (.inr (.inl hc.2.symm)))))
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inl hc.2.symm))))))
    | appL hc _ _ | appR hc _ _ | lamDom hc _ _ | lamBody hc _ _
    | letTy hc _ _ | letVal hc _ _ | letBody hc _ _ | projRecv hc _ _ | projOwner hc =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eEqPi2, eEqPi1, eEqTy] at hc
  exact hAux eEqTy (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))

private theorem no_const_eEqPi1 {W : World} (hNode : ∀ e, W.node e = wNodes e.val) :
    ∀ m, ¬ CTermNames W.node eEqPi1 m :=
  fun m h => no_const_eEqTy hNode m (.piBody (by rw [hNode]; rfl) h)

private theorem no_const_eQuotTy {W : World} (hNode : ∀ e, W.node e = wNodes e.val) :
    ∀ m, ¬ CTermNames W.node eQuotTy m := by
  have hAux : ∀ e : U32, (e = eProp ∨ e = eSortU ∨ e = eB0 ∨ e = eB1 ∨ e = eEqPi2 ∨ e = eRelPi ∨ e = eQuotPi1 ∨ e = eQuotTy) →
      ∀ m, ¬ CTermNames W.node e m := by
    intro e he m hct
    induction hct with
    | const hc =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eEqPi2, eRelPi, eQuotPi1, eQuotTy] at hc
    | piDom hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eEqPi2, eRelPi, eQuotPi1, eQuotTy] at hc
      · exact ih (.inr (.inr (.inr (.inl hc.1.symm))))
      · exact ih (.inr (.inr (.inl hc.1.symm)))
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inl hc.1.symm))))))
      · exact ih (.inr (.inl hc.1.symm))
    | piBody hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eEqPi2, eRelPi, eQuotPi1, eQuotTy] at hc
      · exact ih (.inl hc.2.symm)
      · exact ih (.inr (.inr (.inr (.inr (.inl hc.2.symm)))))
      · exact ih (.inr (.inl hc.2.symm))
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inr (.inl hc.2.symm)))))))
    | appL hc _ _ | appR hc _ _ | lamDom hc _ _ | lamBody hc _ _
    | letTy hc _ _ | letVal hc _ _ | letBody hc _ _ | projRecv hc _ _ | projOwner hc =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eEqPi2, eRelPi, eQuotPi1, eQuotTy] at hc
  exact hAux eQuotTy (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))

private theorem only_nEq_eEqReflTy {W : World} (hNode : ∀ e, W.node e = wNodes e.val) :
    ∀ m, CTermNames W.node eEqReflTy m → m = nEq := by
  have hAux : ∀ e : U32, (e = eSortU ∨ e = eB0 ∨ e = eB1 ∨ e = eEqConst ∨ e = eEqA ∨ e = eEqAA ∨ e = eEqAAA ∨ e = eEqReflPi1 ∨ e = eEqReflTy) →
      ∀ m, CTermNames W.node e m → m = nEq := by
    intro e he m hct
    induction hct with
    | const hc =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eSortU, eB0, eB1, eEqConst, eEqA, eEqAA, eEqAAA, eEqReflPi1, eEqReflTy] at hc
      exact hc.1.symm
    | appL hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eSortU, eB0, eB1, eEqConst, eEqA, eEqAA, eEqAAA, eEqReflPi1, eEqReflTy] at hc
      · exact ih (.inr (.inr (.inr (.inl hc.1.symm))))
      · exact ih (.inr (.inr (.inr (.inr (.inl hc.1.symm)))))
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inl hc.1.symm))))))
    | appR hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eSortU, eB0, eB1, eEqConst, eEqA, eEqAA, eEqAAA, eEqReflPi1, eEqReflTy] at hc
      · exact ih (.inr (.inr (.inl hc.2.symm)))
      · exact ih (.inr (.inl hc.2.symm))
      · exact ih (.inr (.inl hc.2.symm))
    | piDom hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eSortU, eB0, eB1, eEqConst, eEqA, eEqAA, eEqAAA, eEqReflPi1, eEqReflTy] at hc
      · exact ih (.inr (.inl hc.1.symm))
      · exact ih (.inl hc.1.symm)
    | piBody hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eSortU, eB0, eB1, eEqConst, eEqA, eEqAA, eEqAAA, eEqReflPi1, eEqReflTy] at hc
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inr (.inl hc.2.symm)))))))
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hc.2.symm))))))))
    | lamDom hc _ _ | lamBody hc _ _ | letTy hc _ _ | letVal hc _ _ | letBody hc _ _ | projRecv hc _ _ | projOwner hc =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eSortU, eB0, eB1, eEqConst, eEqA, eEqAA, eEqAAA, eEqReflPi1, eEqReflTy] at hc
  exact hAux eEqReflTy (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))

private theorem no_str_wNodes {W : World} (hNode : ∀ e, W.node e = wNodes e.val)
    (e : U32) (he : e.val ≤ 63) : ¬ CTermHasStr W.node e := by
  intro hcs
  induction hcs with
  | str hc => rw [hNode] at hc; exact wNodes_no_str he hc
  | appL hc _ ih => rw [hNode] at hc; exact ih (wNodes_app he hc).1
  | appR hc _ ih => rw [hNode] at hc; exact ih (wNodes_app he hc).2
  | piDom hc _ ih => rw [hNode] at hc; exact ih (wNodes_pi he hc).1
  | piBody hc _ ih => rw [hNode] at hc; exact ih (wNodes_pi he hc).2
  | lamDom hc _ _ | lamBody hc _ _ => rw [hNode] at hc; exact wNodes_no_lam he hc
  | letTy hc _ _ | letVal hc _ _ | letBody hc _ _ => rw [hNode] at hc; exact wNodes_no_let he hc
  | projRecv hc _ _ => rw [hNode] at hc; exact wNodes_no_proj he hc

private theorem only_nQuot_eQuotMkTy {W : World} (hNode : ∀ e, W.node e = wNodes e.val) :
    ∀ m, CTermNames W.node eQuotMkTy m → m = nQuot := by
  have hAux : ∀ e : U32,
      (e = eProp ∨ e = eSortU ∨ e = eB0 ∨ e = eB1 ∨ e = eB2 ∨ e = eEqPi2 ∨ e = eRelPi ∨
       e = eQuotConst ∨ e = eQuotA ∨ e = eQuotAR ∨ e = eQuotMkPi2 ∨ e = eQuotMkPi1 ∨ e = eQuotMkTy) →
      ∀ m, CTermNames W.node e m → m = nQuot := by
    intro e he m hct
    induction hct with
    | const hc =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eB2, eEqPi2, eRelPi, eQuotConst, eQuotA, eQuotAR, eQuotMkPi2, eQuotMkPi1, eQuotMkTy] at hc
      exact hc.1.symm
    | appL hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eB2, eEqPi2, eRelPi, eQuotConst, eQuotA, eQuotAR, eQuotMkPi2, eQuotMkPi1, eQuotMkTy] at hc
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hc.1.symm))))))))
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hc.1.symm)))))))))
    | appR hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eB2, eEqPi2, eRelPi, eQuotConst, eQuotA, eQuotAR, eQuotMkPi2, eQuotMkPi1, eQuotMkTy] at hc
      · exact ih (.inr (.inr (.inr (.inr (.inl hc.2.symm)))))
      · exact ih (.inr (.inr (.inr (.inl hc.2.symm))))
    | piDom hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eB2, eEqPi2, eRelPi, eQuotConst, eQuotA, eQuotAR, eQuotMkPi2, eQuotMkPi1, eQuotMkTy] at hc
      · exact ih (.inr (.inr (.inr (.inl hc.1.symm))))
      · exact ih (.inr (.inr (.inl hc.1.symm)))
      · exact ih (.inr (.inr (.inr (.inl hc.1.symm))))
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inr (.inl hc.1.symm)))))))
      · exact ih (.inr (.inl hc.1.symm))
    | piBody hc _ ih =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eB2, eEqPi2, eRelPi, eQuotConst, eQuotA, eQuotAR, eQuotMkPi2, eQuotMkPi1, eQuotMkTy] at hc
      · exact ih (.inl hc.2.symm)
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inl hc.2.symm))))))
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hc.2.symm))))))))))
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hc.2.symm)))))))))))
      · exact ih (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hc.2.symm))))))))))))
    | lamDom hc _ _ | lamBody hc _ _ | letTy hc _ _ | letVal hc _ _ | letBody hc _ _ | projRecv hc _ _ | projOwner hc =>
      rw [hNode] at hc
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wNodes, eProp, eSortU, eB0, eB1, eB2, eEqPi2, eRelPi, eQuotConst, eQuotA, eQuotAR, eQuotMkPi2, eQuotMkPi1, eQuotMkTy] at hc
  exact hAux eQuotMkTy (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))

private theorem stateClosed_S1 : StatePreErasureClosed S1 quotKeep := by
  intro n d hd _
  have hDropEq : dropOfKeep S1.resOcc quotKeep nEq = false := by simp [dropOfKeep, KeepName, S1, resOcc1, quotKeep]
  have hDropRefl : dropOfKeep S1.resOcc quotKeep nEqRefl = false := by
    simp [dropOfKeep, KeepName, S1, resOcc1, quotKeep, nEq, nEqRefl]
  have hFreeStr := fun e (he : e.val ≤ 63) =>
    clean_of_no_drop (W := S1.W) (S_drop := fun _ => false) (fun _ => rfl) ⟨rfl, rfl, rfl⟩ e he
  have hCleanEq : CleanTerm S1.W (dropOfKeep S1.resOcc quotKeep) (fun _ => False) eEqTy :=
    ⟨fun m h => (no_const_eEqTy (W := S1.W) (fun _ => rfl) m h).elim,
     (hFreeStr eEqTy (by decide)).2.1, fun h => (no_str_wNodes (W := S1.W) (fun _ => rfl) eEqTy (by decide) h).elim⟩
  have hCleanRefl : CleanTerm S1.W (dropOfKeep S1.resOcc quotKeep) (fun _ => False) eEqReflTy :=
    ⟨fun m h => by rw [only_nEq_eEqReflTy (W := S1.W) (fun _ => rfl) m h]; exact hDropEq,
     (hFreeStr eEqReflTy (by decide)).2.1, fun h => (no_str_wNodes (W := S1.W) (fun _ => rfl) eEqReflTy (by decide) h).elim⟩
  simp only [S1, mkWorld, decl1] at hd
  by_cases a : n = nEq
  · subst a; simp at hd; subst hd
    refine ⟨fun m he => ?_, hCleanEq.1, hCleanEq.2.1, hCleanEq.2.2,
      (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
    have hd1 : S1.W.decl nEq = some dEq := by simp [S1, mkWorld, decl1]
    cases he with
    | ty h1 h2 => rw [hd1] at h1; cases h1; exact hCleanEq.1 m h2
    | indCtor h1 h2 h3 => rw [hd1] at h1; cases h1; cases h2; simp [vec1] at h3; subst h3; exact hDropRefl
    | indAll h1 h2 h3 => rw [hd1] at h1; cases h1; cases h2; simp [vec1] at h3; subst h3; exact hDropEq
    | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | ctorInduct h1 h2 | recInduct h1 h2 =>
      rw [hd1] at h1; cases h1; cases h2
  · simp only [ite_eq_right a] at hd
    by_cases b : n = nEqRefl
    · subst b; simp at hd; subst hd
      refine ⟨fun m he => ?_, hCleanRefl.1, hCleanRefl.2.1, hCleanRefl.2.2,
        (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
      have hd1 : S1.W.decl nEqRefl = some dEqRefl := by simp [S1, mkWorld, decl1, nEq, nEqRefl]
      cases he with
      | ty h1 h2 => rw [hd1] at h1; cases h1; exact hCleanRefl.1 m h2
      | ctorInduct h1 h2 => rw [hd1] at h1; cases h1; cases h2; exact hDropEq
      | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | recInduct h1 h2 | indCtor h1 h2 _ | indAll h1 h2 _ =>
        rw [hd1] at h1; cases h1; cases h2
    · simp [b] at hd

private theorem stateClosed_S2 : StatePreErasureClosed S2 quotKeep := by
  intro n d hd _
  have hDropEq : dropOfKeep S2.resOcc quotKeep nEq = false := by
    simp [dropOfKeep, KeepName, S2, resOcc2, resOcc1, quotKeep, nEq, nQuot]
  have hDropRefl : dropOfKeep S2.resOcc quotKeep nEqRefl = false := by
    simp [dropOfKeep, KeepName, S2, resOcc2, resOcc1, quotKeep, nEqRefl, nEq, nQuot]
  have hFreeStr := fun e (he : e.val ≤ 63) =>
    clean_of_no_drop (W := S2.W) (S_drop := fun _ => false) (fun _ => rfl) ⟨rfl, rfl, rfl⟩ e he
  have hCleanEq : CleanTerm S2.W (dropOfKeep S2.resOcc quotKeep) (fun _ => False) eEqTy :=
    ⟨fun m h => (no_const_eEqTy (W := S2.W) (fun _ => rfl) m h).elim,
     (hFreeStr eEqTy (by decide)).2.1, fun h => (no_str_wNodes (W := S2.W) (fun _ => rfl) eEqTy (by decide) h).elim⟩
  have hCleanRefl : CleanTerm S2.W (dropOfKeep S2.resOcc quotKeep) (fun _ => False) eEqReflTy :=
    ⟨fun m h => by rw [only_nEq_eEqReflTy (W := S2.W) (fun _ => rfl) m h]; exact hDropEq,
     (hFreeStr eEqReflTy (by decide)).2.1, fun h => (no_str_wNodes (W := S2.W) (fun _ => rfl) eEqReflTy (by decide) h).elim⟩
  have hCleanQuot : CleanTerm S2.W (dropOfKeep S2.resOcc quotKeep) (fun _ => False) eQuotTy :=
    ⟨fun m h => (no_const_eQuotTy (W := S2.W) (fun _ => rfl) m h).elim,
     (hFreeStr eQuotTy (by decide)).2.1, fun h => (no_str_wNodes (W := S2.W) (fun _ => rfl) eQuotTy (by decide) h).elim⟩
  simp only [S2, mkWorld, decl2, decl1] at hd
  by_cases a : n = nQuot
  · subst a; simp at hd; subst hd
    refine ⟨fun m he => ?_, hCleanQuot.1, hCleanQuot.2.1, hCleanQuot.2.2,
      (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
    have hd1 : S2.W.decl nQuot = some dQuot := by simp [S2, mkWorld, decl2]
    cases he with
    | ty h1 h2 => rw [hd1] at h1; cases h1; exact hCleanQuot.1 m h2
    | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | ctorInduct h1 h2 | recInduct h1 h2 | indCtor h1 h2 _ | indAll h1 h2 _ =>
      rw [hd1] at h1; cases h1; cases h2
  · simp only [ite_eq_right a] at hd
    by_cases b : n = nEq
    · subst b; simp at hd; subst hd
      refine ⟨fun m he => ?_, hCleanEq.1, hCleanEq.2.1, hCleanEq.2.2,
        (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
      have hd1 : S2.W.decl nEq = some dEq := by simp [S2, mkWorld, decl2, decl1, nEq, nQuot]
      cases he with
      | ty h1 h2 => rw [hd1] at h1; cases h1; exact hCleanEq.1 m h2
      | indCtor h1 h2 h3 => rw [hd1] at h1; cases h1; cases h2; simp [vec1] at h3; subst h3; exact hDropRefl
      | indAll h1 h2 h3 => rw [hd1] at h1; cases h1; cases h2; simp [vec1] at h3; subst h3; exact hDropEq
      | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | ctorInduct h1 h2 | recInduct h1 h2 =>
        rw [hd1] at h1; cases h1; cases h2
    · simp only [ite_eq_right b] at hd
      by_cases c : n = nEqRefl
      · subst c; simp at hd; subst hd
        refine ⟨fun m he => ?_, hCleanRefl.1, hCleanRefl.2.1, hCleanRefl.2.2,
          (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
        have hd1 : S2.W.decl nEqRefl = some dEqRefl := by simp [S2, mkWorld, decl2, decl1, nEqRefl, nEq, nQuot]
        cases he with
        | ty h1 h2 => rw [hd1] at h1; cases h1; exact hCleanRefl.1 m h2
        | ctorInduct h1 h2 => rw [hd1] at h1; cases h1; cases h2; exact hDropEq
        | defVal h1 _ h2 _ | recRuleCtor h1 h2 _ | recRuleRhs h1 h2 _ _ | recInduct h1 h2 | indCtor h1 h2 _ | indAll h1 h2 _ =>
          rw [hd1] at h1; cases h1; cases h2
      · simp [c] at hd

private theorem stateClosed_S3 : StatePreErasureClosed S3 quotKeep :=
  stateClosed_of_allKept (fun _ => rfl)
    (by simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, resOcc1, quotKeep, nEq, nQuot, nQuotMk])
    (by simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, resOcc1, quotKeep, nEqRefl, nEq, nQuot, nQuotMk])
    (by simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, quotKeep, nQuot, nQuotMk])
    (by simp [dropOfKeep, KeepName, S3, resOcc3, quotKeep])
    (fun n d hd => by
      simp only [S3, mkWorld, decl3, decl2, decl1] at hd
      by_cases a : n = nQuotMk
      · subst a; simp at hd; exact .inr (.inr (.inr (.inl ⟨rfl, hd.symm⟩)))
      · simp only [ite_eq_right a] at hd
        by_cases b : n = nQuot
        · subst b; simp at hd; exact .inr (.inr (.inl ⟨rfl, hd.symm⟩))
        · simp only [ite_eq_right b] at hd
          by_cases c : n = nEq
          · subst c; simp at hd; exact .inl ⟨rfl, hd.symm⟩
          · simp only [ite_eq_right c] at hd
            by_cases d1 : n = nEqRefl
            · subst d1; simp at hd; exact .inr (.inl ⟨rfl, hd.symm⟩)
            · simp [d1] at hd)

private theorem stateClosed_S4 : StatePreErasureClosed S4 quotKeep :=
  stateClosed_of_allKept (fun _ => rfl)
    (by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, resOcc1, quotKeep, nEq, nQuot, nQuotMk, nQuotLift])
    (by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, resOcc1, quotKeep, nEqRefl, nEq, nQuot, nQuotMk, nQuotLift])
    (by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, quotKeep, nQuot, nQuotMk, nQuotLift])
    (by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, quotKeep, nQuotMk, nQuotLift])
    (fun n d hd => by
      simp only [S4, mkWorld, decl4, decl3, decl2, decl1] at hd
      by_cases a0 : n = nQuotLift
      · subst a0; simp at hd; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hd.symm⟩))))
      · simp only [ite_eq_right a0] at hd
        by_cases a : n = nQuotMk
        · subst a; simp at hd; exact .inr (.inr (.inr (.inl ⟨rfl, hd.symm⟩)))
        · simp only [ite_eq_right a] at hd
          by_cases b : n = nQuot
          · subst b; simp at hd; exact .inr (.inr (.inl ⟨rfl, hd.symm⟩))
          · simp only [ite_eq_right b] at hd
            by_cases c : n = nEq
            · subst c; simp at hd; exact .inl ⟨rfl, hd.symm⟩
            · simp only [ite_eq_right c] at hd
              by_cases d1 : n = nEqRefl
              · subst d1; simp at hd; exact .inr (.inl ⟨rfl, hd.symm⟩)
              · simp [d1] at hd)

private theorem stateClosed_S5 : StatePreErasureClosed S5 quotKeep :=
  stateClosed_of_allKept (fun _ => rfl)
    (by simp [dropOfKeep, KeepName, S5, resOcc5, resOcc4, resOcc3, resOcc2, resOcc1, quotKeep, nEq, nQuot, nQuotMk, nQuotLift, nQuotInd])
    (by simp [dropOfKeep, KeepName, S5, resOcc5, resOcc4, resOcc3, resOcc2, resOcc1, quotKeep, nEqRefl, nEq, nQuot, nQuotMk, nQuotLift, nQuotInd])
    (by simp [dropOfKeep, KeepName, S5, resOcc5, resOcc4, resOcc3, resOcc2, quotKeep, nQuot, nQuotMk, nQuotLift, nQuotInd])
    (by simp [dropOfKeep, KeepName, S5, resOcc5, resOcc4, resOcc3, quotKeep, nQuotMk, nQuotLift, nQuotInd])
    (fun n d hd => by
      simp only [S5, mkWorld, decl5, decl4, decl3, decl2, decl1] at hd
      by_cases a1 : n = nQuotInd
      · subst a1; simp at hd; exact .inr (.inr (.inr (.inr (.inr ⟨rfl, hd.symm⟩))))
      · simp only [ite_eq_right a1] at hd
        by_cases a0 : n = nQuotLift
        · subst a0; simp at hd; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hd.symm⟩))))
        · simp only [ite_eq_right a0] at hd
          by_cases a : n = nQuotMk
          · subst a; simp at hd; exact .inr (.inr (.inr (.inl ⟨rfl, hd.symm⟩)))
          · simp only [ite_eq_right a] at hd
            by_cases b : n = nQuot
            · subst b; simp at hd; exact .inr (.inr (.inl ⟨rfl, hd.symm⟩))
            · simp only [ite_eq_right b] at hd
              by_cases c : n = nEq
              · subst c; simp at hd; exact .inl ⟨rfl, hd.symm⟩
              · simp only [ite_eq_right c] at hd
                by_cases d1 : n = nEqRefl
                · subst d1; simp at hd; exact .inr (.inl ⟨rfl, hd.symm⟩)
                · simp [d1] at hd)

theorem quot_preErasureClosed : PreErasureClosed quotTrace quotKeep := by
  have hFreeStr := fun (W : World) (hNode : ∀ e, W.node e = wNodes e.val) (e : U32) (he : e.val ≤ 63) =>
    clean_of_no_drop (W := W) (S_drop := fun _ => false) hNode ⟨rfl, rfl, rfl⟩ e he
  have hCleanEq0 : CleanTerm (maskWorld S0n.W (dropOfKeep S0n.resOcc quotKeep))
      (dropOfKeep S0n.resOcc quotKeep) (fun _ => False) eEqTy :=
    ⟨fun m h => (no_const_eEqTy (fun _ => rfl) m h).elim,
     (hFreeStr _ (fun _ => rfl) eEqTy (by decide)).2.1, fun h => (no_str_wNodes (fun _ => rfl) eEqTy (by decide) h).elim⟩
  have hCleanEqPi1_0 : CleanTerm (maskWorld S0n.W (dropOfKeep S0n.resOcc quotKeep))
      (dropOfKeep S0n.resOcc quotKeep) (fun _ => True) eEqPi1 :=
    ⟨fun m h => (no_const_eEqPi1 (fun _ => rfl) m h).elim,
     fun k h => ((hFreeStr _ (fun _ => rfl) eEqPi1 (by decide)).2.1 k h).elim,
     fun h => (no_str_wNodes (fun _ => rfl) eEqPi1 (by decide) h).elim⟩
  have hCleanQuot1 : CleanTerm (maskWorld S1.W (dropOfKeep S1.resOcc quotKeep))
      (dropOfKeep S1.resOcc quotKeep) (fun _ => False) eQuotTy :=
    ⟨fun m h => (no_const_eQuotTy (fun _ => rfl) m h).elim,
     (hFreeStr _ (fun _ => rfl) eQuotTy (by decide)).2.1, fun h => (no_str_wNodes (fun _ => rfl) eQuotTy (by decide) h).elim⟩
  have hCleanQuotMk2 : CleanTerm (maskWorld S2.W (dropOfKeep S2.resOcc quotKeep))
      (dropOfKeep S2.resOcc quotKeep) (fun _ => False) eQuotMkTy :=
    ⟨fun m h => by
       rw [only_nQuot_eQuotMkTy (fun _ => rfl) m h]
       simp [dropOfKeep, KeepName, S2, resOcc2, quotKeep],
     (hFreeStr _ (fun _ => rfl) eQuotMkTy (by decide)).2.1, fun h => (no_str_wNodes (fun _ => rfl) eQuotMkTy (by decide) h).elim⟩
  have hCleanQuotLift3 : CleanTerm (maskWorld S3.W (dropOfKeep S3.resOcc quotKeep))
      (dropOfKeep S3.resOcc quotKeep) (fun _ => False) eQuotLiftTy :=
    clean_of_no_drop (W := maskWorld S3.W (dropOfKeep S3.resOcc quotKeep)) (fun _ => rfl)
      ⟨by simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, resOcc1, quotKeep, nEq, nQuot, nQuotMk],
       by simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, quotKeep, nQuot, nQuotMk],
       by simp [dropOfKeep, KeepName, S3, resOcc3, quotKeep]⟩ eQuotLiftTy (by decide)
  have hCleanQuotInd4 : CleanTerm (maskWorld S4.W (dropOfKeep S4.resOcc quotKeep))
      (dropOfKeep S4.resOcc quotKeep) (fun _ => False) eQuotIndTy :=
    clean_of_no_drop (W := maskWorld S4.W (dropOfKeep S4.resOcc quotKeep)) (fun _ => rfl)
      ⟨by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, resOcc1, quotKeep, nEq, nQuot, nQuotMk, nQuotLift],
       by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, quotKeep, nQuot, nQuotMk, nQuotLift],
       by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, quotKeep, nQuotMk, nQuotLift]⟩ eQuotIndTy (by decide)
  dsimp only [PreErasureClosed, quotTrace, tr5, tr4, tr3, tr2, tr1, tr0]
  refine ⟨⟨⟨⟨⟨⟨stateClosed_S0, stateClosed_S0n, stateClosed_S1,
    (fun r₁ hr₁ r₂ hr₂ => by
      simp only [eqRows, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
      rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl <;> rfl),
    (fun _ _ _ =>
      ⟨(fun r hr hEx => by
        simp only [eqRows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨hCleanEq0, .inl (emptyKnown_clean _ _ rfl)⟩
        · rcases hEx with ⟨_, h⟩; cases h),
       (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        exact ⟨⟨fun _ => ⟨trivial, trivial⟩, trivial⟩, hCleanEqPi1_0,
          (fun _ _ h => by simp [eqOpenCert, emptyCtx] at h),
          (fun _ _ _ h => by simp [eqOpenCert, emptyCtx] at h),
          .inl (emptyKnown_clean _ _ rfl)⟩)⟩)⟩,
    stateClosed_S1,
    (fun _ => ⟨by decide, hCleanQuot1, .inl (emptyKnown_clean _ _ rfl)⟩)⟩,
    stateClosed_S2, rfl,
    (fun _ => ⟨by decide, (fun h => by rcases h with h | h <;> exact absurd h (by decide)), hCleanQuotMk2, .inl (emptyKnown_clean _ _ rfl)⟩)⟩,
    stateClosed_S3, rfl,
    (fun _ => ⟨by decide, (fun _ _ _ hmk => by rcases hmk with ⟨_, rfl, _, _⟩; decide), hCleanQuotLift3, .inl (emptyKnown_clean _ _ rfl)⟩)⟩,
    stateClosed_S4, rfl,
    (fun _ => ⟨by decide, (fun _ _ _ hmk => by rcases hmk with ⟨_, rfl, _, _⟩; decide), hCleanQuotInd4, .inl (emptyKnown_clean _ _ rfl)⟩)⟩,
    stateClosed_S5,
    (fun hk => by simp [quotKeep, occSorry, occEq, occEqRefl, occQuot, occQuotMk, occQuotLift, occQuotInd] at hk)⟩

/-- **Non-vacuous full 4-role `Eq + Quot + Quot.mk + Quot.lift + Quot.ind` witness:** exercises
universe-polymorphic `openCerts` (`eqOpenCert` with `Δ.params = [pU]`) on `snocInductive (eqRow := some (nEq, occEq))`,
`snocQuotTy`, and all three `snocQuotRole` kinds (`ctor`/`mk`, `lift`, `ind` — with `hMkInstalled` checked for both
`lift` and `ind`) while dropping `sorryAx`, proving all four quotient roles + `Eq` survive in `R.B'` and `R.E'` has
a model and is consistent. -/
theorem quot_footprint_witness :
    let R := footprint_structural_restriction quotTrace quotKeep qSeed' quot_preErasureClosed
    quotKeep occSorry = false ∧
    R.B'.resolve nSorry = none ∧
    R.B'.resolve nEq = some occEq ∧
    R.B'.resolve nQuot = some occQuot ∧
    R.B'.resolve nQuotMk = some occQuotMk ∧
    R.B'.resolve nQuotLift = some occQuotLift ∧
    R.B'.resolve nQuotInd = some occQuotInd ∧
    (∃ ηq' : Head R.ζ' .quot,
      R.B'.coord occQuot = some (.quotTy ηq') ∧
      R.B'.coord occQuotMk = some (.quotMk ηq') ∧
      R.B'.coord occQuotLift = some (.quotLift ηq') ∧
      R.B'.coord occQuotInd = some (.quotInd ηq') ∧
      R.B'.coord occEq = some (.ind (R.E'.get ηq').eqHead ⟨0, by decide⟩)) ∧
    (∃ (_m' : Env.Model.{0} R.E'),
      R.E'.Con ∧ ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) := by
  intro R
  have hDropSorry : quotKeep occSorry = false := by decide
  have hKeepEq : quotKeep occEq = true := by decide
  have hKeepRefl : quotKeep occEqRefl = true := by decide
  have hKeepQuot : quotKeep occQuot = true := by decide
  have hKeepMk : quotKeep occQuotMk = true := by decide
  have hKeepLift : quotKeep occQuotLift = true := by decide
  have hKeepInd : quotKeep occQuotInd = true := by decide
  have hResSorryNone : R.B'.resolve nSorry = none := by
    cases h : R.B'.resolve nSorry with
    | none => rfl
    | some o =>
      have ⟨hF, hK⟩ := (R.hResKeep nSorry o).mp h
      have hro := ((R.hResOcc nSorry o).mp hF).1
      simp [S6, resOcc6] at hro; subst hro; rw [hDropSorry] at hK; cases hK
  obtain ⟨ηq', hResQ', hCoQ', hResEq', hCoEq'⟩ := R.hQuotAt' nQuot occQuot nEq occEq ⟨rfl, rfl, rfl, rfl⟩ hKeepQuot
  obtain ⟨ηq2', _, hCoQ2', hResMk', hCoMk'⟩ := R.hQuotMkAt' nQuotMk occQuotMk nQuot occQuot ⟨rfl, rfl, rfl, rfl⟩ hKeepMk
  rw [hCoQ'] at hCoQ2'; cases hCoQ2'
  obtain ⟨ηL', _, hCoQL', hResLift', hRoleL'⟩ :=
    R.hQuotRoleAt' nQuotLift occQuotLift nQuot occQuot "lift" (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)) hKeepLift
  rw [hCoQ'] at hCoQL'; cases hCoQL'
  have hCoL' : R.B'.coord occQuotLift = some (.quotLift ηq') := by
    rcases hRoleL' with ⟨h, _⟩ | ⟨_, hco⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact hco
    · exact absurd h (by decide)
  obtain ⟨ηI', _, hCoQI', hResInd', hRoleI'⟩ :=
    R.hQuotRoleAt' nQuotInd occQuotInd nQuot occQuot "ind" (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) hKeepInd
  rw [hCoQ'] at hCoQI'; cases hCoQI'
  have hCoI' : R.B'.coord occQuotInd = some (.quotInd ηq') := by
    rcases hRoleI' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hco⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hco
  have hResReflFull : R.B.resolve nEqRefl = some occEqRefl :=
    (R.hResOcc nEqRefl occEqRefl).mpr
      ⟨by simp [S6, resOcc6, resOcc5, resOcc4, resOcc3, resOcc2, resOcc1, nEqRefl, nEq, nQuot, nQuotMk, nQuotLift, nQuotInd, nSorry],
       dEqRefl, by simp [S6, mkWorld, decl6, decl5, decl4, decl3, decl2, decl1, nEqRefl, nEq, nQuot, nQuotMk, nQuotLift, nQuotInd, nSorry], ⟨rfl, rfl⟩⟩
  have hResRefl' : R.B'.resolve nEqRefl = some occEqRefl := (R.hResKeep nEqRefl occEqRefl).mpr ⟨hResReflFull, hKeepRefl⟩
  have hDeclRefl' : (maskWorld S6.W (dropOfKeep S6.resOcc quotKeep)).decl nEqRefl = some dEqRefl := by
    simp [maskWorld, dropOfKeep, KeepName, S6, resOcc6, resOcc5, resOcc4, resOcc3, resOcc2, resOcc1, quotKeep,
      mkWorld, decl6, decl5, decl4, decl3, decl2, decl1, nEqRefl, nEq, nQuot, nQuotMk, nQuotLift, nQuotInd, nSorry]
  obtain ⟨rcR', _, _, _, hCoR', _, _, _, _, _, _, hCtorR', _, _⟩ := R.hAgrees'.declSound nEqRefl dEqRefl occEqRefl hDeclRefl' hResRefl'
  obtain ⟨ιR, ηR', sR', cR', occInd, hrcR', hresInd, hcoInd, _, _, _⟩ := hCtorR' nEq 2#usize 0#usize rfl
  subst hrcR'
  have hCoR'1 : R.B'.coord occEqRefl = some (.ctor ηR' sR' cR') := hCoR'
  have hResEq'1 : R.B'.resolve nEq = some occEq := hResEq'
  rw [hResEq'1] at hresInd; cases hresInd
  rw [hCoEq'] at hcoInd; cases hcoInd
  have hSupp' : PreModeledOn R.pre' :=
    preModeledOn_of_entriesCovered R fun {sig} η' n occ rc' hres hk hco hidx {ζ₁} {E₁} e q _ => by
      have hro := ((R.hResOcc n occ).mp ((R.hResKeep n occ).mp hres).1).1
      simp only [S6, resOcc6, resOcc5, resOcc4, resOcc3, resOcc2, resOcc1] at hro
      by_cases a : n = nSorry
      · subst a; simp at hro; subst hro; rw [hDropSorry] at hk; cases hk
      · simp only [ite_eq_right a] at hro
        by_cases a1 : n = nQuotInd
        · subst a1; simp at hro; subst hro; rw [hCoI'] at hco; cases hco
          have hsig : sig = .quot := (head_position_inj hidx).1.symm
          subst hsig; cases e; trivial
        · simp only [ite_eq_right a1] at hro
          by_cases a2 : n = nQuotLift
          · subst a2; simp at hro; subst hro; rw [hCoL'] at hco; cases hco
            have hsig : sig = .quot := (head_position_inj hidx).1.symm
            subst hsig; cases e; trivial
          · simp only [ite_eq_right a2] at hro
            by_cases b : n = nQuotMk
            · subst b; simp at hro; subst hro; rw [hCoMk'] at hco; cases hco
              have hsig : sig = .quot := (head_position_inj hidx).1.symm
              subst hsig; cases e; trivial
            · simp only [ite_eq_right b] at hro
              by_cases c : n = nQuot
              · subst c; simp at hro; subst hro; rw [hCoQ'] at hco; cases hco
                have hsig : sig = .quot := (head_position_inj hidx).1.symm
                subst hsig; cases e; trivial
              · simp only [ite_eq_right c] at hro
                by_cases d1 : n = nEq
                · subst d1; simp at hro; subst hro; rw [hCoEq'] at hco; cases hco
                  have hsig : sig = .inductive Eq.sig := (head_position_inj hidx).1.symm
                  subst hsig
                  cases e with
                  | «inductive» I => exact Or.inl ⟨rfl, fun _ _ f => Fin.elim0 f, fun _ _ f => Fin.elim0 f⟩
                · simp only [ite_eq_right d1] at hro
                  by_cases d2 : n = nEqRefl
                  · subst d2; simp at hro; subst hro; rw [hCoR'1] at hco; cases hco
                    have hsig : sig = .inductive Eq.sig := (head_position_inj hidx).1.symm
                    subst hsig
                    cases e with
                    | «inductive» I => exact Or.inl ⟨rfl, fun _ _ f => Fin.elim0 f, fun _ _ f => Fin.elim0 f⟩
                  · simp [d2] at hro
  obtain ⟨m', hCon', hNoFalse', _, _, _⟩ :=
    footprint_relative_soundness_and_consistency quotTrace quotKeep qSeed' quot_preErasureClosed punitModel hSupp'
  exact ⟨hDropSorry, hResSorryNone, hResEq', hResQ', hResMk', hResLift', hResInd',
    ⟨ηq', hCoQ', hCoMk', hCoL', hCoI', hCoEq'⟩, ⟨m', hCon', hNoFalse'⟩⟩

end QuotWitness

#print axioms model_of_preModeledOn
#print axioms preModeledOn_of_entriesCovered
#print axioms footprint_relative_soundness_and_consistency
#print axioms footprint_relative_soundness_from_empty
#print axioms SorryAxWitness.witness_preErasureClosed
#print axioms SorryAxWitness.sorryAx_footprint_witness
#print axioms StringOfListWitness.str_preErasureClosed
#print axioms StringOfListWitness.stringOfList_footprint_witness
#print axioms QuotWitness.quot_preErasureClosed
#print axioms QuotWitness.quot_footprint_witness

end Layered.Check
