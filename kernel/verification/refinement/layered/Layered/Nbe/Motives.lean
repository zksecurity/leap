import Layered.Nbe.CTermNames
import LeapRefinement.EndStatement.Syntax
import Metalean.Typing.Defs
import Metalean.Checker.Value.Val
import Layered.Nbe.CellViews
import Layered.Nbe.Sound.UnitLikeTheory
import SessionTheory.Rows
import SessionTheory.CtxEquiv

/-!
# Layered Soundness Motives for `Derives`

Defines the agreeing-world static-footprint soundness motives for `Layered.Nbe.Derives`,
targeting `Metalean.Typing.Defs` (`Defeq`, `CtxWF`, `EnvWF`) and `Metalean.Checker.Value`
(`applySpine`, `EnvTyped`, `canonicalProjTerm`, `GenericProjOK`).

Every motive satisfies five invariants:
1. **Universal agreeing-world quantifier (`WorldAgreesC`)**: every motive quantifies over
   every well-formed `LogicalWorld` `L` that resolves safe non-partial rows of `CFootprint`
   to readings of `W`'s rows, allows out-of-footprint and unsafe/partial rows to stay unbound,
   binds each of the 120 fixed spellings iff `g`'s row is safe and non-partial (unbound
   otherwise), and agrees with `W` on frozen term/level arenas.
2. **Footprint / read-set / closed-output conjuncts**: `CFootprint`, `Form.inputNames`,
   `Form.outputNames`, standalone `FootprintClosedProp` and `ScopeIndependentInferProp`, plus
   output-footprint closure in every value-producing motive.
3. **Depth `d`, combined rigid/local assignment `ρ : VarMap L.ζ L.ps.length n`, structural
   `Below d`, and frame invariance**: `RigidDomBelow`, `extendRigid`, `restrictRigid`, `RepC`,
   `RepCFrameProp`, and `RepCWkProp`.
4. **Scope, stamps, and open checker locals (`Δ.params`, `Δ.unsafe_`, `Δ.partial_`, `Δ.locals`)**:
   - `MotiveInferFull` (and `MotiveVTypeFull`, `MotiveCheckValue`) carries both:
     (a) the unconditional `.full` clause (`Δ.unsafe_ = false → L.ps = Δ.params → L.unsafe_ = false`,
         assuming NO typing or `ExprDenotes` on `e`, and NOT assuming `e`'s constants are safe
         in `L`), and
     (b) the conditional `.io` clause on already-typed inputs in ANY agreeing `L` (so rescoped
         premises in `ioOfFull`, `structEta`, `convEta`, `ctorProjChecked`,
         `checkFamily`, `quotFamily` never need `ps = Δ.params`).
   - `MotiveEval`, `MotiveApply`, `MotiveWhnf`, `MotiveStep`, `MotiveConv`, `MotiveVTypeIO`
     explicitly state which inputs are assumed typed in `L`.
   - `LocalsPartialOK` / `LocalsOK` embed open checker locals (`Δ.locals`, both value-less
     binder locals mapped to `.var x` and let-bound locals mapped to their expression reading
     `v'.subst sub`, with conversion-tolerant typing `L.E[Γ] ⊢ e : T` for `RepC W L Γ ρ l.ty T`),
     covering closed declaration checking (`NoLocals Δ`), `inductive.rs` / `quotient.rs` telescopes,
     and `parse/query.rs` let-bound locals.
5. **Exact `Metalean` / `Metalean.Checker.Value` targets**: `L.E[Γ] ⊢ e : T`,
   `L.E[Γ] ⊢ e₁ ≡ e₂ : T`, `L.E[Γ] ⊢ ok`, `Metalean.Checker.Value.EnvTyped`,
   `Metalean.Checker.Value.applySpine`, `ExprDenotes`, `denoteCoord`, `litN`, `litS`,
   `canonicalProjTerm`, `StageOwnerOK`, `GenericProjOK`.

All rules of `Layered.Nbe.Derives` are proved sound against these motives in
`Layered.Nbe.Sound.DerivesSound` (`derives_sound`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   litU8List litB StageOwnerOK splitFields ExprDenotes UnivDenotes fixedSpellings)
open Leap.SessionTheory (CtxEquiv SubstEquiv)

namespace Layered.Nbe

/-! ### 1. Logical World, Generation Context, and Static Footprint (`CFootprint`) -/

/-- A well-formed logical world `L`: logical environment `E`
with `EnvWF E`, full head rules (`K = .all`), `PUnit` seed prefix `pre`, binding table `B`,
frozen term/source-level arenas, ambient duplicate-free universe parameters `ps`, and job
safety flags `(unsafe_, partial_)`. -/
structure LogicalWorld where
  ζ : Sigs
  E : Env ζ
  hE : EnvWF E
  pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as
  B : BindingTable E pre
  nodes : Nat → Option expr_ast.Node
  srcLevels : Nat → Option level_ast.Univ
  ps : List Std.U32
  hnodup : ps.Nodup
  unsafe_ : Bool
  partial_ : Bool

/-- Captured synthetic context generation `g` mapping the 120 fixed spellings of
`Leap.EndStatement.fixedSpellings` to physical declaration name IDs (`synthetic.rs:76-101`). -/
structure GenContextC where
  resolve : Lean.Name → Option Std.U32
  domainOnly : ∀ sp, sp ∉ fixedSpellings → resolve sp = none
  injective : ∀ sp₁ sp₂ n, resolve sp₁ = some n → resolve sp₂ = some n → sp₁ = sp₂

/-- Name `n` is the physical target of at least one fixed spelling in generation `g`. -/
def GenContextC.Resolved (g : GenContextC) (n : Std.U32) : Prop :=
  ∃ sp ∈ fixedSpellings, g.resolve sp = some n

/-- The 20 `W.known` builtin slots match `g`'s fixed-spelling resolution. -/
structure GenKnownMatch (W : World) (g : GenContextC) : Prop where
  nat : W.known.nat = g.resolve `Nat
  nat_zero : W.known.nat_zero = g.resolve `Nat.zero
  nat_succ : W.known.nat_succ = g.resolve `Nat.succ
  string : W.known.string = g.resolve `String
  string_of_list : W.known.string_of_list = g.resolve `String.ofList
  char_ : W.known.char_ = g.resolve `Char
  char_of_nat : W.known.char_of_nat = g.resolve `Char.ofNat
  list : W.known.list = g.resolve `List
  list_nil : W.known.list_nil = g.resolve `List.nil
  list_cons : W.known.list_cons = g.resolve `List.cons
  array : W.known.array = g.resolve `Array
  array_mk : W.known.array_mk = g.resolve `Array.mk
  byte_array : W.known.byte_array = g.resolve `ByteArray
  byte_array_mk : W.known.byte_array_mk = g.resolve `ByteArray.mk
  uint8 : W.known.uint8 = g.resolve `UInt8
  uint8_of_nat : W.known.uint8_of_nat = g.resolve `UInt8.ofNat
  bool_true : W.known.bool_true = g.resolve `Bool.true
  bool_false : W.known.bool_false = g.resolve `Bool.false
  eager_reduce : W.known.eager_reduce = g.resolve `eagerReduce
  and_ : W.known.and = g.resolve `And

mutual
  /-- Declaration names reachable from a `CHead`. -/
  inductive CHeadNames (node : Std.U32 → Option expr_ast.Node) : CHead → Std.U32 → Prop where
    | rigid {lvl ty c} : CValNames node ty c → CHeadNames node (.rigid lvl ty) c
    | locTy {id idx ty val c} : CValNames node ty c → CHeadNames node (.loc id idx ty val) c
    | locVal {id idx ty e c} : CTermNames node e c → CHeadNames node (.loc id idx ty (some e)) c
    | const {n us cls} : CHeadNames node (.const n us cls) n
    | projOwner {owner field recv} : CHeadNames node (.proj owner field recv) owner
    | projRecv {owner field recv c} : CValNames node recv c →
        CHeadNames node (.proj owner field recv) c
    | stuck {fn c} : CValNames node fn c → CHeadNames node (.stuck fn) c
    | letVal {v ty c} : CValNames node v c → CHeadNames node (.letVal v ty) c
    | letTy {v ty c} : CValNames node ty c → CHeadNames node (.letVal v ty) c

  /-- Declaration names reachable from a `CVal` (`sort`, `nat`, `str`, `unused`, and levels
  contribute no names). -/
  inductive CValNames (node : Std.U32 → Option expr_ast.Node) : CVal → Std.U32 → Prop where
    | neuHead {h sp c} : CHeadNames node h c → CValNames node (.neutral h sp) c
    | neuSpine {h sp a c} : a ∈ sp → CValNames node a c → CValNames node (.neutral h sp) c
    | lamDom {d σ b c} : CTermNames node d c → CValNames node (.lam d σ b) c
    | lamBody {d σ b c} : CTermNames node b c → CValNames node (.lam d σ b) c
    | lamEnv {d σ b c} : CEnvNames node σ c → CValNames node (.lam d σ b) c
    | piDom {d σ b c} : CTermNames node d c → CValNames node (.pi d σ b) c
    | piBody {d σ b c} : CTermNames node b c → CValNames node (.pi d σ b) c
    | piEnv {d σ b c} : CEnvNames node σ c → CValNames node (.pi d σ b) c
    | lamTypeDom {d σ b c} : CValNames node d c → CValNames node (.lamType d σ b) c
    | lamTypeBody {d σ b c} : CTermNames node b c → CValNames node (.lamType d σ b) c
    | lamTypeEnv {d σ b c} : CEnvNames node σ c → CValNames node (.lamType d σ b) c

  /-- Declaration names reachable from a `CEnv` (universe substitutions contribute no names). -/
  inductive CEnvNames (node : Std.U32 → Option expr_ast.Node) : CEnv → Std.U32 → Prop where
    | cell {s cs a c} : some a ∈ cs → CValNames node a c → CEnvNames node (.mk s cs) c
end

/-- Declaration names reachable from a list of `CVal`s. -/
def CValListNames (node : Std.U32 → Option expr_ast.Node) (vs : List CVal) (c : Std.U32) : Prop :=
  ∃ v ∈ vs, CValNames node v c

/-- Declaration names reachable from the local-context entries of `Δ`. -/
def CCtxNames (node : Std.U32 → Option expr_ast.Node) (Δ : Ctx) (c : Std.U32) : Prop :=
  ∃ i l, Δ.locals i = some l ∧
    (CValNames node l.ty c ∨ ∃ e, l.value = some e ∧ CTermNames node e c)

/-- Static footprint `foot(K)`: least set containing the
input key names `K` and `g`'s resolved fixed spellings, closed under `CRowEdge`. -/
inductive CFootprint (W : World) (g : GenContextC) (K : Std.U32 → Prop) : Std.U32 → Prop where
  | ofKey {n} : K n → CFootprint W g K n
  | ofSpelling {n} : g.Resolved n → CFootprint W g K n
  | step {n m} : CFootprint W g K n → CRowEdge W n m → CFootprint W g K m

/-- Input declaration names of every `Form` (including `CCtxNames W.node Δ`). -/
def Form.inputNames (W : World) (Δ : Ctx) (f : Form) (c : Std.U32) : Prop :=
  CCtxNames W.node Δ c ∨
  match f with
  | .eval σ e _ => CEnvNames W.node σ c ∨ CTermNames W.node e c
  | .apply fn a _ => CValNames W.node fn c ∨ CValNames W.node a c
  | .applySpine fn args _ => CValNames W.node fn c ∨ CValListNames W.node args c
  | .project s n _ _ => CValNames W.node s c ∨ c = n
  | .byteList _ _ => False
  | .byteArrayData _ _ => False
  | .byteArrayType _ v _ => CValNames W.node v c
  | .stringType _ s _ => CValNames W.node s c
  | .asNat v _ => CValNames W.node v c
  | .whnf v _ => CValNames W.node v c
  | .step v _ => CValNames W.node v c
  | .iotaK _ induct _ m _ => c = induct ∨ CValNames W.node m c
  | .iotaEta induct m _ => c = induct ∨ CValNames W.node m c
  | .iotaLit m _ => CValNames W.node m c
  | .iotaCheck _ n _ pre m => c = n ∨ CValListNames W.node pre c ∨ CValNames W.node m c
  | .quotCheck n _ pre m => c = n ∨ CValListNames W.node pre c ∨ CValNames W.node m c
  | .kCtor induct _ m _ => c = induct ∨ CValNames W.node m c
  | .structEta induct m _ => c = induct ∨ CValNames W.node m c
  | .etaFields m induct _ _ acc _ =>
      CValNames W.node m c ∨ c = induct ∨ CValNames W.node acc c
  | .instMany T args _ => CValNames W.node T c ∨ CValListNames W.node args c
  | .majorPremise n _ pre _ => c = n ∨ CValListNames W.node pre c
  | .sameFamily actual expected => CValNames W.node actual c ∨ CValNames W.node expected c
  | .convArgs xs ys => CValListNames W.node xs c ∨ CValListNames W.node ys c
  | .conv x y => CValNames W.node x c ∨ CValNames W.node y c
  | .cong x y => CValNames W.node x c ∨ CValNames W.node y c
  | .congBody x y => CValNames W.node x c ∨ CValNames W.node y c
  | .congArgs xs ys => CValListNames W.node xs c ∨ CValListNames W.node ys c
  | .spines h xs ys => CHeadNames W.node h c ∨ CValListNames W.node xs c ∨ CValListNames W.node ys c
  | .sigArg n _ => c = n
  | .teleArg T _ _ => CValNames W.node T c
  | .etaConv x y => CValNames W.node x c ∨ CValNames W.node y c
  | .etaConvFields x induct _ args =>
      CValNames W.node x c ∨ c = induct ∨ CValListNames W.node args c
  | .etaConvUnder x y t => CValNames W.node x c ∨ CValNames W.node y c ∨ CValNames W.node t c
  | .dom v _ => CValNames W.node v c
  | .constType n _ _ => c = n
  | .headTy _ h _ => CHeadNames W.node h c
  | .infer _ σ e _ => CEnvNames W.node σ c ∨ CTermNames W.node e c
  | .vtype _ v _ => CValNames W.node v c
  | .inst p a _ => CValNames W.node p c ∨ CValNames W.node a c
  | .spine _ k T args _ =>
      CValNames W.node k c ∨ CValNames W.node T c ∨ CValListNames W.node args c
  | .level T _ => CValNames W.node T c
  | .isProp T _ => CValNames W.node T c
  | .projType _ s st n _ _ => CValNames W.node s c ∨ CValNames W.node st c ∨ c = n
  | .projFields s n _ _ T _ => CValNames W.node s c ∨ c = n ∨ CValNames W.node T c
  | .checkValue _ σ v t =>
      CEnvNames W.node σ c ∨ CTermNames W.node v c ∨ CTermNames W.node t c
  | .unitLike T => CValNames W.node T c
  | .unitFields T => CValNames W.node T c
  | .partialRec other o_ty s s_ty _ =>
      CValNames W.node other c ∨ CValNames W.node o_ty c ∨
      CValNames W.node s c ∨ CValNames W.node s_ty c

/-- Output declaration names of every `Form` (empty for relation-only judgments). -/
def Form.outputNames (W : World) (f : Form) (c : Std.U32) : Prop :=
  match f with
  | .eval _ _ v => CValNames W.node v c
  | .apply _ _ r => CValNames W.node r c
  | .applySpine _ _ r => CValNames W.node r c
  | .project _ _ _ r => CValNames W.node r c
  | .byteList _ r => CValNames W.node r c
  | .byteArrayData _ r => CValNames W.node r c
  | .byteArrayType _ _ τ => CValNames W.node τ c
  | .stringType _ _ τ => CValNames W.node τ c
  | .whnf _ r => CValNames W.node r c
  | .step _ r => CValNames W.node r c
  | .iotaK _ _ _ _ m' => CValNames W.node m' c
  | .iotaEta _ _ m' => CValNames W.node m' c
  | .iotaLit _ m' => CValNames W.node m' c
  | .kCtor _ _ _ k => CValNames W.node k c
  | .structEta _ _ r => CValNames W.node r c
  | .etaFields _ _ _ _ _ r => CValNames W.node r c
  | .instMany _ _ R => CValNames W.node R c
  | .majorPremise _ _ _ D => CValNames W.node D c
  | .dom _ D => CValNames W.node D c
  | .constType _ _ T => CValNames W.node T c
  | .headTy _ _ τ => CValNames W.node τ c
  | .infer _ _ _ τ => CValNames W.node τ c
  | .vtype _ _ τ => CValNames W.node τ c
  | .inst _ _ τ => CValNames W.node τ c
  | .spine _ _ _ _ τ => CValNames W.node τ c
  | .projType _ _ _ _ _ τ => CValNames W.node τ c
  | .projFields _ _ _ _ _ R => CValNames W.node R c
  | .asNat .. | .iotaCheck .. | .quotCheck ..
  | .sameFamily .. | .convArgs .. | .conv .. | .cong .. | .congBody ..
  | .congArgs .. | .spines .. | .sigArg .. | .teleArg .. | .etaConv .. | .etaConvFields ..
  | .etaConvUnder .. | .level .. | .isProp .. | .checkValue ..
  | .unitLike .. | .unitFields .. | .partialRec .. => False

/-! ### 2. Semantic Level Reading, Environment Substitution, and `RepC` -/

/-- Left-to-right spine application `((h a₀) a₁) ...`, matching `CVal.neutral h args`
(in contrast to `Metalean.Checker.Value.applySpine`, which is snoc-order). -/
def applyArgs {ζ : Sigs} {ℓ n : Nat} (h : Expr ζ ℓ n) (args : List (Expr ζ ℓ n)) : Expr ζ ℓ n :=
  args.foldl Expr.app h

/-- Direct semantic evaluation of a frozen source universe AST node in `srcLevels`. -/
inductive RawUnivEval (srcLevels : Nat → Option level_ast.Univ) : Std.U32 → Lvl → Prop where
  | zero {l} : srcLevels l.val = some .Zero → RawUnivEval srcLevels l Lvl.zero
  | param {l p} : srcLevels l.val = some (.Param p) → RawUnivEval srcLevels l (Lvl.param p)
  | succ {l a u} : srcLevels l.val = some (.Succ a) → RawUnivEval srcLevels a u →
      RawUnivEval srcLevels l u.succ
  | max {l a b u v} : srcLevels l.val = some (.Max a b) →
      RawUnivEval srcLevels a u → RawUnivEval srcLevels b v →
      RawUnivEval srcLevels l (u.max v)
  | imax {l a b u v} : srcLevels l.val = some (.IMax a b) →
      RawUnivEval srcLevels a u → RawUnivEval srcLevels b v →
      RawUnivEval srcLevels l (u.imax v)

/-- Physical assignment `φ` matches logical valuation `ν` on the parameter list `ps`. -/
def AssignMatches (ps : List Std.U32) (φ : Assign) (ν : Param ps.length → Nat) : Prop :=
  ∀ i : Param ps.length, φ ps[i] = ν i

/-- Semantic level `u : Lvl` denotes `Metalean.Level ps.length` `lv` under `ps`:
every physical assignment matching `ν` on `ps` evaluates `u` to `lv.eval ν`. -/
def LvlDenotes (ps : List Std.U32) (u : Lvl) (lv : Level ps.length) : Prop :=
  ∀ (ν : Param ps.length → Nat) (φ : Assign), AssignMatches ps φ ν → u φ = lv.eval ν

/-- Environment universe substitution `s : Assign → Assign` denotes `ls : Param ps₀.length → Level ps.length`. -/
def SubstDenotesC (ps₀ ps : List Std.U32) (s : Assign → Assign)
    (ls : Param ps₀.length → Level ps.length) : Prop :=
  ∀ (ν : Param ps.length → Nat) (φ : Assign), AssignMatches ps φ ν →
    AssignMatches ps₀ (s φ) (fun i => (ls i).eval ν)

/-- Extend a partial rigid-variable assignment `β : Nat → Option (Var n)` under a fresh binder
at rigid level `k`: maps `k` to `Fin.last n` and weakens every `lvl ≠ k`. -/
def extendRigid {n : Nat} (β : Nat → Option (Var n)) (k : Nat) : Nat → Option (Var (n + 1)) :=
  fun lvl => if lvl = k then some (Fin.last n) else (β lvl).map Fin.castSucc

/-- Restrict a partial rigid-variable assignment to levels strictly below `k` (for binder entry
when `k < d`, without strengthening typing). -/
def restrictRigid {n : Nat} (β : Nat → Option (Var n)) (k : Nat) : Nat → Option (Var n) :=
  fun lvl => if lvl < k then β lvl else none

/-- Every rigid level assigned by `β` lies strictly below depth `d`. -/
def RigidDomBelow {n : Nat} (β : Nat → Option (Var n)) (d : Nat) : Prop :=
  ∀ lvl, β lvl ≠ none → lvl < d

/-- Combined partial variable assignment into a `Metalean` context `Γ : Ctx ζ ℓ 0 n`:
- `rigid`: bound rigid levels `k ↦ Var n` (from binder entry during NBE);
- `loc`: open checker local indices `i ↦ Expr ζ ℓ n` (from `Engine::locals` / `Free(i)`),
  mapping binder-only locals to `.var x` and let-bound locals to their substituted expression
  reading `v'.subst sub` (mirroring `LocalTele.letSubst`). -/
structure VarMap (ζ : Sigs) (ℓ n : Nat) where
  rigid : Nat → Option (Var n)
  loc : Nat → Option (Expr ζ ℓ n)

def VarMap.empty {ζ : Sigs} {ℓ n : Nat} : VarMap ζ ℓ n :=
  ⟨fun _ => none, fun _ => none⟩

def VarMap.ofRigid {ζ : Sigs} {ℓ n : Nat} (β : Nat → Option (Var n)) : VarMap ζ ℓ n :=
  ⟨β, fun _ => none⟩

def VarMap.wk {ζ : Sigs} {ℓ n : Nat} (ρ : VarMap ζ ℓ n) : VarMap ζ ℓ (n + 1) :=
  ⟨fun lvl => (ρ.rigid lvl).map Fin.castSucc, fun idx => (ρ.loc idx).map Expr.wk⟩

def VarMap.extendRigid {ζ : Sigs} {ℓ n : Nat} (ρ : VarMap ζ ℓ n) (k : Nat) : VarMap ζ ℓ (n + 1) :=
  ⟨Layered.Nbe.extendRigid ρ.rigid k, fun idx => (ρ.loc idx).map Expr.wk⟩

def VarMap.restrictRigid {ζ : Sigs} {ℓ n : Nat} (ρ : VarMap ζ ℓ n) (k : Nat) : VarMap ζ ℓ n :=
  ⟨Layered.Nbe.restrictRigid ρ.rigid k, ρ.loc⟩


def VarMap.extendLoc {ζ : Sigs} {ℓ n : Nat} (ρ : VarMap ζ ℓ n) (idx : Nat) (e : Expr ζ ℓ n) :
    VarMap ζ ℓ n :=
  ⟨ρ.rigid, fun j => if j = idx then some e else ρ.loc j⟩

/-- Soundness of a source free-variable map `φ : Std.U32 → Option (Var k)` against ambient
checker-local map `γ : Nat → Option (Expr ζ ℓ n)` and substitution `sub : Subst ζ ℓ k n`:
every `Free fv` mapped by `φ` denotes the same expression `sub v` that `γ` assigns to `fv.val`.
Holds vacuously when `φ = fun _ => none` (for closed declarations even in open local contexts). -/
def FreeMapSound {ζ : Sigs} {ℓ k n : Nat}
    (γ : Nat → Option (Expr ζ ℓ n)) (φ : Std.U32 → Option (Var k)) (sub : Subst ζ ℓ k n) : Prop :=
  ∀ (fv : Std.U32) (v : Var k), φ fv = some v → γ fv.val = some (sub v)

/-- Bidirectional agreement of `φ` with `γ` and `sub` (for unconditional `.full` checking in
an open local context): `FreeMapSound` plus completeness for every `fv` in `γ`. -/
def FreeMapAgrees {ζ : Sigs} {ℓ k n : Nat}
    (γ : Nat → Option (Expr ζ ℓ n)) (φ : Std.U32 → Option (Var k)) (sub : Subst ζ ℓ k n) : Prop :=
  FreeMapSound γ φ sub ∧
  ∀ (fv : Std.U32) (e : Expr ζ ℓ n), γ fv.val = some e → ∃ v : Var k, φ fv = some v ∧ sub v = e

/-- Public field `j` is syntactically mentioned by some later public field `k > j` in
`dec.srcFields (.inl sSort) c`. -/
def SrcFieldUsed {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (dec : IndBlockDecor E η) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (j : Nat) : Prop :=
  ∃ (k : Nat) (_hk : k < ι.allCtorArity (.inl sSort) c) (_hjk : j < k),
    ((dec.srcFields (.inl sSort) c).entry (p := ι.nparams + k) (by omega) (by omega)).mentions
      ⟨ι.nparams + j, by omega⟩ = true

/-- Telescope projection admissibility (`M6`): every earlier public field `j < field`
syntactically mentioned by a later field in `dec.srcFields (.inl sSort) c` admits
`GenericProjOK`. Automatic for all non-`Prop` structures via M3; established by `projType .full`
for `Prop` structures. Purely Metalean (independent of `W`, `Γ`, `β`). -/
def PropProjTelescopeOK {ζ : Sigs} (E : Env ζ) {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {ι : IndSig} (η : Head ζ (.inductive ι)) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (hi : IsEmpty (Fin (ι.nindices sSort))) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (dec : IndBlockDecor E η) (field : Nat) : Prop :=
  ∀ (j : Nat) (_hjf : j < field) (hjt : j < ι.allCtorArity (.inl sSort) c),
    SrcFieldUsed dec sSort c j →
    ∃ v_j : Level ℓ,
      Metalean.Checker.Value.GenericProjOK E η (Head.here.map pre.sigs) sSort c hi ls v_j
        (splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨j, hjt⟩))

/-- Companion to `ExprDenotes` requiring `PropProjTelescopeOK` on every `.Proj` subterm (`M6`),
independent of `Ξ`/`Γ` so it transports freely across weakening, substitution, and level
instantiation. -/
inductive ExprProjTeleOK {ζ : Sigs} (E : Env ζ) {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (nodes : Nat → Option expr_ast.Node) :
    {ℓ n : Nat} → Std.U32 → Expr ζ ℓ n → Prop where
  | bound {ℓ n e idx v} :
      nodes e.val = some (.Bound idx) → ExprProjTeleOK E B nodes e (.var (ℓ := ℓ) (n := n) v)
  | free {ℓ n e fv v} :
      nodes e.val = some (.Free fv) → ExprProjTeleOK E B nodes e (.var (ℓ := ℓ) (n := n) v)
  | sort {ℓ n e l u} :
      nodes e.val = some (.«Sort» l) →
      ExprProjTeleOK E B nodes e (.sort (ζ := ζ) (ℓ := ℓ) (n := n) u)
  | const {ℓ n e cname us t} :
      nodes e.val = some (.Const cname us) → ExprProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | natLit {ℓ n e k t} :
      nodes e.val = some (.Nat k) → ExprProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | strLit {ℓ n e s t} :
      nodes e.val = some (.Str s) → ExprProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | byteArrayLit {ℓ n e bs t} :
      nodes e.val = some (.ByteArray bs) → ExprProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | app {ℓ n e f a f' a'} :
      nodes e.val = some (.App f a) →
      ExprProjTeleOK E B nodes f f' →
      ExprProjTeleOK E B nodes a a' →
      ExprProjTeleOK E B nodes e (.app (ℓ := ℓ) (n := n) f' a')
  | lam {ℓ n e t b t' b'} :
      nodes e.val = some (.Lam t b) →
      ExprProjTeleOK E B nodes t t' →
      ExprProjTeleOK E B nodes b b' →
      ExprProjTeleOK E B nodes e (.lam (ℓ := ℓ) (n := n) t' b')
  | pi {ℓ n e t b t' b'} :
      nodes e.val = some (.Pi t b) →
      ExprProjTeleOK E B nodes t t' →
      ExprProjTeleOK E B nodes b b' →
      ExprProjTeleOK E B nodes e (.forallE (ℓ := ℓ) (n := n) t' b')
  | letE {ℓ n e t v b t' v' b'} :
      nodes e.val = some (.Let t v b) →
      ExprProjTeleOK E B nodes t t' →
      ExprProjTeleOK E B nodes v v' →
      ExprProjTeleOK E B nodes b b' →
      ExprProjTeleOK E B nodes e (.letE (ℓ := ℓ) (n := n) t' v' b')
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {ℓ n e owner idx s s' occ sSort c hi ls v
      ps_raw fieldIdx dec} :
      nodes e.val = some (.Proj owner idx s) →
      B.resolve owner = some occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some dec → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx.val < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨idx.val, hlt⟩) →
      ExprProjTeleOK E B nodes s s' →
      PropProjTelescopeOK E (pre := pre) η sSort c hi ls dec idx.val →
      ExprProjTeleOK E B nodes e
        (Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs)
          sSort c hi ls v ps_raw fieldIdx (ℓ := ℓ) (n := n) s')

/-- Peel `k` leading `Node.Pi` binders in `nodes` and return the body of the `k`-th binder. -/
inductive PiBodyAt (nodes : Nat → Option expr_ast.Node) : Std.U32 → Nat → Std.U32 → Prop where
  | zero {e d b} : nodes e.val = some (.Pi d b) → PiBodyAt nodes e 0 b
  | succ {e d b k r} : nodes e.val = some (.Pi d b) → PiBodyAt nodes b k r →
      PiBodyAt nodes e (k + 1) r

/-- Pure-`nodes` witness that AST node `e` begins with at least `k` nested `Node.Pi` binders. -/
inductive NodesHasPis (nodes : Nat → Option expr_ast.Node) : Nat → Std.U32 → Prop where
  | zero {e} : NodesHasPis nodes 0 e
  | succ {k e d b} : nodes e.val = some (.Pi d b) → NodesHasPis nodes k b →
      NodesHasPis nodes (k + 1) e

/-- Value `v` begins with at least `k` syntactic `Pi` binders (zero is vacuous; `k + 1` requires
`v = .pi _ _ b` with `NodesHasPis nodes k b`). -/
def ValHasPis (nodes : Nat → Option expr_ast.Node) : Nat → CVal → Prop
  | 0, _ => True
  | k + 1, .pi _ _ b => NodesHasPis nodes k b
  | _ + 1, _ => False

/-- Pure-`nodes` analogue of `Avoids` (world-independent). -/
inductive NodesAvoids (nodes : Nat → Option expr_ast.Node) : Std.U32 → Nat → Prop where
  | bound {e j i} : nodes e.val = some (.Bound j) → j.val ≠ i → NodesAvoids nodes e i
  | free {e x i} : nodes e.val = some (.Free x) → NodesAvoids nodes e i
  | sort {e l i} : nodes e.val = some (.«Sort» l) → NodesAvoids nodes e i
  | const {e n us i} : nodes e.val = some (.Const n us) → NodesAvoids nodes e i
  | nat {e k i} : nodes e.val = some (.Nat k) → NodesAvoids nodes e i
  | str {e s i} : nodes e.val = some (.Str s) → NodesAvoids nodes e i
  | byteArray {e bs i} : nodes e.val = some (.ByteArray bs) → NodesAvoids nodes e i
  | app {e f a i} : nodes e.val = some (.App f a) →
      NodesAvoids nodes f i → NodesAvoids nodes a i → NodesAvoids nodes e i
  | lam {e d b i} : nodes e.val = some (.Lam d b) →
      NodesAvoids nodes d i → NodesAvoids nodes b (i + 1) → NodesAvoids nodes e i
  | pi {e d b i} : nodes e.val = some (.Pi d b) →
      NodesAvoids nodes d i → NodesAvoids nodes b (i + 1) → NodesAvoids nodes e i
  | letE {e t v b i} : nodes e.val = some (.Let t v b) →
      NodesAvoids nodes t i → NodesAvoids nodes v i → NodesAvoids nodes b (i + 1) →
      NodesAvoids nodes e i
  | proj {e n f s i} : nodes e.val = some (.Proj n f s) →
      NodesAvoids nodes s i → NodesAvoids nodes e i

mutual
  /-- Reading of a `CHead` into `Metalean.Expr L.ζ L.ps.length n` in `L.E[Γ]` under combined
  rigid/local assignment `ρ : VarMap L.ζ L.ps.length n`. Notice `CHead.const` ignores `cls`, so `TagVariant`
  preserves `CHeadRep`. -/
  inductive CHeadRep (W : World) (L : LogicalWorld) {n : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n) :
      CHead → Expr L.ζ L.ps.length n → Prop where
    | rigid {lvl ty x} :
        ρ.rigid lvl = some x →
        RepC W L Γ ρ ty (Γ.get x) →
        CHeadRep W L Γ ρ (.rigid lvl ty) (.var x)
    | loc {lid idx ty val e T} :
        ρ.loc idx = some e →
        RepC W L Γ ρ ty T →
        (L.E[Γ] ⊢ e : T) →
        CHeadRep W L Γ ρ (.loc lid idx ty val) e
    | const {cname us cls occ rc ls t} :
        L.B.resolve cname = some occ →
        L.B.coord occ = some rc →
        List.Forall₂ (LvlDenotes L.ps) us ls →
        denoteCoord L.E L.B rc ls = some t →
        CHeadRep W L Γ ρ (.const cname us cls) t.wkClosed
    | proj {ι : IndSig} {η : Head L.ζ (.inductive ι)}
        {owner field recv recv' occ sSort c hi ls v ps_raw fieldIdx dec} :
        L.B.resolve owner = some occ →
        L.B.coord occ = some (.ind η sSort) →
        L.B.indDecor η = some dec →
        (∀ c' : Fin (ι.nctors sSort), c' = c) →
        (hlt : field < ι.allCtorArity (.inl sSort) c) →
        fieldIdx = splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨field, hlt⟩) →
        RepC W L Γ ρ recv recv' →
        (L.E[Γ] ⊢ recv' : .ind η sSort ls ps_raw hi.elim) →
        StageOwnerOK .all η →
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi ls v fieldIdx →
        PropProjTelescopeOK L.E (pre := L.pre) η sSort c hi ls dec field →
        CHeadRep W L Γ ρ (.proj owner field recv)
          (Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
            sSort c hi ls v ps_raw fieldIdx recv')
    | stuck {fn fn'} :
        RepC W L Γ ρ fn fn' →
        CHeadRep W L Γ ρ (.stuck fn) fn'
    | letVal {v ty e T} :
        RepC W L Γ ρ v e →
        RepC W L Γ ρ ty T →
        (L.E[Γ] ⊢ e : T) →
        CHeadRep W L Γ ρ (.letVal v ty) e

  /-- Reading of a `CVal` into `Metalean.Expr L.ζ L.ps.length n` in `L.E[Γ]` under combined
  rigid/local assignment `ρ : VarMap L.ζ L.ps.length n`, matching `Metalean.Checker.Value.Val.Rep`
  (`Val.lean:450-487`). Pruned cells of `σ` (`none`) are completed into a total
  `Metalean.Checker.Value.EnvTyped` substitution `sub`. -/
  inductive RepC (W : World) (L : LogicalWorld) {n : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n) :
      CVal → Expr L.ζ L.ps.length n → Prop where
    | sort {u lv} :
        LvlDenotes L.ps u lv →
        RepC W L Γ ρ (.sort u) (.sort lv)
    | nat {k t} :
        litN L.E L.B k = some t →
        RepC W L Γ ρ (.nat k) t.wkClosed
    | str {e s t} :
        W.node e = some (.Str s) →
        litS L.E L.B s = some t →
        RepC W L Γ ρ (.str e) t.wkClosed
    | byteArray {bs t} :
        litB L.E L.B bs = some t →
        RepC W L Γ ρ (.byteArray bs) t.wkClosed
    | neutral {h args h' args'} :
        CHeadRep W L Γ ρ h h' →
        (hlen : args.length = args'.length) →
        (∀ (i : Nat) (hi : i < args.length),
          RepC W L Γ ρ (args[i]'hi) (args'[i]'(hlen ▸ hi))) →
        RepC W L Γ ρ (.neutral h args) (applyArgs h' args')
    | lam {dom body σ ps₀ hnd₀ k m} {Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m}
        {φ : Std.U32 → Option (Var k)} {ls sub d b}
        (vals : Fin k → CVal) :
        SubstDenotesC ps₀ L.ps σ.subst ls →
        Metalean.Checker.Value.EnvTyped L.E Γ sub →
        FreeMapSound ρ.loc φ sub →
        (∀ j v, σ.cell j = some v → j < k) →
        (∀ i (hi : i < k), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
          σ.cell i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
          RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨k - 1 - i, by omega⟩)) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ dom d →
        ExprProjTeleOK L.E L.B L.nodes dom d →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ (Ξ.snocVar d)
          (Leap.EndStatement.liftFree φ) body b →
        ExprProjTeleOK L.E L.B L.nodes body b →
        RepC W L Γ ρ (.lam dom σ body) (.lam ((d{ls}).subst sub) ((b{ls}).subst sub.lift))
    | pi {dom body σ ps₀ hnd₀ k m} {Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m}
        {φ : Std.U32 → Option (Var k)} {ls sub d b}
        (vals : Fin k → CVal) :
        SubstDenotesC ps₀ L.ps σ.subst ls →
        Metalean.Checker.Value.EnvTyped L.E Γ sub →
        FreeMapSound ρ.loc φ sub →
        (∀ j v, σ.cell j = some v → j < k) →
        (∀ i (hi : i < k), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
          σ.cell i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
          RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨k - 1 - i, by omega⟩)) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ dom d →
        ExprProjTeleOK L.E L.B L.nodes dom d →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ (Ξ.snocVar d)
          (Leap.EndStatement.liftFree φ) body b →
        ExprProjTeleOK L.E L.B L.nodes body b →
        RepC W L Γ ρ (.pi dom σ body) (.forallE ((d{ls}).subst sub) ((b{ls}).subst sub.lift))
    | lamType {dom body σ ps₀ hnd₀ k m'} {Ξ' : Leap.EndStatement.LocalContext L.ζ ps₀.length (k + 1) m'}
        {φ : Std.U32 → Option (Var k)} {ls sub D b B}
        (vals : Fin k → CVal) :
        RepC W L Γ ρ dom D →
        SubstDenotesC ps₀ L.ps σ.subst ls →
        Metalean.Checker.Value.EnvTyped L.E Γ sub →
        FreeMapSound ρ.loc φ sub →
        (∀ j v, σ.cell j = some v → j < k) →
        (∀ i (hi : i < k), ¬ Avoids W body (i + 1) →
          σ.cell i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), ¬ Avoids W body (i + 1) →
          RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨k - 1 - i, by omega⟩)) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ'
          (Leap.EndStatement.liftFree φ) body b →
        ExprProjTeleOK L.E L.B L.nodes body b →
        (L.E[Γ.snoc D] ⊢ (b{ls}).subst sub.lift : B) →
        RepC W L Γ ρ (.lamType dom σ body) (.forallE D B)
end

/-- Partial semantic validity of materialized checker locals `Lmap` in `(Γ, ρ)`:
for every materialized local slot `lid ↦ l` whose `Free` index `l.index` is assigned an expression
`e` by `ρ.loc` (`.var x` for binder-only locals, or `v'.subst sub` for let-bound locals), its type
`l.ty` is closed (`Below 0`) and reads as some `T` typing `e` in `L.E[Γ]` (allowing conversion
between `Γ.get x` and `T` for non-normal or duplicate-`lid` types), and if `l` is a let-bound
local (`l.value = some eVal`), `eVal` has no loose bound variables and reads as a term `v'`
definitionally equal to `e` at some type `T_v`. Vacuously true when `ρ.loc = fun _ => none`. -/
def LocalsPartialOK (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Lmap : Nat → Option LocalCode) : Prop :=
  ∀ lid l e, Lmap lid = some l → ρ.loc l.index = some e →
    l.ty.Below 0 ∧
    (∃ T, RepC W L Γ ρ l.ty T ∧ (L.E[Γ] ⊢ e : T)) ∧
    ∀ eVal, l.value = some eVal →
      (∀ j, Avoids W eVal j) ∧
      ∃ (k m : Nat) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k m)
        (φ : Std.U32 → Option (Var k)) (sub : Subst L.ζ L.ps.length k n)
        (v' : Expr L.ζ L.ps.length k) (T : Expr L.ζ L.ps.length n),
        Metalean.Checker.Value.EnvTyped L.E Γ sub ∧
        FreeMapSound ρ.loc φ sub ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ eVal v' ∧
        ExprProjTeleOK L.E L.B L.nodes eVal v' ∧
        (L.E[Γ] ⊢ e ≡ v'.subst sub : T)

/-- Full semantic validity of materialized checker locals `Lmap` in `(Γ, ρ)`:
every materialized slot `lid ↦ l` is assigned an expression in `ρ.loc`, plus `LocalsPartialOK`. -/
def LocalsOK (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Lmap : Nat → Option LocalCode) : Prop :=
  (∀ lid l, Lmap lid = some l → ∃ e, ρ.loc l.index = some e) ∧
  LocalsPartialOK W L Γ ρ Lmap

/-- Support-relative reading of a captured environment `σ : CEnv` into a total `EnvTyped`
substitution `sub : Subst L.ζ L.ps.length k n` with universe instantiation `ls` from `ps₀`. -/
def CEnvRepOn (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (σ : CEnv) (ps₀ : List Std.U32) (_hnd₀ : ps₀.Nodup) (k : Nat)
    (ls : Param ps₀.length → Level L.ps.length) (sub : Subst L.ζ L.ps.length k n)
    (support : Nat → Prop) : Prop :=
  SubstDenotesC ps₀ L.ps σ.subst ls ∧
  Metalean.Checker.Value.EnvTyped L.E Γ sub ∧
  (∀ j v, σ.cell j = some v → j < k) ∧
  ∀ i (hi : i < k), support i →
    ∃ v, σ.cell i = some v ∧ RepC W L Γ ρ v (sub ⟨k - 1 - i, by omega⟩)

mutual
  /-- Scopedness of a `CHead` in `(W, L, Γ, ρ)` WITHOUT assuming typing or constant resolution:
  - every `.rigid lvl ty` is assigned by `ρ.rigid` with `RepC W L Γ ρ ty (Γ.get x)`;
  - every `.loc lid idx ty val` is assigned an expression `e` by `ρ.loc` with `RepC W L Γ ρ ty T`
    and `L.E[Γ] ⊢ e : T`;
  - every `.const` has each universe level denotable in `L.ps` (ruling out non-monotone `Lvl`s),
    without assuming `L.B.resolve cname = some occ`;
  - every `.proj` has a `ValScoped` receiver (without assuming `owner` resolves or `GenericProjOK`). -/
  inductive HeadScoped (W : World) (L : LogicalWorld) {n : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n) :
      CHead → Prop where
    | rigid {lvl ty x} :
        ρ.rigid lvl = some x →
        RepC W L Γ ρ ty (Γ.get x) →
        HeadScoped W L Γ ρ (.rigid lvl ty)
    | loc {lid idx ty val e T} :
        ρ.loc idx = some e →
        RepC W L Γ ρ ty T →
        (L.E[Γ] ⊢ e : T) →
        HeadScoped W L Γ ρ (.loc lid idx ty val)
    | const {cname us cls} :
        (∀ u ∈ us, ∃ lv : Level L.ps.length, LvlDenotes L.ps u lv) →
        HeadScoped W L Γ ρ (.const cname us cls)
    | proj {owner field recv} :
        ValScoped W L Γ ρ recv →
        HeadScoped W L Γ ρ (.proj owner field recv)
    | stuck {fn} :
        ValScoped W L Γ ρ fn →
        HeadScoped W L Γ ρ (.stuck fn)
    | letVal {v ty e T} :
        RepC W L Γ ρ v e →
        RepC W L Γ ρ ty T →
        (L.E[Γ] ⊢ e : T) →
        HeadScoped W L Γ ρ (.letVal v ty)

  /-- Scopedness of a `CVal` in `(W, L, Γ, ρ)` WITHOUT assuming the value or its body syntax is
  typed:
  - every `.sort u` has `u` denotable as a `Metalean.Level L.ps.length`;
  - every `.neutral h args` has `HeadScoped h` and every argument `ValScoped`;
  - every closure `.lam`/`.pi`/`.lamType` has `σ.subst = id`, `FreeMapAgrees`, and `CEnvRepOn`
    (matching `MotiveInferFull`), without assuming its domain or body term is typed or denotes. -/
  inductive ValScoped (W : World) (L : LogicalWorld) {n : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n) :
      CVal → Prop where
    | sort {u} :
        (∃ lv : Level L.ps.length, LvlDenotes L.ps u lv) →
        ValScoped W L Γ ρ (.sort u)
    | nat {k} : ValScoped W L Γ ρ (.nat k)
    | str {e} : ValScoped W L Γ ρ (.str e)
    | byteArray {bs} : ValScoped W L Γ ρ (.byteArray bs)
    | unused : ValScoped W L Γ ρ .unused
    | neutral {h args} :
        HeadScoped W L Γ ρ h →
        (∀ (i : Nat) (hi : i < args.length), ValScoped W L Γ ρ (args[i]'hi)) →
        ValScoped W L Γ ρ (.neutral h args)
    | lam {dom σ body k sub} {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n}
        {φ : Std.U32 → Option (Var k)} :
        σ.noSubst = true →
        CtxEquiv L.E Ξ.toCtx Γ →
        SubstEquiv L.E Γ sub Ξ.letSubst →
        FreeMapAgrees ρ.loc φ sub →
        CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub
          (fun i => ¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
        ValScoped W L Γ ρ (.lam dom σ body)
    | pi {dom σ body k sub} {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n}
        {φ : Std.U32 → Option (Var k)} :
        σ.noSubst = true →
        CtxEquiv L.E Ξ.toCtx Γ →
        SubstEquiv L.E Γ sub Ξ.letSubst →
        FreeMapAgrees ρ.loc φ sub →
        CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub
          (fun i => ¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
        ValScoped W L Γ ρ (.pi dom σ body)
    | lamType {dom σ body k m' sub D b B} {Ξ' : Leap.EndStatement.LocalContext L.ζ L.ps.length (k + 1) m'}
        {φ : Std.U32 → Option (Var k)} :
        ValScoped W L Γ ρ dom →
        RepC W L Γ ρ dom D →
        (∃ uD, L.E[Γ] ⊢ D : .sort uD) →
        σ.noSubst = true →
        FreeMapAgrees ρ.loc φ sub →
        CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub
          (fun i => ¬ Avoids W body (i + 1)) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ'
          (Leap.EndStatement.liftFree φ) body b →
        ExprProjTeleOK L.E L.B L.nodes body b →
        (L.E[Γ.snoc D] ⊢ b.subst sub.lift : B) →
        ValScoped W L Γ ρ (.lamType dom σ body)
end

/-! ### 3. World-Scoped Declaration Premise and Static Agreement (`WorldAgreesC`) -/

/-- Exact reading of a physical row `d : DeclInfo` in `L` at occurrence `occ`:
type, unfoldable safe non-partial definition body, and inductive/constructor/recursor/quotient
coordinate correspondence. Completely `L.ps`-invariant (`M4`). -/
def RowReadsAsC (L : LogicalWorld) (d : DeclInfo) (occ : Occurrence) : Prop :=
  ∃ (rc : RoleCoord (ζ := L.ζ)) (hnd : d.params.Nodup)
    (ty₀ : Expr L.ζ d.params.length 0) (u : Level d.params.length),
    L.B.coord occ = some rc ∧
    ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) d.ty ty₀ ∧
    ExprProjTeleOK L.E L.B L.nodes d.ty ty₀ ∧
    (L.E[.nil] ⊢ ty₀ : .sort u) ∧
    (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
      let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
      ∃ t : Expr L.ζ ℓ 0,
        denoteCoord L.E L.B rc ls = some t ∧ (L.E[.nil] ⊢ t : ty₀{lsFun})) ∧
    (∀ val hints, d.kind = .Definition val hints → d.Safe →
      ∃ v₀ : Expr L.ζ d.params.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) val v₀ ∧
        ExprProjTeleOK L.E L.B L.nodes val v₀ ∧
        (L.E[.nil] ⊢ v₀ : ty₀) ∧
        ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length)
          (t : Expr L.ζ ℓ 0),
          let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
          denoteCoord L.E L.B rc ls = some t → (L.E[.nil] ⊢ t ≡ v₀{lsFun} : ty₀{lsFun})) ∧
    (∀ np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge,
      d.kind = .Inductive np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge →
      ∃ (ι : IndSig) (η : Head L.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
        (dec : IndBlockDecor L.E η),
        rc = .ind η sSort ∧ L.B.indDecor η = some dec ∧
        np.val = ι.nparams ∧ ni.val = ι.nindices sSort ∧
        all.val.length = ι.nsorts ∧
        (∃ hct : ctors.val.length = ι.nctors sSort,
          ∀ (j : Nat) (hj : j < ctors.val.length),
            ∃ occC, L.B.resolve (ctors.val[j]'hj) = some occC ∧
              L.B.coord occC = some (.ctor η sSort ⟨j, hct ▸ hj⟩)) ∧
        (rec = false →
          ι.nnested = 0 ∧
          ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0) ∧
        (∀ (c : Fin (ι.nctors sSort)), Leap.SessionTheory.RowFieldExchange L.E η dec (.inl sSort) c) ∧
        (isImp = false →
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c).nfields),
            (((L.E.get η).block.ctors s' c).ordinary f).level ≤ (L.E.get η).block.level) ∧
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c).nrecFields),
            ∃ u_r : Level ι.nlevels,
              (L.E[(L.E.get η).block.params ++ ((L.E.get η).block.ctors s' c).ordinaryTele] ⊢
                Metalean.Checker.Value.recFieldBaseType L.E η s' c r : .sort u_r) ∧
              u_r ≤ (L.E.get η).block.level)) ∧
        (hasProj = true → isImp = false ∧ ι.nctors sSort = 1 ∧ ι.nindices sSort = 0) ∧
        (hasEta = true →
          hasProj = true ∧ isImp = false ∧ ι.nctors sSort = 1 ∧ ι.nindices sSort = 0 ∧
          ι.nnested = 0 ∧
          ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0) ∧
        (∃ (u_res : Lvl) (hEq : ι.nlevels = d.params.length),
          RawUnivEval L.srcLevels res u_res ∧
          LvlDenotes d.params u_res (hEq ▸ (L.E.get η).block.level))) ∧
    (∀ ind np nf, d.kind = .Constructor ind np nf →
      ∃ (ι : IndSig) (η : Head L.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
        (c : Fin (ι.nctors sSort)) (occInd : Occurrence),
        rc = .ctor η sSort c ∧ L.B.resolve ind = some occInd ∧
        L.B.coord occInd = some (.ind η sSort) ∧
        np.val = ι.nparams ∧ nf.val = ι.allCtorArity (.inl sSort) c ∧
        ((L.E.get η).block.level = .zero →
          (∀ c' : Fin (ι.nctors sSort), c' = c) →
          (hi : IsEmpty (Fin (ι.nindices sSort))) →
          ∀ dec, L.B.indDecor η = some dec →
            ∃ (hEq : ι.nlevels = d.params.length),
              Leap.SessionTheory.WrittenCtorTele Layered.Session.index L.E η (Layered.Session.tableT L.B)
                (Layered.Session.nodesV L.nodes) d.ty sSort c hi dec (hEq ▸ ty₀))) ∧
    (∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
      ∃ (ι : IndSig) (η : Head L.ζ (.inductive ι)) (sSort : ι.SortIdx)
        (dec : IndBlockDecor L.E η) (occInd : Occurrence)
        (hpsLen : d.params.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)),
        rc = .recr η sSort ∧ L.B.indDecor η = some dec ∧
        L.B.resolve ind = some occInd ∧
        (match sSort with
         | .inl s => L.B.coord occInd = some (.ind η s)
         | .inr a =>
           let aux := (L.E.get η).block.auxSorts a
           L.B.coord occInd = some (.ind aux.head aux.sort)) ∧
        np.val = ι.nparams ∧ ni.val = ι.allNindices sSort ∧
        nm.val = ι.nsorts + ι.nnested ∧
        nmin.val = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
        (k = true →
          (∀ ν, (L.E.get η).block.level.eval ν = 0) ∧
          ι.nsorts = 1 ∧ ι.nnested = 0 ∧
          ∃ (h0 : 0 < ι.nsorts), ι.nctors ⟨0, h0⟩ = 1 ∧
            ∃ (hc0 : 0 < ι.nctors ⟨0, h0⟩), ι.allCtorArity (.inl ⟨0, h0⟩) ⟨0, hc0⟩ = 0) ∧
        let ls : Fin ι.nlevels → Level d.params.length := fun j =>
          if hop : dec.onlyProp then
            .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          else
            .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        let l : Level d.params.length :=
          if hop : dec.onlyProp then .zero
          else .param ⟨0, by simp [hop] at hpsLen; omega⟩
        ∀ r ∈ rules.val,
          ∃ (c : Fin (ι.allNctors sSort)) (occC : Occurrence)
            (rhs₀ : Expr L.ζ d.params.length 0),
            r.nfields.val = ι.allCtorArity sSort c ∧
            L.B.resolve r.ctor = some occC ∧
            (match sSort, c with
             | .inl s, c => L.B.coord occC = some (.ctor η s c)
             | .inr a, c =>
               let aux := (L.E.get η).block.auxSorts a
               let c_aux := c.cast aux.nctors_eq.symm
               L.B.coord occC = some (.ctor aux.head aux.sort c_aux) ∧
               ∀ dec_aux, L.B.indDecor aux.head = some dec_aux →
                 (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                   ((dec.ctorPerm (.inr a) c).toMeta j).val =
                     ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                       have hj := j.isLt; have h := aux.ctorArity_eq c
                       dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                       omega⟩).val) ∧
                 (dec.srcFields (.inr a) c =
                   (Metalean.Ctx.substN ((L.E.get η).block.auxParams η a Level.param .var)
                     (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                     ((dec_aux.srcFields (.inl aux.sort) c_aux){(L.E.get η).block.auxLevels a Level.param})).castEnd
                     (by
                       have h := aux.ctorArity_eq c
                       dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                       omega))) ∧
            ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) r.rhs rhs₀ ∧
            ExprProjTeleOK L.E L.B L.nodes r.rhs rhs₀ ∧
            (L.E[.nil] ⊢ rhs₀ : Leap.EndStatement.publicRuleRedexPiType L.E η ls l dec sSort c) ∧
            (L.E[Leap.EndStatement.publicRuleRedexCtx L.E η ls l dec sSort c] ⊢
              rhs₀.wkClosed.apps (fun v => .var v) ≡
                Leap.EndStatement.publicRuleSaturatedRedex L.E η ls l dec sSort c :
              Leap.EndStatement.publicRuleRedexRet L.E η ls dec sSort c)) ∧
    (∀ q, d.kind = .Quot q →
      ∃ (η : Head L.ζ (.quot .raised)),
        (q = "type" → rc = .quotTy η) ∧ (q = "ctor" → rc = .quotMk η) ∧
        (q = "lift" → rc = .quotLift η) ∧ (q = "ind" → rc = .quotInd η))

/-- World-scoped declaration premise: every physical row `L`
resolves reads as `W`'s row; nothing is claimed of unresolved rows. -/
def RowDeclSoundC (L : LogicalWorld) (W : World) : Prop :=
  ∀ (n : Std.U32) (d : DeclInfo) (occ : Occurrence),
    W.decl n = some d → L.B.resolve n = some occ → RowReadsAsC L d occ

/-- Static world agreement at key names `K`. Completely invariant under changing `L.ps`,
`L.unsafe_`, and `L.partial_` (`M4`). -/
structure WorldAgreesC (W : World) (g : GenContextC) (K : Std.U32 → Prop) (L : LogicalWorld) : Prop where
  declSound : RowDeclSoundC L W
  resolveSafe : ∀ n occ, L.B.resolve n = some occ → ∃ d, W.decl n = some d ∧ d.Safe
  resolvesSafeFoot : ∀ n d,
    CFootprint W g K n → W.decl n = some d → d.Safe →
    ∃ occ, L.B.resolve n = some occ
  spellingsAgree : ∀ sp ∈ fixedSpellings,
    match g.resolve sp with
    | none => L.B.support sp = none
    | some n =>
      match W.decl n with
      | some d =>
        if d.unsafe_ = false ∧ d.partial_ = false then
          ∃ occ, L.B.resolve n = some occ ∧ L.B.support sp = some occ
        else
          L.B.support sp = none
      | none => L.B.support sp = none
  knownMatch : GenKnownMatch W g
  nodesAgree : ∀ e nd, W.node e = some nd → L.nodes e.val = some nd
  nodesAgreeInv : ∀ e nd, L.nodes e.val = some nd → W.node e = some nd
  ctorCoordKind : ∀ n d occ {ι} (η : Head L.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
    (c : Fin (ι.nctors sSort)),
    W.decl n = some d → L.B.resolve n = some occ → L.B.coord occ = some (.ctor η sSort c) →
    ∃ ind np nf, d.kind = .Constructor ind np nf
  srcLevelsAgree : ∀ l u, W.srcLevel l = some u → L.srcLevels l.val = some u
  levelsAgree : ∀ l u, W.level l = some u → RawUnivEval L.srcLevels l u
  /-- Reserved-name shape guarantee (`builtins.rs:68-77`, `M4`): closed at `ℓ = 0`, covering `Nat`,
  `Nat.zero`, `Nat.succ`, and `Bool`. -/
  reservedBuiltins :
    (∀ n d, g.resolve `Nat = some n → W.decl n = some d → d.Safe →
      ∃ natT : Expr L.ζ 0 0,
        litC L.E L.B `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr L.ζ 0 0,
          litN L.E L.B k = some t ∧ (L.E[.nil] ⊢ t : natT))) ∧
    (∀ n d, g.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
      ∃ t : Expr L.ζ 0 0, litC L.E L.B `Nat.zero List.nil = some t) ∧
    (∀ n d, g.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
      ∃ t : Expr L.ζ 0 0, litC L.E L.B `Nat.succ List.nil = some t) ∧
    (∀ n d, g.resolve `Bool = some n → W.decl n = some d → d.Safe →
      ∃ boolT bt bf : Expr L.ζ 0 0,
        litC L.E L.B `Bool List.nil = some boolT ∧
        litC L.E L.B `Bool.true List.nil = some bt ∧
        litC L.E L.B `Bool.false List.nil = some bf ∧
        (L.E[.nil] ⊢ bt : boolT) ∧ (L.E[.nil] ⊢ bf : boolT))
  /-- Native arithmetic soundness closed at `ℓ = 0, Γ = .nil` (`M4`), so `WorldAgreesC` is
  completely invariant under `L.ps`. -/
  nativeSound : ∀ cname op x y r occ rc,
    W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
    NativeResult W op x y r →
    L.B.resolve cname = some occ →
    L.B.coord occ = some rc →
    ∃ (h' a' b' T r' : Expr L.ζ 0 0),
      denoteCoord L.E L.B rc List.nil = some h' ∧
      litN L.E L.B x = some a' ∧
      litN L.E L.B y = some b' ∧
      (∀ z, r = .nat z → litN L.E L.B z = some r') ∧
      (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
        ∃ bocc brc, L.B.resolve bname = some bocc ∧ L.B.coord bocc = some brc ∧
          denoteCoord L.E L.B brc List.nil = some r') ∧
      (L.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)
  /-- Native `ByteArray.size` and `ByteArray.getAsNat!` soundness closed at `ℓ = 0, Γ = .nil`. -/
  byteOpSound :
    (∀ cname bs occ rc,
      W.ClassIs cname .Definition → W.byteOp cname = some .size → W.authorized cname →
      L.B.resolve cname = some occ → L.B.coord occ = some rc →
      ∃ (h' b' r' T : Expr L.ζ 0 0),
        denoteCoord L.E L.B rc List.nil = some h' ∧
        litB L.E L.B bs = some b' ∧
        litN L.E L.B bs.length = some r' ∧
        (L.E[.nil] ⊢ .app h' b' ≡ r' : T)) ∧
    (∀ cname bs i occ rc,
      W.ClassIs cname .Definition → W.byteOp cname = some .getAsNat → W.authorized cname →
      L.B.resolve cname = some occ → L.B.coord occ = some rc →
      ∃ (h' b' i' r' T : Expr L.ζ 0 0),
        denoteCoord L.E L.B rc List.nil = some h' ∧
        litB L.E L.B bs = some b' ∧
        litN L.E L.B i = some i' ∧
        litN L.E L.B (if hi : i < bs.length then (bs[i]'hi).toNat else 0) = some r' ∧
        (L.E[.nil] ⊢ .app (.app h' b') i' ≡ r' : T))
  /-- Native UTF-8 data projection `String.0 (litS s) ≡ litB s.toUTF8` closed at `ℓ = 0, Γ = .nil`. -/
  strProjSound : ∀ e s nStr ol occStr {ι : IndSig} (η : Head L.ζ (.inductive ι))
    (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (hi : IsEmpty (Fin (ι.nindices sSort)))
    (dec : IndBlockDecor L.E η) (hlevels : ι.nlevels = 0) (hparams : ι.nparams = 0)
    (hlt : 0 < ι.allCtorArity (.inl sSort) c),
    W.node e = some (.Str s) → W.known.string = some nStr → W.StringTypeSchema e →
    W.known.string_of_list = some ol → W.authorized ol →
    L.B.resolve nStr = some occStr → L.B.coord occStr = some (.ind η sSort) →
    L.B.indDecor η = some dec → (∀ c', c' = c) →
    let ls0 : Fin ι.nlevels → Level 0 := fun i => Fin.elim0 (i.cast hlevels)
    let ps0 : Fin ι.nparams → Expr L.ζ 0 0 := fun i => Fin.elim0 (i.cast hparams)
    let fIdx := splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨0, hlt⟩)
    ∃ (s0 b0 T : Expr L.ζ 0 0) (v0 : Level 0),
      litS L.E L.B s = some s0 ∧
      litB L.E L.B s.toUTF8.data.toList = some b0 ∧
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi ls0 v0 fIdx ∧
      (L.E[.nil] ⊢
        Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
          sSort c hi ls0 v0 ps0 fIdx s0 ≡ b0 : T)
  /-- The decorated projection-motive clause at every decorated head: for a `Prop`-level, index-free,
  single-constructor member, the projection motive of each written field is typed at its positional
  field's sort once every earlier written field that a later one mentions has `GenericProjOK`. -/
  propProjMotiveOK : ∀ {ι : IndSig} (η : Head L.ζ (.inductive ι)) (dec : IndBlockDecor L.E η),
    L.B.indDecor η = some dec → Leap.SessionTheory.PropProjMotiveOKForDecor L.E L.pre η dec

/-- A predicate depending only on the logical binding table `(ζ, E, pre, B)`, hence
definitionally invariant under changing `L.ps`, `L.unsafe_`, `L.partial_`, `L.nodes`, and
`L.srcLevels`. -/
abbrev BindingPred : Type :=
  ∀ {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as},
    BindingTable E pre → Prop

/-- `WorldAgreesC` paired with a binding-table predicate `P L.B`. Used to thread Stage-1
axiom-head facts into `SoundnessMotiveP` without modifying `World`, `Derives`, or `WorldAgreesC`. -/
structure WorldAgreesP (P : BindingPred) (W : World) (g : GenContextC)
    (K : Std.U32 → Prop) (L : LogicalWorld) : Prop extends WorldAgreesC W g K L where
  pred : P L.B

instance {P : BindingPred} {W : World} {g : GenContextC} {K : Std.U32 → Prop} {L : LogicalWorld} :
    CoeOut (WorldAgreesP P W g K L) (WorldAgreesC W g K L) :=
  ⟨WorldAgreesP.toWorldAgreesC⟩

/-! ### 4. Pure `Derives` Meta-Statements & Frame-Invariance Statements (Unproved Until Confirmed) -/

/-- Closed-output footprint closure:
every declaration name occurring in any output of a `Derives` judgment lies in `CFootprint`
of its inputs (plus `g`'s resolved fixed spellings). Pure induction on `Derives`, independent
of logical worlds. -/
def FootprintClosedProp (W : World) (g : GenContextC) : Prop :=
  ∀ (Δ : Ctx) (f : Form),
    Derives W Δ f →
    ∀ c, f.outputNames W c → CFootprint W g (f.inputNames W Δ) c

/-- Term contains no `.Free` variable nodes. -/
inductive NoFree (node : Std.U32 → Option expr_ast.Node) : Std.U32 → Prop where
  | bound {e i} : node e = some (.Bound i) → NoFree node e
  | sort {e j} : node e = some (.«Sort» j) → NoFree node e
  | const {e n us} : node e = some (.Const n us) → NoFree node e
  | nat {e k} : node e = some (.Nat k) → NoFree node e
  | str {e s} : node e = some (.Str s) → NoFree node e
  | byteArray {e bs} : node e = some (.ByteArray bs) → NoFree node e
  | app {e f a} : node e = some (.App f a) → NoFree node f → NoFree node a → NoFree node e
  | lam {e d b} : node e = some (.Lam d b) → NoFree node d → NoFree node b → NoFree node e
  | pi {e d b} : node e = some (.Pi d b) → NoFree node d → NoFree node b → NoFree node e
  | letE {e t v b} : node e = some (.Let t v b) → NoFree node t → NoFree node v →
      NoFree node b → NoFree node e
  | proj {e n i s} : node e = some (.Proj n i s) → NoFree node s → NoFree node e

/-- Pure `ANY_SCOPE` scope-independence lemma on `Derives`:
a safe full inference of a closed, monomorphic, free-variable-free term transports to any
other checking scope `(ps, sc, u, p)`. (Note: verifying Rust's `infer_stamp` write/hit gates
is a store-contract obligation in `CacheOK`, outside this pure lemma.) -/
def ScopeIndependentInferProp (W : World) : Prop :=
  ∀ (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal)
    (ps : List Std.U32) (sc : Nat) (u p : Bool),
    Δ.unsafe_ = false →
    (∀ i, Avoids W e i) →
    NoFree W.node e →
    TermMonomorphic W e →
    Derives W Δ (.infer .full σ e τ) →
    Derives W (Δ.rescope ps sc u p) (.infer .full σ e τ)

/-- Frame invariance of `RepC`: reading a value `v` with
`v.Below d` depends on `ρ.rigid` only at levels `< d` (with `ρ.loc` fixed). In particular,
restricting `ρ.rigid` to `< k` when `v.Below k` preserves `RepC` without strengthening typing. -/
def RepCFrameProp (W : World) : Prop :=
  ∀ (L : LogicalWorld) (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
    (ρ₁ ρ₂ : VarMap L.ζ L.ps.length n) (v : CVal) (e : Expr L.ζ L.ps.length n),
    v.Below d →
    ρ₁.loc = ρ₂.loc →
    (∀ lvl < d, ρ₁.rigid lvl = ρ₂.rigid lvl) →
    RepC W L Γ ρ₁ v e →
    RepC W L Γ ρ₂ v e

/-- Context weakening of `RepC`: extending `Γ` to `Γ.snoc D` and lifting `ρ` preserves `RepC`. -/
def RepCWkProp (W : World) : Prop :=
  ∀ (L : LogicalWorld) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (D : Expr L.ζ L.ps.length n)
    (ρ : VarMap L.ζ L.ps.length n) (v : CVal) (e : Expr L.ζ L.ps.length n),
    RepC W L Γ ρ v e →
    RepC W L (Γ.snoc D) ρ.wk v e.wk

/-- Declaration-checking scope has no ambient free-variable locals (`Δ.locals = fun _ => none`). -/
def NoLocals (Δ : Ctx) : Prop := ∀ i, Δ.locals i = none

/-! ### 5. The Seven Core Judgment Motives -/

/-- **Core Motive 1 (`eval`):** conditional on typed source term `e` under `CEnvRepOn` of `σ`
in any agreeing logical world `L` (independent of `Δ.params` and `Δ.unsafe_`). -/
def MotiveEvalAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (v : CVal) : Prop :=
  (∀ c, CValNames W.node v c → CFootprint W g (Form.inputNames W Δ (.eval σ e v)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.eval σ e v)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (ps₀ : List Std.U32) (hnd₀ : ps₀.Nodup) (k : Nat) {m : Nat}
       (Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m) (φ : Std.U32 → Option (Var k))
       (ls : Param ps₀.length → Level L.ps.length) (sub : Subst L.ζ L.ps.length k n)
       (e' : Expr L.ζ ps₀.length k),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       σ.Below d →
       FreeMapSound ρ.loc φ sub →
       CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W e i) →
       ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ e e' →
       ExprProjTeleOK L.E L.B L.nodes e e' →
       (∃ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T) →
       v.Below d ∧
       ∃ r : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ v r ∧
         ∀ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T → L.E[Γ] ⊢ (e'{ls}).subst sub ≡ r : T)

abbrev MotiveEval (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (v : CVal) : Prop :=
  MotiveEvalAt (WorldAgreesC W g) W g Δ σ e v

abbrev MotiveEvalP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (v : CVal) : Prop :=
  MotiveEvalAt (WorldAgreesP BInv W g) W g Δ σ e v

/-- **Core Motive 2 (`apply`):** conditional on typed application `.app f' a'` in any agreeing `L`. -/
def MotiveApplyAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (f a r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.apply f a r)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.apply f a r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (f' a' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       f.Below d → a.Below d →
       RepC W L Γ ρ f f' →
       RepC W L Γ ρ a a' →
       (∃ T, L.E[Γ] ⊢ .app f' a' : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ .app f' a' : T → L.E[Γ] ⊢ .app f' a' ≡ r' : T)

abbrev MotiveApply (W : World) (g : GenContextC) (Δ : Ctx) (f a r : CVal) : Prop :=
  MotiveApplyAt (WorldAgreesC W g) W g Δ f a r

abbrev MotiveApplyP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (f a r : CVal) : Prop :=
  MotiveApplyAt (WorldAgreesP BInv W g) W g Δ f a r

/-- **Core Motive 3 (`whnf`):** conditional on typed input value `v` in any agreeing `L`. -/
def MotiveWhnfAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (v r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.whnf v r)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.whnf v r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (e : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       v.Below d →
       RepC W L Γ ρ v e →
       (∃ T, L.E[Γ] ⊢ e : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ r' : T)

abbrev MotiveWhnf (W : World) (g : GenContextC) (Δ : Ctx) (v r : CVal) : Prop :=
  MotiveWhnfAt (WorldAgreesC W g) W g Δ v r

abbrev MotiveWhnfP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (v r : CVal) : Prop :=
  MotiveWhnfAt (WorldAgreesP BInv W g) W g Δ v r

/-- **Core Motive 4 (`step`):** single weak-head reduction step, conditional on typed input `v`
in any agreeing `L`. -/
def MotiveStepAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (v r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.step v r)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.step v r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (e : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       v.Below d →
       RepC W L Γ ρ v e →
       (∃ T, L.E[Γ] ⊢ e : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ r' : T)

abbrev MotiveStep (W : World) (g : GenContextC) (Δ : Ctx) (v r : CVal) : Prop :=
  MotiveStepAt (WorldAgreesC W g) W g Δ v r

abbrev MotiveStepP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (v r : CVal) : Prop :=
  MotiveStepAt (WorldAgreesP BInv W g) W g Δ v r

/-- **Core Motive 5 (`conv`):** clean two-sided conversion (both operands typed in `L`, matching
`Metalean.Checker.Value.Soundness.FuelSound.conv`; `HalfTypedConstConv`/`NonUnfoldable` dropped
per D2 once `stringFull` checks arity 0 + safety). -/
def MotiveConvAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx) (x y : CVal) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.conv x y)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      x.Below d → y.Below d →
      RepC W L Γ ρ x e₁ →
      RepC W L Γ ρ y e₂ →
      (L.E[Γ] ⊢ e₁ : T₁) →
      (L.E[Γ] ⊢ e₂ : T₂) →
      L.E[Γ] ⊢ e₁ ≡ e₂ : T₁

abbrev MotiveConv (W : World) (g : GenContextC) (Δ : Ctx) (x y : CVal) : Prop :=
  MotiveConvAt (WorldAgreesC W g) W g Δ x y

abbrev MotiveConvP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (x y : CVal) : Prop :=
  MotiveConvAt (WorldAgreesP BInv W g) W g Δ x y

/-- **Auxiliary Motive (`infer .io`):** conditional on `e` already denoting a typed term in `L`
(regardless of `Δ.params` and `Δ.unsafe_`). -/
def MotiveInferIOAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.infer .io σ e τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (ps₀ : List Std.U32) (hnd₀ : ps₀.Nodup) (k : Nat) {m : Nat}
       (Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m) (φ : Std.U32 → Option (Var k))
       (ls : Param ps₀.length → Level L.ps.length) (sub : Subst L.ζ L.ps.length k n)
       (e' : Expr L.ζ ps₀.length k),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       σ.Below d →
       FreeMapSound ρ.loc φ sub →
       CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W e i) →
       ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ e e' →
       ExprProjTeleOK L.E L.B L.nodes e e' →
       (∃ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T) →
       τ.Below d ∧
       ∃ T' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ τ T' ∧ L.E[Γ] ⊢ (e'{ls}).subst sub : T')

abbrev MotiveInferIO (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  MotiveInferIOAt (WorldAgreesC W g) W g Δ σ e τ

abbrev MotiveInferIOP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  MotiveInferIOAt (WorldAgreesP BInv W g) W g Δ σ e τ

/-- **Core Motive 6 (`infer .full`):** conjunction of:
1. the conditional `.io` clause on already-typed inputs in ANY agreeing `L` (ignoring `Δ.params`
   and `Δ.unsafe_`, so rescoped `infer .full` premises in `ioOfFull`, `convEta`
   close on typed inputs without assuming `ps = L.ps`); and
2. the unconditional `.full` clause (`Δ.unsafe_ = false → L.ps = Δ.params → L.unsafe_ = false`,
   with `σ.subst = id`, `Ξ : LocalTele L.ζ L.ps.length k n` coupled to `(Γ, sub)` via `CtxEquiv`
   and `SubstEquiv`, `FreeMapAgrees ρ.loc φ sub`, and `LocalsOK W L Γ ρ Δ.locals`), producing
   `e'`, `T'`, `ExprDenotes`, `ExprProjTeleOK`, `RepC`, `e'.subst sub : T'`, and alternate-reading
   agreement. -/
def MotiveInferFullAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  MotiveInferIOAt WAg W g Δ σ e τ ∧
  (Δ.unsafe_ = false →
   ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.infer .full σ e τ)) L →
     L.ps = Δ.params → L.unsafe_ = false →
     ∀ (d : Nat) {n k : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : Std.U32 → Option (Var k))
       (sub : Subst L.ζ L.ps.length k n),
       (L.E[Γ] ⊢ ok) →
       CtxEquiv L.E Ξ.toCtx Γ →
       SubstEquiv L.E Γ sub Ξ.letSubst →
       RigidDomBelow ρ.rigid d →
       LocalsOK W L Γ ρ Δ.locals →
       σ.Below d →
       σ.noSubst = true →
       FreeMapAgrees ρ.loc φ sub →
       CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W e i) →
       τ.Below d ∧
       ∃ (e' : Expr L.ζ L.ps.length k) (T' : Expr L.ζ L.ps.length n),
         ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' ∧
         ExprProjTeleOK L.E L.B L.nodes e e' ∧
         RepC W L Γ ρ τ T' ∧
         (L.E[Γ] ⊢ e'.subst sub : T') ∧
         (∀ e₂ : Expr L.ζ L.ps.length k,
           ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e₂ →
           L.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : T'))

abbrev MotiveInferFull (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  MotiveInferFullAt (WorldAgreesC W g) W g Δ σ e τ

abbrev MotiveInferFullP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  MotiveInferFullAt (WorldAgreesP BInv W g) W g Δ σ e τ

/-- **Core Motive 7 (`vtype .io`):** conditional value typing on already-typed `v` in any
agreeing `L` (regardless of `Δ.params` and `Δ.unsafe_`). -/
def MotiveVTypeIOAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (v τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.vtype .io v τ)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.vtype .io v τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (e : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       v.Below d →
       RepC W L Γ ρ v e →
       (∃ T, L.E[Γ] ⊢ e : T) →
       τ.Below d ∧
       ∃ T' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ τ T' ∧ L.E[Γ] ⊢ e : T')

/-! ### 6. Auxiliary Motives Invoked by the Seven Core Judgments and Experiment Rules -/

abbrev MotiveVTypeIO (W : World) (g : GenContextC) (Δ : Ctx) (v τ : CVal) : Prop :=
  MotiveVTypeIOAt (WorldAgreesC W g) W g Δ v τ

abbrev MotiveVTypeIOP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (v τ : CVal) : Prop :=
  MotiveVTypeIOAt (WorldAgreesP BInv W g) W g Δ v τ

/-- Auxiliary motive for `vtype .full`: conjunction of `MotiveVTypeIOAt WAg` (for rescoped callers on
already-typed inputs) and unconditional `.full` value checking on any `ValScoped` input value
 (no typing or constant-resolution assumption on `v`). -/
def MotiveVTypeFullAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (v τ : CVal) : Prop :=
  MotiveVTypeIOAt WAg W g Δ v τ ∧
  (Δ.unsafe_ = false →
   ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.vtype .full v τ)) L →
     L.ps = Δ.params → L.unsafe_ = false →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsOK W L Γ ρ Δ.locals →
       v.Below d →
       ValScoped W L Γ ρ v →
       τ.Below d ∧
       ∃ (e T' : Expr L.ζ L.ps.length n),
         RepC W L Γ ρ v e ∧ RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ e : T'))

abbrev MotiveVTypeFull (W : World) (g : GenContextC) (Δ : Ctx) (v τ : CVal) : Prop :=
  MotiveVTypeFullAt (WorldAgreesC W g) W g Δ v τ

abbrev MotiveVTypeFullP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (v τ : CVal) : Prop :=
  MotiveVTypeFullAt (WorldAgreesP BInv W g) W g Δ v τ

/-- Auxiliary motive for `applySpine` (flat spine application in `stepDelta`/`stepIota`/`stepProj`). -/
def MotiveApplySpineAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (f : CVal) (args : List CVal) (r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.applySpine f args r)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.applySpine f args r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (f' : Expr L.ζ L.ps.length n) (args' : List (Expr L.ζ L.ps.length n)),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       f.Below d → (∀ a ∈ args, a.Below d) →
       RepC W L Γ ρ f f' →
       List.Forall₂ (RepC W L Γ ρ) args args' →
       (∃ T, L.E[Γ] ⊢ applyArgs f' args' : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ applyArgs f' args' : T →
           L.E[Γ] ⊢ applyArgs f' args' ≡ r' : T)

abbrev MotiveApplySpine (W : World) (g : GenContextC) (Δ : Ctx) (f : CVal) (args : List CVal) (r : CVal) : Prop :=
  MotiveApplySpineAt (WorldAgreesC W g) W g Δ f args r

abbrev MotiveApplySpineP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (f : CVal) (args : List CVal) (r : CVal) : Prop :=
  MotiveApplySpineAt (WorldAgreesP BInv W g) W g Δ f args r

/-- Auxiliary motive for `dom` (binder domain extraction). Also carries `MotiveEvalAt WAg` on the
syntactic domain when `v` is a `.lam` or `.pi` closure (used by `vLamFull`/`vPiFull` before
the body has been checked). -/
def MotiveDomAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (v D : CVal) : Prop :=
  (∀ c, CValNames W.node D c → CFootprint W g (Form.inputNames W Δ (.dom v D)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.dom v D)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (D₀ : Expr L.ζ L.ps.length n) (B₀ : Expr L.ζ L.ps.length (n + 1)),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       v.Below d →
       (RepC W L Γ ρ v (.forallE D₀ B₀) ∨ RepC W L Γ ρ v (.lam D₀ B₀)) →
       (∃ u, L.E[Γ] ⊢ D₀ : .sort u) →
       D.Below d ∧
       ∃ D' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ D D' ∧
         ∀ u, L.E[Γ] ⊢ D₀ : .sort u → L.E[Γ] ⊢ D₀ ≡ D' : .sort u) ∧
  (∀ dom σ body, (v = .lam dom σ body ∨ v = .pi dom σ body) → MotiveEvalAt WAg W g Δ σ dom D)

abbrev MotiveDom (W : World) (g : GenContextC) (Δ : Ctx) (v D : CVal) : Prop :=
  MotiveDomAt (WorldAgreesC W g) W g Δ v D

abbrev MotiveDomP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (v D : CVal) : Prop :=
  MotiveDomAt (WorldAgreesP BInv W g) W g Δ v D

/-- Auxiliary motive for `inst` (codomain instantiation of `.pi` or `.lamType`, including `.unused`
when `PiAvoids W p` — with companion relaxation for uninhabited skipped domains in `.pi`). -/
def MotiveInstAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (p a τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.inst p a τ)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.inst p a τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (D : Expr L.ζ L.ps.length n) (B : Expr L.ζ L.ps.length (n + 1))
       (u : Level L.ps.length),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       p.Below d → a.Below d →
       RepC W L Γ ρ p (.forallE D B) →
       (L.E[Γ] ⊢ .forallE D B : .sort u) →
       (∀ a' : Expr L.ζ L.ps.length n,
         (L.E[Γ] ⊢ a' : D) →
         (RepC W L Γ ρ a a' ∨ (a = .unused ∧ PiAvoids W p)) →
         τ.Below d ∧
         ∃ R : Expr L.ζ L.ps.length n,
           RepC W L Γ ρ τ R ∧
           ∀ u', L.E[Γ] ⊢ B.subst (Subst.id.extend a') : .sort u' →
             L.E[Γ] ⊢ B.subst (Subst.id.extend a') ≡ R : .sort u') ∧
       (∀ dom σ body, p = .pi dom σ body → PiAvoids W p →
         ∀ (B₀ : Expr L.ζ L.ps.length n) (u' : Level L.ps.length),
           B = B₀.wk → (L.E[Γ] ⊢ B₀ : .sort u') →
           τ.Below d ∧
           ∃ R : Expr L.ζ L.ps.length n,
             RepC W L Γ ρ τ R ∧
             L.E[Γ] ⊢ B₀ ≡ R : .sort u'))

abbrev MotiveInst (W : World) (g : GenContextC) (Δ : Ctx) (p a τ : CVal) : Prop :=
  MotiveInstAt (WorldAgreesC W g) W g Δ p a τ

abbrev MotiveInstP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (p a τ : CVal) : Prop :=
  MotiveInstAt (WorldAgreesP BInv W g) W g Δ p a τ

/-- Auxiliary motive for `instMany` (iterated codomain instantiation). -/
def MotiveInstManyAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (args : List CVal) (R : CVal) : Prop :=
  (∀ c, CValNames W.node R c → CFootprint W g (Form.inputNames W Δ (.instMany T args R)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.instMany T args R)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (f' T' : Expr L.ζ L.ps.length n) (args' : List (Expr L.ζ L.ps.length n)),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       T.Below d → (∀ a ∈ args, a.Below d) →
       RepC W L Γ ρ T T' →
       List.Forall₂ (RepC W L Γ ρ) args args' →
       (L.E[Γ] ⊢ f' : T') →
       (∃ U, L.E[Γ] ⊢ applyArgs f' args' : U) →
       R.Below d ∧
       ∃ R' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ R R' ∧ L.E[Γ] ⊢ applyArgs f' args' : R')

abbrev MotiveInstMany (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (args : List CVal) (R : CVal) : Prop :=
  MotiveInstManyAt (WorldAgreesC W g) W g Δ T args R

abbrev MotiveInstManyP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (args : List CVal) (R : CVal) : Prop :=
  MotiveInstManyAt (WorldAgreesP BInv W g) W g Δ T args R

/-- Auxiliary motive for `isProp` (both `true` and `false` verdicts on typed types in `L`). -/
def MotiveIsPropAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx) (T : CVal) (b : Bool) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.isProp T b)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (T' : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      T.Below d →
      RepC W L Γ ρ T T' →
      (∃ u, L.E[Γ] ⊢ T' : .sort u) →
      if b then (L.E[Γ] ⊢ T' : .sort .zero) else ¬ (L.E[Γ] ⊢ T' : .sort .zero)

abbrev MotiveIsProp (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (b : Bool) : Prop :=
  MotiveIsPropAt (WorldAgreesC W g) W g Δ T b

abbrev MotiveIsPropP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (b : Bool) : Prop :=
  MotiveIsPropAt (WorldAgreesP BInv W g) W g Δ T b

/-- Auxiliary motive for `level` (sort level of a typed type `T` in `L`). -/
def MotiveLevelAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx) (T : CVal) (u : Lvl) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.level T u)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (T' : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      T.Below d →
      RepC W L Γ ρ T T' →
      (∃ u₀, L.E[Γ] ⊢ T' : .sort u₀) →
      ∃ lv : Level L.ps.length, LvlDenotes L.ps u lv ∧ (L.E[Γ] ⊢ T' : .sort lv)

abbrev MotiveLevel (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (u : Lvl) : Prop :=
  MotiveLevelAt (WorldAgreesC W g) W g Δ T u

abbrev MotiveLevelP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (u : Lvl) : Prop :=
  MotiveLevelAt (WorldAgreesP BInv W g) W g Δ T u

/-- Auxiliary motive for `constType`: type of a resolved constant at universe arguments `us`. -/
def MotiveConstTypeAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (cname : Std.U32) (us : List Lvl)
    (T : CVal) : Prop :=
  (∀ c, CValNames W.node T c → CFootprint W g (Form.inputNames W Δ (.constType cname us T)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.constType cname us T)) L →
     ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (occ : Occurrence) (rc : RoleCoord (ζ := L.ζ))
       (ls : List (Level L.ps.length)) (t : Expr L.ζ L.ps.length 0),
       (L.E[Γ] ⊢ ok) →
       LocalsPartialOK W L Γ ρ Δ.locals →
       L.B.resolve cname = some occ →
       L.B.coord occ = some rc →
       List.Forall₂ (LvlDenotes L.ps) us ls →
       denoteCoord L.E L.B rc ls = some t →
       T.Below 0 ∧
       ∃ T' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ T T' ∧ (L.E[Γ] ⊢ t.wkClosed : T'))

abbrev MotiveConstType (W : World) (g : GenContextC) (Δ : Ctx) (cname : Std.U32) (us : List Lvl)
    (T : CVal) : Prop :=
  MotiveConstTypeAt (WorldAgreesC W g) W g Δ cname us T

abbrev MotiveConstTypeP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (cname : Std.U32) (us : List Lvl)
    (T : CVal) : Prop :=
  MotiveConstTypeAt (WorldAgreesP BInv W g) W g Δ cname us T

/-- Auxiliary motive for `headTy` (`.io` conditional; `.full` conditional + unconditional). -/
def MotiveHeadTyAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (h : CHead) (τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.headTy gr h τ)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.headTy gr h τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (h' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       h.Below d →
       CHeadRep W L Γ ρ h h' →
       (∃ T, L.E[Γ] ⊢ h' : T) →
       τ.Below d ∧
       ∃ T' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ h' : T')) ∧
  (gr = .full → Δ.unsafe_ = false →
   ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.headTy gr h τ)) L →
     L.ps = Δ.params → L.unsafe_ = false →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsOK W L Γ ρ Δ.locals →
       h.Below d →
       HeadScoped W L Γ ρ h →
       τ.Below d ∧
       ∃ (h' T' : Expr L.ζ L.ps.length n),
         CHeadRep W L Γ ρ h h' ∧ RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ h' : T'))

abbrev MotiveHeadTy (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (h : CHead) (τ : CVal) : Prop :=
  MotiveHeadTyAt (WorldAgreesC W g) W g Δ gr h τ

abbrev MotiveHeadTyP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (h : CHead) (τ : CVal) : Prop :=
  MotiveHeadTyAt (WorldAgreesP BInv W g) W g Δ gr h τ

/-- Auxiliary motive for `spine` (flat neutral spine typing, `.io` and `.full`). -/
def MotiveSpineAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade)
    (base T : CVal) (args : List CVal) (τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.spine gr base T args τ)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.spine gr base T args τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (c' T' : Expr L.ζ L.ps.length n) (args' : List (Expr L.ζ L.ps.length n)),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       T.Below d → (∀ a ∈ args, a.Below d) →
       RepC W L Γ ρ T T' →
       List.Forall₂ (RepC W L Γ ρ) args args' →
       (L.E[Γ] ⊢ c' : T') →
       (∃ U, L.E[Γ] ⊢ applyArgs c' args' : U) →
       τ.Below d ∧
       ∃ U' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ τ U' ∧ (L.E[Γ] ⊢ applyArgs c' args' : U')) ∧
  (gr = .full → Δ.unsafe_ = false →
   ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.spine gr base T args τ)) L →
     L.ps = Δ.params → L.unsafe_ = false →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (c' T' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsOK W L Γ ρ Δ.locals →
       T.Below d → (∀ a ∈ args, a.Below d) →
       (∀ a ∈ args, ValScoped W L Γ ρ a) →
       RepC W L Γ ρ T T' →
       (L.E[Γ] ⊢ c' : T') →
       τ.Below d ∧
       ∃ (args' : List (Expr L.ζ L.ps.length n)) (U' : Expr L.ζ L.ps.length n),
         List.Forall₂ (RepC W L Γ ρ) args args' ∧
         RepC W L Γ ρ τ U' ∧
         (L.E[Γ] ⊢ applyArgs c' args' : U'))

abbrev MotiveSpine (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade)
    (base T : CVal) (args : List CVal) (τ : CVal) : Prop :=
  MotiveSpineAt (WorldAgreesC W g) W g Δ gr base T args τ

abbrev MotiveSpineP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade)
    (base T : CVal) (args : List CVal) (τ : CVal) : Prop :=
  MotiveSpineAt (WorldAgreesP BInv W g) W g Δ gr base T args τ

/-- Auxiliary motive for `project` (structure projection reduction). Requires the projection term
`canonicalProjTerm` for `(owner, field, s)` to be valid & typed in `L` (`CHeadRep (.proj ...)`),
so an untyped receiver with an unsafe owner cannot forge a reduction; also records `r.Below d`
whenever `s` is typed in `L` (used when `projFieldsUses` skips an avoided field). -/
def MotiveProjectAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx)
    (s : CVal) (owner : Std.U32) (field : Nat) (r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.project s owner field r)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.project s owner field r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       s.Below d →
       (∀ s', RepC W L Γ ρ s s' → (∃ T, L.E[Γ] ⊢ s' : T) → r.Below d) ∧
       (∀ p' : Expr L.ζ L.ps.length n,
         CHeadRep W L Γ ρ (.proj owner field s) p' →
         (∃ U, L.E[Γ] ⊢ p' : U) →
         r.Below d ∧
         ∃ r' : Expr L.ζ L.ps.length n,
           RepC W L Γ ρ r r' ∧
           ∀ U, L.E[Γ] ⊢ p' : U → L.E[Γ] ⊢ p' ≡ r' : U))

abbrev MotiveProject (W : World) (g : GenContextC) (Δ : Ctx)
    (s : CVal) (owner : Std.U32) (field : Nat) (r : CVal) : Prop :=
  MotiveProjectAt (WorldAgreesC W g) W g Δ s owner field r

abbrev MotiveProjectP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx)
    (s : CVal) (owner : Std.U32) (field : Nat) (r : CVal) : Prop :=
  MotiveProjectAt (WorldAgreesP BInv W g) W g Δ s owner field r

/-- Auxiliary motive for `projType`: given a typed receiver `s : st`
in `L`, produces a valid `CHeadRep (.proj owner field s) p'` (forcing `owner` to resolve in `L`
from `st`'s typing!) and `RepC τ T'` with `L.E[Γ] ⊢ p' : T'`. -/
def MotiveProjTypeAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade)
    (s st : CVal) (owner : Std.U32) (field : Nat) (τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.projType gr s st owner field τ)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.projType gr s st owner field τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (s' st' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       s.Below d → st.Below d →
       RepC W L Γ ρ s s' →
       RepC W L Γ ρ st st' →
       (L.E[Γ] ⊢ s' : st') →
       (gr = .io → ∃ p' U, CHeadRep W L Γ ρ (.proj owner field s) p' ∧ L.E[Γ] ⊢ p' : U) →
       τ.Below d ∧
       ∃ (p' T' : Expr L.ζ L.ps.length n),
         CHeadRep W L Γ ρ (.proj owner field s) p' ∧
         RepC W L Γ ρ τ T' ∧
         (L.E[Γ] ⊢ p' : T'))

abbrev MotiveProjType (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade)
    (s st : CVal) (owner : Std.U32) (field : Nat) (τ : CVal) : Prop :=
  MotiveProjTypeAt (WorldAgreesC W g) W g Δ gr s st owner field τ

abbrev MotiveProjTypeP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade)
    (s st : CVal) (owner : Std.U32) (field : Nat) (τ : CVal) : Prop :=
  MotiveProjTypeAt (WorldAgreesP BInv W g) W g Δ gr s st owner field τ

/-- Auxiliary motive for `spines` (spine conversion, including `spinesProof` via proof irrelevance). -/
def MotiveSpinesAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx)
    (h : CHead) (xs ys : List CVal) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.spines h xs ys)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (h' : Expr L.ζ L.ps.length n) (xs' ys' : List (Expr L.ζ L.ps.length n))
      (T₁ T₂ : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      h.Below d → (∀ a ∈ xs, a.Below d) → (∀ b ∈ ys, b.Below d) →
      CHeadRep W L Γ ρ h h' →
      List.Forall₂ (RepC W L Γ ρ) xs xs' →
      List.Forall₂ (RepC W L Γ ρ) ys ys' →
      (L.E[Γ] ⊢ applyArgs h' xs' : T₁) →
      (L.E[Γ] ⊢ applyArgs h' ys' : T₂) →
      L.E[Γ] ⊢ applyArgs h' xs' ≡ applyArgs h' ys' : T₁

abbrev MotiveSpines (W : World) (g : GenContextC) (Δ : Ctx)
    (h : CHead) (xs ys : List CVal) : Prop :=
  MotiveSpinesAt (WorldAgreesC W g) W g Δ h xs ys

abbrev MotiveSpinesP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx)
    (h : CHead) (xs ys : List CVal) : Prop :=
  MotiveSpinesAt (WorldAgreesP BInv W g) W g Δ h xs ys

/-- Auxiliary motive for `structEta` (structure η-expansion of a typed value `m` in `L`). -/
def MotiveStructEtaAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (m r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.structEta induct m r)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.structEta induct m r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (m' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       m.Below d →
       RepC W L Γ ρ m m' →
       (∃ T, L.E[Γ] ⊢ m' : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ m' : T → L.E[Γ] ⊢ m' ≡ r' : T)

abbrev MotiveStructEta (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (m r : CVal) : Prop :=
  MotiveStructEtaAt (WorldAgreesC W g) W g Δ induct m r

abbrev MotiveStructEtaP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (m r : CVal) : Prop :=
  MotiveStructEtaAt (WorldAgreesP BInv W g) W g Δ induct m r

/-- Auxiliary motive for `byteArrayType` (`.io` conditional; `.full` conditional + unconditional). -/
def MotiveByteArrayTypeAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (v τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.byteArrayType gr v τ)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.byteArrayType gr v τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (v' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       RepC W L Γ ρ v v' →
       (∃ T, L.E[Γ] ⊢ v' : T) →
       τ.Below 0 ∧
       ∃ T' : Expr L.ζ L.ps.length n, RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ v' : T')) ∧
  (gr = .full → Δ.unsafe_ = false →
   ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.byteArrayType gr v τ)) L →
     L.ps = Δ.params → L.unsafe_ = false →
     ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       LocalsOK W L Γ ρ Δ.locals →
       τ.Below 0 ∧
       ∃ (v' T' : Expr L.ζ L.ps.length n),
         RepC W L Γ ρ v v' ∧ RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ v' : T'))

abbrev MotiveByteArrayType (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (v τ : CVal) : Prop :=
  MotiveByteArrayTypeAt (WorldAgreesC W g) W g Δ gr v τ

abbrev MotiveByteArrayTypeP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (v τ : CVal) : Prop :=
  MotiveByteArrayTypeAt (WorldAgreesP BInv W g) W g Δ gr v τ

/-- Auxiliary motive for `stringType` (`.io` conditional; `.full` conditional + unconditional).
Both grades use the string schema. -/
def MotiveStringTypeAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (s τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.stringType gr s τ)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.stringType gr s τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (s' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       RepC W L Γ ρ s s' →
       (∃ T, L.E[Γ] ⊢ s' : T) →
       τ.Below 0 ∧
       ∃ T' : Expr L.ζ L.ps.length n, RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ s' : T')) ∧
  (gr = .full → Δ.unsafe_ = false →
   ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.stringType gr s τ)) L →
     L.ps = Δ.params → L.unsafe_ = false →
     ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       LocalsOK W L Γ ρ Δ.locals →
       τ.Below 0 ∧
       ∃ (s' T' : Expr L.ζ L.ps.length n),
         RepC W L Γ ρ s s' ∧ RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ s' : T'))

abbrev MotiveStringType (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (s τ : CVal) : Prop :=
  MotiveStringTypeAt (WorldAgreesC W g) W g Δ gr s τ

abbrev MotiveStringTypeP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (s τ : CVal) : Prop :=
  MotiveStringTypeAt (WorldAgreesP BInv W g) W g Δ gr s τ

/-- Auxiliary motive for `checkValue` (bidirectional λ/Π checking at pin `9f5a5d8b4d`,
`nbe.rs:5619-5672`): given a verified target type `t' : .sort u` in `L`, checks `v` against `t`
and produces `v'` with `ExprDenotes`, `v'.subst sub : t'.subst sub`, and alternate-reading
agreement. -/
def MotiveCheckValueAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx)
    (allSame : Bool) (σ : CEnv) (v t : Std.U32) : Prop :=
  Δ.unsafe_ = false →
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.checkValue allSame σ v t)) L →
    L.ps = Δ.params → L.unsafe_ = false →
    ∀ (d : Nat) {n k mt : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n)
      (Ξ_t : Leap.EndStatement.LocalContext L.ζ L.ps.length k mt)
      (φ : Std.U32 → Option (Var k))
      (sub : Subst L.ζ L.ps.length k n) (t' : Expr L.ζ L.ps.length k) (u : Level L.ps.length),
      (L.E[Γ] ⊢ ok) →
      CtxEquiv L.E Ξ.toCtx Γ →
      SubstEquiv L.E Γ sub Ξ.letSubst →
      RigidDomBelow ρ.rigid d →
      LocalsOK W L Γ ρ Δ.locals →
      σ.Below d →
      σ.noSubst = true →
      FreeMapAgrees ρ.loc φ sub →
      CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub
        (fun i => ¬ Avoids W v i ∨ ¬ Avoids W t i) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ_t φ t t' →
      ExprProjTeleOK L.E L.B L.nodes t t' →
      (L.E[Γ] ⊢ t'.subst sub : .sort u) →
      ∃ v' : Expr L.ζ L.ps.length k,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ v v' ∧
        ExprProjTeleOK L.E L.B L.nodes v v' ∧
        (L.E[Γ] ⊢ v'.subst sub : t'.subst sub) ∧
        (∀ v₂ : Expr L.ζ L.ps.length k,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ v v₂ →
          L.E[Γ] ⊢ v'.subst sub ≡ v₂.subst sub : t'.subst sub)

abbrev MotiveCheckValue (W : World) (g : GenContextC) (Δ : Ctx)
    (allSame : Bool) (σ : CEnv) (v t : Std.U32) : Prop :=
  MotiveCheckValueAt (WorldAgreesC W g) W g Δ allSame σ v t

abbrev MotiveCheckValueP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx)
    (allSame : Bool) (σ : CEnv) (v t : Std.U32) : Prop :=
  MotiveCheckValueAt (WorldAgreesP BInv W g) W g Δ allSame σ v t

/-- Auxiliary motive for `sigArg`: the `k`-th telescope parameter of `cname`'s declared type is
a proposition (`Prop`, i.e., has type `.sort .zero`) under every well-typed `k`-argument prefix. -/
def MotiveSigArgAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx) (cname : Std.U32) (k : Nat) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.sigArg cname k)) L →
    ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
      (occ : Occurrence) (rc : RoleCoord (ζ := L.ζ))
      (ls : List (Level L.ps.length)) (t : Expr L.ζ L.ps.length 0)
      (pre : List (Expr L.ζ L.ps.length n)) (D : Expr L.ζ L.ps.length n)
      (B : Expr L.ζ L.ps.length (n + 1)),
      (L.E[Γ] ⊢ ok) →
      L.B.resolve cname = some occ →
      L.B.coord occ = some rc →
      denoteCoord L.E L.B rc ls = some t →
      pre.length = k →
      (L.E[Γ] ⊢ applyArgs t.wkClosed pre : .forallE D B) →
      L.E[Γ] ⊢ D : .sort .zero

abbrev MotiveSigArg (W : World) (g : GenContextC) (Δ : Ctx) (cname : Std.U32) (k : Nat) : Prop :=
  MotiveSigArgAt (WorldAgreesC W g) W g Δ cname k

abbrev MotiveSigArgP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (cname : Std.U32) (k : Nat) : Prop :=
  MotiveSigArgAt (WorldAgreesP BInv W g) W g Δ cname k

/-- Auxiliary motive for `teleArg`: stepping `k - j` binders into a Π-type `T` reaches a domain
in `Prop` (`.sort .zero`), polymorphic in the target level instantiation `ls` and context `Γ₂` so
`sigArg` can transport a `d.params`-scoped declaration type to any caller `L`. -/
def MotiveTeleArgAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx) (T : CVal) (j k : Nat) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.teleArg T j k)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (T' : Expr L.ζ L.ps.length n) (uT : Level L.ps.length),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      T.Below d →
      RepC W L Γ ρ T T' →
      (L.E[Γ] ⊢ T' : .sort uT) →
      ∀ {ℓ₂ m : Nat} (ls : Param L.ps.length → Level ℓ₂)
        (Γ₂ : Metalean.Ctx L.ζ ℓ₂ 0 m) (σ : Subst L.ζ ℓ₂ n m)
        (f₂ : Expr L.ζ ℓ₂ m) (pre : List (Expr L.ζ ℓ₂ m))
        (D : Expr L.ζ ℓ₂ m) (B : Expr L.ζ ℓ₂ (m + 1)),
        (L.E[Γ₂] ⊢ ok) →
        (L.E[Γ₂] ⊢ σ ⊣ Γ{ls}) →
        (L.E[Γ₂] ⊢ f₂ : (T'{ls}).subst σ) →
        j + pre.length = k →
        (L.E[Γ₂] ⊢ applyArgs f₂ pre : .forallE D B) →
        L.E[Γ₂] ⊢ D : .sort .zero

abbrev MotiveTeleArg (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (j k : Nat) : Prop :=
  MotiveTeleArgAt (WorldAgreesC W g) W g Δ T j k

abbrev MotiveTeleArgP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (j k : Nat) : Prop :=
  MotiveTeleArgAt (WorldAgreesP BInv W g) W g Δ T j k

/-- Auxiliary motive for `asNat`: a typed value `v` reduces in `L` to the named numeral `litN k`. -/
def MotiveAsNatAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx) (v : CVal) (k : Nat) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.asNat v k)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (e : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      v.Below d →
      RepC W L Γ ρ v e →
      (∃ T, L.E[Γ] ⊢ e : T) →
      ∃ t : Expr L.ζ L.ps.length 0,
        litN L.E L.B k = some t ∧
        ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ t.wkClosed : T

abbrev MotiveAsNat (W : World) (g : GenContextC) (Δ : Ctx) (v : CVal) (k : Nat) : Prop :=
  MotiveAsNatAt (WorldAgreesC W g) W g Δ v k

abbrev MotiveAsNatP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (v : CVal) (k : Nat) : Prop :=
  MotiveAsNatAt (WorldAgreesP BInv W g) W g Δ v k

/-- Auxiliary motive for `byteList`: byte list `bs` builds `litU8List bs`. -/
def MotiveByteListAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (bs : List UInt8) (r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.byteList bs r)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.byteList bs r)) L →
     ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       LocalsPartialOK W L Γ ρ Δ.locals →
       r.Below 0 ∧
       ∀ t : Expr L.ζ L.ps.length 0, litU8List L.E L.B bs = some t → RepC W L Γ ρ r t.wkClosed)

abbrev MotiveByteList (W : World) (g : GenContextC) (Δ : Ctx) (bs : List UInt8) (r : CVal) : Prop :=
  MotiveByteListAt (WorldAgreesC W g) W g Δ bs r

abbrev MotiveByteListP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (bs : List UInt8) (r : CVal) : Prop :=
  MotiveByteListAt (WorldAgreesP BInv W g) W g Δ bs r

/-- Auxiliary motive for `byteArrayData`: builds `Array.mk.{0} UInt8 (litU8List bs)`. -/
def MotiveByteArrayDataAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (bs : List UInt8) (r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.byteArrayData bs r)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.byteArrayData bs r)) L →
     ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       LocalsPartialOK W L Γ ρ Δ.locals →
       r.Below 0 ∧
       ∀ (arrMk u8 l : Expr L.ζ L.ps.length 0),
         litC L.E L.B `Array.mk ([Level.zero]) = some arrMk →
         litC L.E L.B `UInt8 List.nil = some u8 →
         litU8List L.E L.B bs = some l →
         RepC W L Γ ρ r (Expr.app (.app arrMk u8) l).wkClosed)

abbrev MotiveByteArrayData (W : World) (g : GenContextC) (Δ : Ctx) (bs : List UInt8) (r : CVal) : Prop :=
  MotiveByteArrayDataAt (WorldAgreesC W g) W g Δ bs r

abbrev MotiveByteArrayDataP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (bs : List UInt8) (r : CVal) : Prop :=
  MotiveByteArrayDataAt (WorldAgreesP BInv W g) W g Δ bs r

/-- Auxiliary motive for `cong` and `congBody`: structural congruence implies `MotiveConvAt WAg`. -/
abbrev MotiveCongAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (x y : CVal) : Prop :=
  MotiveConvAt WAg W g Δ x y

abbrev MotiveCong (W : World) (g : GenContextC) (Δ : Ctx) (x y : CVal) : Prop :=
  MotiveCongAt (WorldAgreesC W g) W g Δ x y

abbrev MotiveCongP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (x y : CVal) : Prop :=
  MotiveCongAt (WorldAgreesP BInv W g) W g Δ x y

/-- Auxiliary motive for `convArgs` / `congArgs`: pairwise conversion on typed argument lists. -/
def MotiveConvArgsAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx) (xs ys : List CVal) : Prop :=
  xs.length = ys.length ∧
  ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
    MotiveConvAt WAg W g Δ (xs[i]'hx) (ys[i]'hy)

abbrev MotiveConvArgs (W : World) (g : GenContextC) (Δ : Ctx) (xs ys : List CVal) : Prop :=
  MotiveConvArgsAt (WorldAgreesC W g) W g Δ xs ys

abbrev MotiveConvArgsP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (xs ys : List CVal) : Prop :=
  MotiveConvArgsAt (WorldAgreesP BInv W g) W g Δ xs ys

/-- Auxiliary motive for `etaFields`: applies projections `f .. fields - 1` of `m` onto `acc`. -/
def MotiveEtaFieldsAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx)
    (m : CVal) (induct : Std.U32) (f fields : Nat) (acc r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.etaFields m induct f fields acc r)) c) ∧
  (∀ (L : LogicalWorld),
     WAg (Form.inputNames W Δ (.etaFields m induct f fields acc r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (acc' : Expr L.ζ L.ps.length n) (projs : List (Expr L.ζ L.ps.length n)),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       m.Below d → acc.Below d →
       RepC W L Γ ρ acc acc' →
       projs.length = fields - f →
       (∀ j (hj : j < projs.length), CHeadRep W L Γ ρ (.proj induct (f + j) m) (projs[j]'hj)) →
       (∃ T, L.E[Γ] ⊢ applyArgs acc' projs : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ applyArgs acc' projs : T →
           L.E[Γ] ⊢ applyArgs acc' projs ≡ r' : T)

abbrev MotiveEtaFields (W : World) (g : GenContextC) (Δ : Ctx)
    (m : CVal) (induct : Std.U32) (f fields : Nat) (acc r : CVal) : Prop :=
  MotiveEtaFieldsAt (WorldAgreesC W g) W g Δ m induct f fields acc r

abbrev MotiveEtaFieldsP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx)
    (m : CVal) (induct : Std.U32) (f fields : Nat) (acc r : CVal) : Prop :=
  MotiveEtaFieldsAt (WorldAgreesP BInv W g) W g Δ m induct f fields acc r

/-- Step-permission oracle (CPS form) for `projFields s owner f (f + rem)` starting at type `T'`
with postcondition `Post`: every `has_projections = true` structure is predicative (`isImp = false`),
so every field is unconditionally projectable. -/
def ProjFieldsPermAux (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (s : CVal) (owner : Std.U32)
    (Post : Expr L.ζ L.ps.length n → Prop) :
    Nat → Nat → Expr L.ζ L.ps.length n → Prop
  | 0, _, T' => Post T'
  | k + 1, f, T' =>
      ∀ D B u, (L.E[Γ] ⊢ T' ≡ .forallE D B : .sort u) →
        ∃ p', CHeadRep W L Γ ρ (.proj owner f s) p' ∧ (L.E[Γ] ⊢ p' : D) ∧
          ProjFieldsPermAux W L Γ ρ s owner Post k (f + 1)
            (B.subst (Subst.id.extend p'))

def ProjFieldsPerm (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (s : CVal) (owner : Std.U32)
    (Post : Expr L.ζ L.ps.length n → Prop)
    (f i : Nat) (T' : Expr L.ζ L.ps.length n) : Prop :=
  f ≤ i ∧ ProjFieldsPermAux W L Γ ρ s owner Post (i - f) f T'

/-- Auxiliary motive for `projFields`: advances the constructor field telescope from field `f` to
field `i`, projecting only used fields and skipping unused fields. -/
def MotiveProjFieldsAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx)
    (s : CVal) (owner : Std.U32) (f i : Nat) (T R : CVal) : Prop :=
  (∀ c, CValNames W.node R c → CFootprint W g (Form.inputNames W Δ (.projFields s owner f i T R)) c) ∧
  (∀ (L : LogicalWorld),
     WAg (Form.inputNames W Δ (.projFields s owner f i T R)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (T' : Expr L.ζ L.ps.length n) (Post : Expr L.ζ L.ps.length n → Prop),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       s.Below d → T.Below d →
       (∃ s' st', RepC W L Γ ρ s s' ∧ (L.E[Γ] ⊢ s' : st')) →
       (∀ A B u, (L.E[Γ] ⊢ A ≡ B : .sort u) → Post A → Post B) →
       RepC W L Γ ρ T T' →
       (∃ uT, L.E[Γ] ⊢ T' : .sort uT) →
       ProjFieldsPerm W L Γ ρ s owner Post f i T' →
       R.Below d ∧
       ∃ R' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ R R' ∧ Post R')

abbrev MotiveProjFields (W : World) (g : GenContextC) (Δ : Ctx)
    (s : CVal) (owner : Std.U32) (f i : Nat) (T R : CVal) : Prop :=
  MotiveProjFieldsAt (WorldAgreesC W g) W g Δ s owner f i T R

abbrev MotiveProjFieldsP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx)
    (s : CVal) (owner : Std.U32) (f i : Nat) (T R : CVal) : Prop :=
  MotiveProjFieldsAt (WorldAgreesP BInv W g) W g Δ s owner f i T R

/-- Auxiliary motive for `etaConvFields` (`M1`): fieldwise projection conversion for `etaConv`. -/
def MotiveEtaConvFieldsAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx)
    (x : CVal) (induct : Std.U32) (f : Nat) (args : List CVal) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.etaConvFields x induct f args)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (projs args' : List (Expr L.ζ L.ps.length n)),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      x.Below d → (∀ a ∈ args, a.Below d) →
      (hpl : projs.length = args.length) →
      (hfa : List.Forall₂ (RepC W L Γ ρ) args args') →
      (∀ (j : Nat) (hj : j < args.length),
        CHeadRep W L Γ ρ (.proj induct (f + j) x) (projs[j]'(hpl.symm ▸ hj))) →
      (∀ (j : Nat) (hj : j < args.length),
        ∃ T₁ T₂, (L.E[Γ] ⊢ projs[j]'(hpl.symm ▸ hj) : T₁) ∧
          (L.E[Γ] ⊢ args'[j]'(hfa.length_eq ▸ hj) : T₂)) →
      ∀ (j : Nat) (hj : j < args.length) (T : Expr L.ζ L.ps.length n),
        (L.E[Γ] ⊢ projs[j]'(hpl.symm ▸ hj) : T) →
        L.E[Γ] ⊢ projs[j]'(hpl.symm ▸ hj) ≡ args'[j]'(hfa.length_eq ▸ hj) : T

abbrev MotiveEtaConvFields (W : World) (g : GenContextC) (Δ : Ctx)
    (x : CVal) (induct : Std.U32) (f : Nat) (args : List CVal) : Prop :=
  MotiveEtaConvFieldsAt (WorldAgreesC W g) W g Δ x induct f args

abbrev MotiveEtaConvFieldsP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx)
    (x : CVal) (induct : Std.U32) (f : Nat) (args : List CVal) : Prop :=
  MotiveEtaConvFieldsAt (WorldAgreesP BInv W g) W g Δ x induct f args

/-- Auxiliary motive for `etaConvUnder`: `x` and `y` typed at the type `t` are convertible there. -/
def MotiveEtaConvUnderAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx) (x y t : CVal) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.etaConvUnder x y t)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (e₁ e₂ T : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      x.Below d → y.Below d → t.Below d →
      RepC W L Γ ρ x e₁ → RepC W L Γ ρ y e₂ → RepC W L Γ ρ t T →
      (L.E[Γ] ⊢ e₁ : T) → (L.E[Γ] ⊢ e₂ : T) →
      L.E[Γ] ⊢ e₁ ≡ e₂ : T

abbrev MotiveEtaConvUnder (W : World) (g : GenContextC) (Δ : Ctx) (x y t : CVal) : Prop :=
  MotiveEtaConvUnderAt (WorldAgreesC W g) W g Δ x y t

abbrev MotiveEtaConvUnderP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (x y t : CVal) : Prop :=
  MotiveEtaConvUnderAt (WorldAgreesP BInv W g) W g Δ x y t

/-- Auxiliary motive for `kCtor` (`M2`): K-like constructor replacement for a major premise
living in `Prop` (`.sort .zero`), justified by `Defeq.proofIrrel`. -/
def MotiveKCtorAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (np : Nat) (m k : CVal) : Prop :=
  (∀ c, CValNames W.node k c → CFootprint W g (Form.inputNames W Δ (.kCtor induct np m k)) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.kCtor induct np m k)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (e : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       m.Below d →
       (∀ indD inp ini ctors rec nst all res idx isImp isK hasProj hasEta hasLarge,
         W.decl induct = some indD →
         indD.kind = .Inductive inp ini ctors rec nst all res idx isImp isK hasProj hasEta hasLarge →
         np = inp.val) →
       RepC W L Γ ρ m e →
       (∃ T, (L.E[Γ] ⊢ e : T) ∧ (L.E[Γ] ⊢ T : .sort .zero)) →
       k.Below d ∧
       ∃ k' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ k k' ∧
         ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ k' : T)

abbrev MotiveKCtor (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (np : Nat) (m k : CVal) : Prop :=
  MotiveKCtorAt (WorldAgreesC W g) W g Δ induct np m k

abbrev MotiveKCtorP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (np : Nat) (m k : CVal) : Prop :=
  MotiveKCtorAt (WorldAgreesP BInv W g) W g Δ induct np m k

/-- Auxiliary motive for `iotaK` (`M2`): `MotiveKCtorAt WAg` when `k = true`, `MotiveWhnfAt WAg` otherwise. -/
def MotiveIotaKAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx)
    (k : Bool) (induct : Std.U32) (np : Nat) (m m' : CVal) : Prop :=
  if k then MotiveKCtorAt WAg W g Δ induct np m m' else MotiveWhnfAt WAg W g Δ m m'

abbrev MotiveIotaK (W : World) (g : GenContextC) (Δ : Ctx)
    (k : Bool) (induct : Std.U32) (np : Nat) (m m' : CVal) : Prop :=
  MotiveIotaKAt (WorldAgreesC W g) W g Δ k induct np m m'

abbrev MotiveIotaKP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx)
    (k : Bool) (induct : Std.U32) (np : Nat) (m m' : CVal) : Prop :=
  MotiveIotaKAt (WorldAgreesP BInv W g) W g Δ k induct np m m'

/-- Auxiliary motive for `iotaEta`: same logical content as `MotiveWhnfAt WAg`, keeping `induct` in
`Form.inputNames` so `etaExpand` preserves footprint and world agreement from `structEta`. -/
def MotiveIotaEtaAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (m m' : CVal) : Prop :=
  (∀ c, CValNames W.node m' c → CFootprint W g (Form.inputNames W Δ (.iotaEta induct m m')) c) ∧
  (∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.iotaEta induct m m')) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (e : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       m.Below d →
       RepC W L Γ ρ m e →
       (∃ T, L.E[Γ] ⊢ e : T) →
       m'.Below d ∧
       ∃ e' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ m' e' ∧
         ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ e' : T)

abbrev MotiveIotaEta (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (m m' : CVal) : Prop :=
  MotiveIotaEtaAt (WorldAgreesC W g) W g Δ induct m m'

abbrev MotiveIotaEtaP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (m m' : CVal) : Prop :=
  MotiveIotaEtaAt (WorldAgreesP BInv W g) W g Δ induct m m'

/-- Auxiliary motive for `unitLike`: every represented well-formed type `T'` satisfies
substitution-stable definitional uniqueness (`Sound.UnitLikeProp`). -/
def MotiveUnitLikeAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx) (T : CVal) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.unitLike T)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (T' : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      T.Below d →
      RepC W L Γ ρ T T' →
      (L.E[Γ] ⊢ T' typ) →
      Sound.UnitLikeProp L.E Γ T'

abbrev MotiveUnitLike (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) : Prop :=
  MotiveUnitLikeAt (WorldAgreesC W g) W g Δ T

abbrev MotiveUnitLikeP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) : Prop :=
  MotiveUnitLikeAt (WorldAgreesP BInv W g) W g Δ T

/-- Auxiliary motive for `unitFields`: every Π-binder domain in `T`'s field telescope
satisfies `Sound.UnitLikeProp`. -/
def MotiveUnitFieldsAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx) (T : CVal) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.unitFields T)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (f' T' : Expr L.ζ L.ps.length n) (args' : List (Expr L.ζ L.ps.length n))
      (D : Expr L.ζ L.ps.length n) (B : Expr L.ζ L.ps.length (n + 1)),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      T.Below d →
      RepC W L Γ ρ T T' →
      (L.E[Γ] ⊢ f' : T') →
      (L.E[Γ] ⊢ applyArgs f' args' : .forallE D B) →
      Sound.UnitLikeProp L.E Γ D

abbrev MotiveUnitFields (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) : Prop :=
  MotiveUnitFieldsAt (WorldAgreesC W g) W g Δ T

abbrev MotiveUnitFieldsP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) : Prop :=
  MotiveUnitFieldsAt (WorldAgreesP BInv W g) W g Δ T

/-- Auxiliary motive for `partialRec`: interleaved open comparison of `other : T_o` against
partial recursor `s : T_s`, closing back at BOTH original types `T_o` and `T_s`. -/
def MotivePartialRecAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop) (W : World) (_g : GenContextC) (Δ : Ctx)
    (other o_ty s s_ty : CVal) (rem : Nat) : Prop :=
  ∀ (L : LogicalWorld), WAg (Form.inputNames W Δ (.partialRec other o_ty s s_ty rem)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (o' s' T_o T_s : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      other.Below d → o_ty.Below d → s.Below d → s_ty.Below d →
      RepC W L Γ ρ other o' → RepC W L Γ ρ s s' →
      (∃ T_o', RepC W L Γ ρ o_ty T_o' ∧ (L.E[Γ] ⊢ T_o ≡ T_o' typ)) →
      (∃ T_s', RepC W L Γ ρ s_ty T_s' ∧ (L.E[Γ] ⊢ T_s ≡ T_s' typ)) →
      (L.E[Γ] ⊢ o' : T_o) → (L.E[Γ] ⊢ s' : T_s) →
      (L.E[Γ] ⊢ T_o ≡ T_s typ) ∧ (L.E[Γ] ⊢ o' ≡ s' : T_s) ∧ (L.E[Γ] ⊢ o' ≡ s' : T_o)

/-! ### 7. Unified Motive Table (`SoundnessMotive`) -/

abbrev MotivePartialRec (W : World) (g : GenContextC) (Δ : Ctx)
    (other o_ty s s_ty : CVal) (rem : Nat) : Prop :=
  MotivePartialRecAt (WorldAgreesC W g) W g Δ other o_ty s s_ty rem

abbrev MotivePartialRecP (BInv : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx)
    (other o_ty s s_ty : CVal) (rem : Nat) : Prop :=
  MotivePartialRecAt (WorldAgreesP BInv W g) W g Δ other o_ty s s_ty rem

/-- Unified soundness motive over every constructor of `Form`. The seven core judgments
(`eval`, `apply`, `whnf`, `step`, `conv`, `infer .full`, `vtype .io`) and all auxiliary
judgments invoked by the 11+ experiment rules carry their full agreeing-world `Metalean`
statements; the remaining internal iota/quot/etaConv helpers carry output-footprint closure
and conversion/reduction statements aligned with `MotiveWhnfAt WAg`/`MotiveConvAt WAg`. -/
def SoundnessMotiveAt (WAg : (Std.U32 → Prop) → LogicalWorld → Prop)
    (W : World) (g : GenContextC) (Δ : Ctx) (f : Form) : Prop :=
  match f with
  -- The 7 core judgments:
  | .eval σ e v => MotiveEvalAt WAg W g Δ σ e v
  | .apply fn a r => MotiveApplyAt WAg W g Δ fn a r
  | .whnf v r => MotiveWhnfAt WAg W g Δ v r
  | .step v r => MotiveStepAt WAg W g Δ v r
  | .conv x y => MotiveConvAt WAg W g Δ x y
  | .infer .full σ e τ => MotiveInferFullAt WAg W g Δ σ e τ
  | .vtype .io v τ => MotiveVTypeIOAt WAg W g Δ v τ
  -- Auxiliary judgments directly invoked by the 7 core judgments & experiment rules:
  | .infer .io σ e τ => MotiveInferIOAt WAg W g Δ σ e τ
  | .vtype .full v τ => MotiveVTypeFullAt WAg W g Δ v τ
  | .applySpine fn args r => MotiveApplySpineAt WAg W g Δ fn args r
  | .dom v D => MotiveDomAt WAg W g Δ v D
  | .inst p a τ => MotiveInstAt WAg W g Δ p a τ
  | .instMany T args R => MotiveInstManyAt WAg W g Δ T args R
  | .isProp T b => MotiveIsPropAt WAg W g Δ T b
  | .level T u => MotiveLevelAt WAg W g Δ T u
  | .constType n us T => MotiveConstTypeAt WAg W g Δ n us T
  | .headTy gr h τ => MotiveHeadTyAt WAg W g Δ gr h τ
  | .spine gr base T args τ => MotiveSpineAt WAg W g Δ gr base T args τ
  | .project s n i r => MotiveProjectAt WAg W g Δ s n i r
  | .projType gr s st n i τ => MotiveProjTypeAt WAg W g Δ gr s st n i τ
  | .spines h xs ys => MotiveSpinesAt WAg W g Δ h xs ys
  | .structEta induct m r => MotiveStructEtaAt WAg W g Δ induct m r
  | .byteArrayType gr v τ => MotiveByteArrayTypeAt WAg W g Δ gr v τ
  | .stringType gr s τ => MotiveStringTypeAt WAg W g Δ gr s τ
  | .checkValue allSame σ v t => MotiveCheckValueAt WAg W g Δ allSame σ v t
  | .sigArg n k => MotiveSigArgAt WAg W g Δ n k
  | .teleArg T j k => MotiveTeleArgAt WAg W g Δ T j k
  | .asNat v k => MotiveAsNatAt WAg W g Δ v k
  | .byteList bs r => MotiveByteListAt WAg W g Δ bs r
  | .byteArrayData bs r => MotiveByteArrayDataAt WAg W g Δ bs r
  | .cong x y => MotiveCongAt WAg W g Δ x y
  | .congBody x y => MotiveCongAt WAg W g Δ x y
  | .convArgs xs ys => MotiveConvArgsAt WAg W g Δ xs ys
  | .congArgs xs ys => MotiveConvArgsAt WAg W g Δ xs ys
  | .etaFields m induct f fields acc r => MotiveEtaFieldsAt WAg W g Δ m induct f fields acc r
  | .projFields s n f i T R => MotiveProjFieldsAt WAg W g Δ s n f i T R
  -- Remaining internal iota/quot/etaConv helpers (M1/M2):
  | .iotaK k induct np m m' => MotiveIotaKAt WAg W g Δ k induct np m m'
  | .iotaEta induct m m' => MotiveIotaEtaAt WAg W g Δ induct m m'
  | .iotaLit m m' => MotiveWhnfAt WAg W g Δ m m'
  | .kCtor induct np m k => MotiveKCtorAt WAg W g Δ induct np m k
  | .etaConv x y => MotiveConvAt WAg W g Δ x y
  | .etaConvFields x induct f args => MotiveEtaConvFieldsAt WAg W g Δ x induct f args
  | .etaConvUnder x y t => MotiveEtaConvUnderAt WAg W g Δ x y t
  | .unitLike T => MotiveUnitLikeAt WAg W g Δ T
  | .unitFields T => MotiveUnitFieldsAt WAg W g Δ T
  | .partialRec other o_ty s s_ty rem => MotivePartialRecAt WAg W g Δ other o_ty s s_ty rem
  | .iotaCheck .. | .quotCheck .. | .majorPremise .. | .sameFamily .. =>
      ∀ c, f.outputNames W c → CFootprint W g (f.inputNames W Δ) c


abbrev SoundnessMotive (W : World) (g : GenContextC) (Δ : Ctx) (f : Form) : Prop :=
  SoundnessMotiveAt (WorldAgreesC W g) W g Δ f

abbrev SoundnessMotiveP (P : BindingPred) (W : World) (g : GenContextC) (Δ : Ctx) (f : Form) : Prop :=
  SoundnessMotiveAt (WorldAgreesP P W g) W g Δ f

/-- Contravariant transport of `SoundnessMotiveAt` along an implication on world-agreement predicates. -/
theorem soundnessMotiveAt_map {A₁ A₂ : (Std.U32 → Prop) → LogicalWorld → Prop}
    (hmap : ∀ {K L}, A₂ K L → A₁ K L)
    {W : World} {g : GenContextC} {Δ : Ctx} {f : Form}
    (h : SoundnessMotiveAt A₁ W g Δ f) : SoundnessMotiveAt A₂ W g Δ f := by
  cases f with
  | eval σ e v => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | apply fn a r => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | whnf v r => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | step v r => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | conv x y => exact fun L hL => h L (hmap hL)
  | infer gr σ e τ =>
    cases gr with
    | io => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
    | full => exact ⟨⟨h.1.1, fun L hL => h.1.2 L (hmap hL)⟩, fun huns L hL => h.2 huns L (hmap hL)⟩
  | vtype gr v τ =>
    cases gr with
    | io => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
    | full => exact ⟨⟨h.1.1, fun L hL => h.1.2 L (hmap hL)⟩, fun huns L hL => h.2 huns L (hmap hL)⟩
  | applySpine fn args r => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | dom v D =>
    exact ⟨h.1, fun L hL => h.2.1 L (hmap hL),
      fun dom σ body hv => ⟨(h.2.2 dom σ body hv).1, fun L hL => (h.2.2 dom σ body hv).2 L (hmap hL)⟩⟩
  | inst p a τ => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | instMany T args R => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | isProp T b => exact fun L hL => h L (hmap hL)
  | level T u => exact fun L hL => h L (hmap hL)
  | constType n us T => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | headTy gr h' τ =>
    exact ⟨h.1, fun L hL => h.2.1 L (hmap hL), fun hgr huns L hL => h.2.2 hgr huns L (hmap hL)⟩
  | spine gr base T args τ =>
    exact ⟨h.1, fun L hL => h.2.1 L (hmap hL), fun hgr huns L hL => h.2.2 hgr huns L (hmap hL)⟩
  | project s n i r => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | projType gr s st n i τ => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | spines h' xs ys => exact fun L hL => h L (hmap hL)
  | structEta induct m r => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | byteArrayType gr v τ =>
    exact ⟨h.1, fun L hL => h.2.1 L (hmap hL), fun hgr huns L hL => h.2.2 hgr huns L (hmap hL)⟩
  | stringType gr s τ =>
    exact ⟨h.1, fun L hL => h.2.1 L (hmap hL), fun hgr huns L hL => h.2.2 hgr huns L (hmap hL)⟩
  | checkValue allSame σ v t => exact fun huns L hL => h huns L (hmap hL)
  | sigArg n k => exact fun L hL => h L (hmap hL)
  | teleArg T j k => exact fun L hL => h L (hmap hL)
  | asNat v k => exact fun L hL => h L (hmap hL)
  | byteList bs r => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | byteArrayData bs r => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | cong x y => exact fun L hL => h L (hmap hL)
  | congBody x y => exact fun L hL => h L (hmap hL)
  | convArgs xs ys => exact ⟨h.1, fun i hx hy L hL => h.2 i hx hy L (hmap hL)⟩
  | congArgs xs ys => exact ⟨h.1, fun i hx hy L hL => h.2 i hx hy L (hmap hL)⟩
  | etaFields m induct f fields acc r => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | projFields s n f i T R => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | iotaK k induct np m m' =>
    cases k with
    | false => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
    | true => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | iotaEta induct m m' => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | iotaLit m m' => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | kCtor induct np m k => exact ⟨h.1, fun L hL => h.2 L (hmap hL)⟩
  | etaConv x y => exact fun L hL => h L (hmap hL)
  | etaConvFields x induct f args => exact fun L hL => h L (hmap hL)
  | etaConvUnder x y t => exact fun L hL => h L (hmap hL)
  | unitLike T => exact fun L hL => h L (hmap hL)
  | unitFields T => exact fun L hL => h L (hmap hL)
  | partialRec other o_ty s s_ty rem => exact fun L hL => h L (hmap hL)
  | iotaCheck => exact h
  | quotCheck => exact h
  | majorPremise => exact h
  | sameFamily => exact h

/-- Specialize `SoundnessMotiveP (fun _ => True)` back to `SoundnessMotive` (`WorldAgreesC`). -/
theorem soundnessMotive_of_P {W : World} {g : GenContextC} {Δ : Ctx} {f : Form}
    (h : SoundnessMotiveP (fun _ => True) W g Δ f) : SoundnessMotive W g Δ f :=
  soundnessMotiveAt_map (fun hL => ⟨hL, trivial⟩) h

end Layered.Nbe
