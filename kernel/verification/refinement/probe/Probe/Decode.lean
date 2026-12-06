import Kernel
import LeapRefinement.Decode
import LeapRefinement.EndStatement.Syntax
import LeapRefinement.EndStatement.Realizes
import LeapRefinement.Levels.Store
import LeapRefinement.Levels.Universe
import LeapRefinement.Terms.Arena
import Metalean.Typing.Defs
import Metalean.Typing.Inversion
import Metalean.Typing.Substitution
import Metalean.Typing.InstLevel
import Metalean.Typing.Map

/-!
# Evaluator Representation, Decoded Environments, and Shared Postconditions

Representation layer and operation postconditions for `Kernel.nbe.*`:

- Reuses `Leap.EndStatement.{arenaCell, UnivDenotes, RawUnivDenotes, BindingTable, LocalTele,
  denoteCoord, ExprDenotes, TypedRead, RoleCoord.map, IndBlockDecor.map}` and
  `Leap.Refinement.Levels.LevelArenaWF`.
- Models monotone world extension `WorldCompat W₁ W₂` via `Env.Prefix` (`W₁.E.as ⟶ W₂.E.as`),
  `HeadRuleSet.MapsTo`, binding-table extension, and arena growth while allowing ambient
  `(ps, unsafe_, partial_)` to vary across jobs.
- Decodes all four Rust `EnvNode` layouts (root, cons, dense frame, sparse/pruned frame) in
  `EnvDenotes`, with one concrete `example` per shape, and universe substitutions in `SubstDenotes`.
- Reads rigid variables `Head::Var(lvl, ty)` through an arbitrary partial assignment
  `ρ : Nat → Option (Var n)` into a well-formed context `Γ`, paired with `ValRigidsBelow` /
  `EnvRigidsBelow`.
- Defines the structural store invariant `StoreCore` and the shared operation postconditions
  (`StrongConvPost`, `EvalPost`, `WhnfPost`, `DomainPost`, `InstPost`, `InferValPost`,
  `InferOnlyPost`, `InferFullPost`, `ConstCheckPost`, `ConstTypePost`, `SortLevelPost`,
  `TypeLevelPost`, `PropTypePost`, `ConstLevelListMatches`).
-/

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory
  Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms

namespace Probe

/-! ### 1. Physical Sentinels and Table / Map / Index Invariants -/

def NONE_U32 : U32 := 4294967295#u32
def STUCK_U32 : U32 := 4294967294#u32
def DENSE_FRAME : U32 := 2147483648#u32
def UNUSED_V : U32 := 0#u32
def ROOT_ENV : U32 := 0#u32
def ANY_SCOPE : U32 := 4294967295#u32
def ALL_VARIABLES : U64 := 18446744073709551615#u64
def EMPTY_KEY : Array U32 2#usize := Array.make 2#usize (NONE_U32 :: NONE_U32 :: [])

def isDenseFrame (fs : U32) : Bool :=
  fs != NONE_U32 && (fs &&& DENSE_FRAME) != 0#u32

def packPair (a b : U32) : Array U32 2#usize := Array.make 2#usize (a :: b :: [])

def slotKey0 {T : Type} (s : Kernel.table.Slot T) : U32 := s.key.val[0]!
def slotKey1 {T : Type} (s : Kernel.table.Slot T) : U32 := s.key.val[1]!

/-- Every occupied slot in an open-addressed `table.Table` satisfies `P k₀ k₁ val`. -/
def TableInv {T : Type} (tbl : Kernel.table.Table T) (P : U32 → U32 → T → Prop) : Prop :=
  ∀ i (hi : i < tbl.slots.val.length),
    let sl := tbl.slots.val[i]'hi
    sl.key ≠ EMPTY_KEY → P (slotKey0 sl) (slotKey1 sl) sl.value

/-- Well-formedness of a `table.Lossy` table: active epoch is nonzero (`table.rs:217,272–277`). -/
def LossyWF {T : Type} {BITS : U32} (l : Kernel.table.Lossy T BITS) : Prop :=
  l.epoch.val ≠ 0

/-- Every live slot (`slot.epoch = l.epoch`) in a `table.Lossy` satisfies `P k₀ k₁ val`
where `slot.key = (k₀.val <<< 32) ||| k₁.val`. -/
def LossyInv {T : Type} {BITS : U32} (l : Kernel.table.Lossy T BITS)
    (P : U32 → U32 → T → Prop) : Prop :=
  ∀ i (hi : i < l.slots.val.length),
    let sl := l.slots.val[i]'hi
    sl.epoch = l.epoch →
    ∀ k₀ k₁ : U32, sl.key.val = k₀.val * 2 ^ 32 + k₁.val → P k₀ k₁ sl.value

/-- Every entry `(k, v)` in a `HashMap` satisfies `P k v`. -/
def HashMapInv {K V H A : Type}
    (m : std.collections.hash.map.HashMap K V H A)
    (P : K → V → Prop) : Prop :=
  ∀ k v, (k, v) ∈ m.contents.entries → P k v

/-! ### 2. Evaluator World, Monotone Extension (`WorldCompat`), and Predecessor Declaration Soundness -/

/-- Logical world for a checking run (`ideas/kernel-refinement.md` §2). -/
structure EvalWorld where
  ζ : Sigs
  E : Env ζ
  hE : EnvWF E
  K : HeadRuleSet ζ
  hK : K = .all
  pre : punitEnv.as ⟶ E.as
  B : BindingTable E pre
  nodes : Nat → Option Kernel.expr_ast.Node
  «meta» : Nat → Option Kernel.scope_backend.Meta
  srcLevels : Nat → Option Kernel.level_ast.Univ
  ps : List U32
  hnodup : ps.Nodup
  unsafe_ : Bool
  partial_ : Bool

private theorem head_map_refl {ζ : Sigs} {sig : Sig} (η : Head ζ sig) :
    η.map Sigs.Prefix.refl = η := rfl

private theorem head_map_comp {ζ₁ ζ₂ ζ₃ : Sigs} {sig : Sig}
    (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃) (η : Head ζ₁ sig) :
    (η.map p₁).map p₂ = η.map (p₁ ≫ p₂) := by
  induction p₂ with
  | refl => rfl
  | step p₂ ih => exact congrArg Head.there ih

private theorem env_prefix_sigs_trans {ζ₁ ζ₂ ζ₃ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {E₃ : Env ζ₃}
    (p₁ : E₁.as ⟶ E₂.as) (p₂ : E₂.as ⟶ E₃.as) :
    (Env.Prefix.trans p₁ p₂).sigs = p₁.sigs ≫ p₂.sigs := by
  induction p₂ with
  | refl => rfl
  | step p₂ ih => exact congrArg Sigs.Prefix.step (ih p₁)

private theorem expr_map_refl {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    e.map Sigs.Prefix.refl = e := by
  rw [Expr.map_eq_mapHead]
  exact Expr.mapHead_id e

private theorem expr_map_comp {ζ₁ ζ₂ ζ₃ : Sigs} {ℓ n : Nat}
    (f : ζ₁ ⟶ ζ₂) (g : ζ₂ ⟶ ζ₃) (e : Expr ζ₁ ℓ n) :
    (e.map f).map g = e.map (f ≫ g) := by
  rw [Expr.map_eq_mapHead, Expr.map_eq_mapHead, Expr.map_eq_mapHead, Expr.mapHead_comp]
  have h : g.toHeadRen.comp f.toHeadRen = (f ≫ g).toHeadRen := by
    simp only [HeadRen.comp, Sigs.Prefix.toHeadRen]
    congr 1
    funext sig η
    exact head_map_comp f g η
  rw [h]

private theorem ctx_map_refl {ζ : Sigs} {ℓ m n : Nat} (Γ : Ctx ζ ℓ m n) :
    Γ.map Sigs.Prefix.refl = Γ := by
  induction Γ with
  | nil => rfl
  | snoc Γ A ih => exact congrArg₂ Ctx.snoc ih (expr_map_refl A)

private theorem ctx_map_comp {ζ₁ ζ₂ ζ₃ : Sigs} {ℓ m n : Nat}
    (f : ζ₁ ⟶ ζ₂) (g : ζ₂ ⟶ ζ₃) (Γ : Ctx ζ₁ ℓ m n) :
    (Γ.map f).map g = Γ.map (f ≫ g) := by
  induction Γ with
  | nil => rfl
  | snoc Γ A ih => exact congrArg₂ Ctx.snoc ih (expr_map_comp f g A)

private theorem roleCoord_map_refl {ζ : Sigs} (rc : RoleCoord (ζ := ζ)) :
    rc.map Sigs.Prefix.refl = rc := by
  cases rc <;> rfl

private theorem roleCoord_map_comp {ζ₁ ζ₂ ζ₃ : Sigs}
    (f : ζ₁ ⟶ ζ₂) (g : ζ₂ ⟶ ζ₃) (rc : RoleCoord (ζ := ζ₁)) :
    (rc.map f).map g = rc.map (f ≫ g) := by
  cases rc <;> simp [RoleCoord.map, head_map_comp]

private theorem indBlockDecor_map_refl {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (d : IndBlockDecor E η) :
    d.map (Env.Prefix.refl (E := E)) = d := by
  cases d with
  | mk perm fields op =>
    simp only [IndBlockDecor.map, Env.Prefix.sigs]
    congr 1
    funext s c
    exact ctx_map_refl (fields s c)

private theorem indBlockDecor_map_comp {ζ₁ ζ₂ ζ₃ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {E₃ : Env ζ₃}
    (f : E₁.as ⟶ E₂.as) (g : E₂.as ⟶ E₃.as) {ι : IndSig}
    {η : Head ζ₁ (.inductive ι)} (d : IndBlockDecor E₁ η) :
    HEq ((d.map f).map g) (d.map (Env.Prefix.trans f g)) := by
  cases d with
  | mk perm fields op =>
    have hη : (η.map f.sigs).map g.sigs = η.map (Env.Prefix.trans f g).sigs := by
      rw [env_prefix_sigs_trans, head_map_comp]
    have hfields :
        (fun s c => ((fields s c).map f.sigs).map g.sigs) =
        (fun s c => (fields s c).map (Env.Prefix.trans f g).sigs) := by
      funext s c
      rw [env_prefix_sigs_trans, ctx_map_comp]
    have hGen :
        ∀ {η₁ η₂ : Head ζ₃ (.inductive ι)} (he : η₁ = η₂)
          {fs₁ fs₂ : (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) →
            Ctx ζ₃ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity s c)},
          fs₁ = fs₂ →
          HEq (IndBlockDecor.mk (E := E₃) (η := η₁) perm fs₁ op)
              (IndBlockDecor.mk (E := E₃) (η := η₂) perm fs₂ op) := by
      intro η₁ η₂ he fs₁ fs₂ hfs
      cases he; cases hfs; rfl
    exact hGen hη hfields

/-- Logical environment and binding-table compatibility witnessed by an explicit environment
prefix arrow `ext : W₁.E.as ⟶ W₂.E.as` within one synthetic context generation: every fixed
spelling resolves identically (same occurrence, or equally absent) on both sides. -/
structure EnvCompat (W₁ W₂ : EvalWorld) (ext : W₁.E.as ⟶ W₂.E.as) : Prop where
  headRules : W₁.K.MapsTo ext.sigs W₂.K
  preEq : Env.Prefix.trans W₁.pre ext = W₂.pre
  resolveExt : ∀ slot occ, W₁.B.resolve slot = some occ → W₂.B.resolve slot = some occ
  coordExt : ∀ o rc, W₁.B.coord o = some rc → W₂.B.coord o = some (rc.map ext.sigs)
  supportEq : ∀ k, W₁.B.support k = W₂.B.support k
  indDecorExt : ∀ {ι} (η : Head W₁.ζ (.inductive ι)) (d : IndBlockDecor W₁.E η),
    W₁.B.indDecor η = some d → W₂.B.indDecor (η.map ext.sigs) = some (d.map ext)

/-- Monotone world step `W₁ ⟶ W₂` within one synthetic context generation: the logical
environment and binding table extend along a prefix arrow `ext : W₁.E.as ⟶ W₂.E.as` preserving
authorized head rules (`K₁.MapsTo ext.sigs K₂`), all earlier resolutions, coordinates, and inductive
decorations, while holding every fixed spelling's support resolution equal on both sides (resolved
or absent); term, metadata, and level arenas extend monotonically; the ambient job parameters and
safety flags `(ps, unsafe_, partial_)` may vary freely. -/
structure WorldCompat (W₁ W₂ : EvalWorld) : Prop where
  envExt : ∃ ext : W₁.E.as ⟶ W₂.E.as, EnvCompat W₁ W₂ ext
  nodesExt : ∀ i nd, W₁.nodes i = some nd → W₂.nodes i = some nd
  metaExt : ∀ i md, W₁.meta i = some md → W₂.meta i = some md
  srcLevelsExt : ∀ i lv, W₁.srcLevels i = some lv → W₂.srcLevels i = some lv

theorem WorldCompat.refl (W : EvalWorld) : WorldCompat W W where
  envExt := ⟨Env.Prefix.refl,
    ⟨fun _ _ h => h,
     rfl,
     fun _ _ h => h,
     fun o rc h => by simpa [Env.Prefix.sigs, roleCoord_map_refl] using h,
     fun _ => rfl,
     fun η d h => by
       change W.B.indDecor η = some (d.map Env.Prefix.refl)
       rw [indBlockDecor_map_refl]
       exact h⟩⟩
  nodesExt := fun _ _ h => h
  metaExt := fun _ _ h => h
  srcLevelsExt := fun _ _ h => h

theorem WorldCompat.trans {W₁ W₂ W₃ : EvalWorld}
    (h₁₂ : WorldCompat W₁ W₂) (h₂₃ : WorldCompat W₂ W₃) : WorldCompat W₁ W₃ where
  envExt := by
    rcases h₁₂.envExt with ⟨e₁₂, hK₁₂, hpre₁₂, hres₁₂, hco₁₂, hsup₁₂, hdec₁₂⟩
    rcases h₂₃.envExt with ⟨e₂₃, hK₂₃, hpre₂₃, hres₂₃, hco₂₃, hsup₂₃, hdec₂₃⟩
    refine ⟨Env.Prefix.trans e₁₂ e₂₃, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro sig η k h
      have h1 := hK₂₃ (η.map e₁₂.sigs) k (hK₁₂ η k h)
      simpa [env_prefix_sigs_trans, head_map_comp] using h1
    · have hassoc : Env.Prefix.trans W₁.pre (Env.Prefix.trans e₁₂ e₂₃) =
          Env.Prefix.trans (Env.Prefix.trans W₁.pre e₁₂) e₂₃ :=
        (Category.assoc W₁.pre e₁₂ e₂₃).symm
      rw [hassoc, hpre₁₂, hpre₂₃]
    · exact fun slot occ h => hres₂₃ slot occ (hres₁₂ slot occ h)
    · intro o rc h
      have h1 := hco₂₃ o (rc.map e₁₂.sigs) (hco₁₂ o rc h)
      simpa [env_prefix_sigs_trans, roleCoord_map_comp] using h1
    · exact fun k => (hsup₁₂ k).trans (hsup₂₃ k)
    · intro ι η d h
      have h1 := hdec₂₃ (η.map e₁₂.sigs) (d.map e₁₂) (hdec₁₂ η d h)
      have hη : (η.map e₁₂.sigs).map e₂₃.sigs = η.map (Env.Prefix.trans e₁₂ e₂₃).sigs := by
        rw [env_prefix_sigs_trans, head_map_comp]
      have hd : HEq ((d.map e₁₂).map e₂₃) (d.map (Env.Prefix.trans e₁₂ e₂₃)) :=
        indBlockDecor_map_comp e₁₂ e₂₃ d
      have hEq :
          ∀ {η₁ η₂ : Head W₃.ζ (.inductive ι)} (he : η₁ = η₂)
            {d₁ : IndBlockDecor W₃.E η₁} {d₂ : IndBlockDecor W₃.E η₂},
            HEq d₁ d₂ → W₃.B.indDecor η₁ = some d₁ → W₃.B.indDecor η₂ = some d₂ := by
        intro η₁ η₂ he d₁ d₂ hde h0
        cases he
        cases eq_of_heq hde
        exact h0
      exact hEq hη hd h1
  nodesExt := fun i nd h => h₂₃.nodesExt i nd (h₁₂.nodesExt i nd h)
  metaExt := fun i md h => h₂₃.metaExt i md (h₁₂.metaExt i md h)
  srcLevelsExt := fun i lv h => h₂₃.srcLevelsExt i lv (h₁₂.srcLevelsExt i lv h)

/-- Same logical world with term, metadata, and source-level arenas taken from `t`. -/
noncomputable def EvalWorld.withArenas (W : EvalWorld) (t : Kernel.term.Terms) : EvalWorld :=
  { W with
    nodes := arenaCell t.scope.nodes
    «meta» := arenaCell t.scope.meta
    srcLevels := arenaCell t.u.levels }

theorem WorldCompat.ofTermsExtends {W : EvalWorld} {t t' : Kernel.term.Terms}
    (hn : ∀ i, arenaCell t.scope.nodes i = W.nodes i)
    (hm : ∀ i, arenaCell t.scope.meta i = W.meta i)
    (hl : ∀ i, arenaCell t.u.levels i = W.srcLevels i)
    (hN : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hM : ArenaExtends t.scope.meta t'.scope.meta)
    (hL : ArenaExtends t.u.levels t'.u.levels) :
    WorldCompat W (W.withArenas t') where
  envExt := by
    rcases (WorldCompat.refl W).envExt with ⟨ext, hK, hpre, hres, hco, hsup, hdec⟩
    exact ⟨ext, ⟨hK, hpre, hres, hco, hsup, hdec⟩⟩
  nodesExt := fun i nd h => hN i nd (by rw [hn]; exact h)
  metaExt := fun i md h => hM i md (by rw [hm]; exact h)
  srcLevelsExt := fun i lv h => hL i lv (by rw [hl]; exact h)

/-- Constant occurrence inside a term DAG `nodes`. -/
inductive ConstIn (nodes : Nat → Option Kernel.expr_ast.Node) : U32 → U32 → Prop where
  | const {e cname us} :
      nodes e.val = some (.Const cname us) → ConstIn nodes e cname
  | appL {e f a c} :
      nodes e.val = some (.App f a) → ConstIn nodes f c → ConstIn nodes e c
  | appR {e f a c} :
      nodes e.val = some (.App f a) → ConstIn nodes a c → ConstIn nodes e c
  | lamDom {e d b c} :
      nodes e.val = some (.Lam d b) → ConstIn nodes d c → ConstIn nodes e c
  | lamBody {e d b c} :
      nodes e.val = some (.Lam d b) → ConstIn nodes b c → ConstIn nodes e c
  | piDom {e d b c} :
      nodes e.val = some (.Pi d b) → ConstIn nodes d c → ConstIn nodes e c
  | piBody {e d b c} :
      nodes e.val = some (.Pi d b) → ConstIn nodes b c → ConstIn nodes e c
  | letTy {e t v b c} :
      nodes e.val = some (.Let t v b) → ConstIn nodes t c → ConstIn nodes e c
  | letVal {e t v b c} :
      nodes e.val = some (.Let t v b) → ConstIn nodes v c → ConstIn nodes e c
  | letBody {e t v b c} :
      nodes e.val = some (.Let t v b) → ConstIn nodes b c → ConstIn nodes e c
  | proj {e owner idx s c} :
      nodes e.val = some (.Proj owner idx s) → ConstIn nodes s c → ConstIn nodes e c

/-- Predecessor closure for a term checked against a batch environment `env`: every constant
referenced by `e` that is present in `env` resolves in the declaring predecessor `W.B` (never
reading a later row of the same batch). Discharged from `declare`'s dependency check. -/
def NoFutureRefs (W : EvalWorld) (env : Kernel.env.Environment) (e : U32) : Prop :=
  ∀ cname, ConstIn W.nodes e cname →
    (∃ d, Kernel.env.Environment.get env cname = Result.ok (core.result.Result.Ok d)) →
    ∃ occ, W.B.resolve cname = some occ

/-- Predecessor-scoped environment soundness: every authorized row in `env` that resolves in
`W.B` (at or before the declaring predecessor) has a closed well-formed source type `d.ty`
under `d.params`, and its `denoteCoord` reading at any matching level list `ls` has that
instantiated type in `W.E` under `W.K`. -/
def EnvDeclSound (W : EvalWorld) (env : Kernel.env.Environment) : Prop :=
  ∀ (n : U32) (d : Kernel.env.Decl) (occ : Occurrence),
    Kernel.env.Environment.get env n = Result.ok (core.result.Result.Ok d) →
    W.B.resolve n = some occ →
    (W.unsafe_ = false → d.unsafe_ = false) →
    (W.unsafe_ = false → d.partial = false) →
    ∃ (rc : RoleCoord (ζ := W.ζ)) (hnd : d.params.val.Nodup)
      (ty₀ : Expr W.ζ d.params.val.length 0) (u : Level d.params.val.length),
      W.B.coord occ = some rc ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels d.params.val hnd .nil (fun _ => none) d.ty ty₀ ∧
      (W.E[.nil] ⊢[W.K] ty₀ : .sort u) ∧
      (∀ (ls : List (Level W.ps.length)) (hlen : ls.length = d.params.val.length),
        let lsFun : Param d.params.val.length → Level W.ps.length := fun i => ls[i.val]'(by omega)
        ∃ t : Expr W.ζ W.ps.length 0,
          denoteCoord W.E W.B rc ls = some t ∧
          (W.E[.nil] ⊢[W.K] t : ty₀{lsFun}))

/-! ### 3. Free Variables, `HasFree`, `ProjFree`, Metadata Exactness, and Support Re-indexing -/

/-- `LooseIn nodes e i` holds when de Bruijn index `i` occurs free in node `e`. -/
inductive LooseIn (nodes : Nat → Option Kernel.expr_ast.Node) : U32 → Nat → Prop where
  | bound {e idx} :
      nodes e.val = some (.Bound idx) → LooseIn nodes e idx.val
  | appL {e f a i} :
      nodes e.val = some (.App f a) → LooseIn nodes f i → LooseIn nodes e i
  | appR {e f a i} :
      nodes e.val = some (.App f a) → LooseIn nodes a i → LooseIn nodes e i
  | lamDom {e d b i} :
      nodes e.val = some (.Lam d b) → LooseIn nodes d i → LooseIn nodes e i
  | lamBody {e d b i} :
      nodes e.val = some (.Lam d b) → LooseIn nodes b (i + 1) → LooseIn nodes e i
  | piDom {e d b i} :
      nodes e.val = some (.Pi d b) → LooseIn nodes d i → LooseIn nodes e i
  | piBody {e d b i} :
      nodes e.val = some (.Pi d b) → LooseIn nodes b (i + 1) → LooseIn nodes e i
  | letTy {e t v b i} :
      nodes e.val = some (.Let t v b) → LooseIn nodes t i → LooseIn nodes e i
  | letVal {e t v b i} :
      nodes e.val = some (.Let t v b) → LooseIn nodes v i → LooseIn nodes e i
  | letBody {e t v b i} :
      nodes e.val = some (.Let t v b) → LooseIn nodes b (i + 1) → LooseIn nodes e i
  | proj {e owner idx s i} :
      nodes e.val = some (.Proj owner idx s) → LooseIn nodes s i → LooseIn nodes e i

/-- Whether any `Node::Free` occurs inside `e`. -/
inductive HasFree (nodes : Nat → Option Kernel.expr_ast.Node) : U32 → Prop where
  | free {e fv} : nodes e.val = some (.Free fv) → HasFree nodes e
  | appL {e f a} : nodes e.val = some (.App f a) → HasFree nodes f → HasFree nodes e
  | appR {e f a} : nodes e.val = some (.App f a) → HasFree nodes a → HasFree nodes e
  | lamDom {e d b} : nodes e.val = some (.Lam d b) → HasFree nodes d → HasFree nodes e
  | lamBody {e d b} : nodes e.val = some (.Lam d b) → HasFree nodes b → HasFree nodes e
  | piDom {e d b} : nodes e.val = some (.Pi d b) → HasFree nodes d → HasFree nodes e
  | piBody {e d b} : nodes e.val = some (.Pi d b) → HasFree nodes b → HasFree nodes e
  | letTy {e t v b} : nodes e.val = some (.Let t v b) → HasFree nodes t → HasFree nodes e
  | letVal {e t v b} : nodes e.val = some (.Let t v b) → HasFree nodes v → HasFree nodes e
  | letBody {e t v b} : nodes e.val = some (.Let t v b) → HasFree nodes b → HasFree nodes e
  | proj {e owner idx s} : nodes e.val = some (.Proj owner idx s) → HasFree nodes s → HasFree nodes e

/-- Whether `e` contains no `Node::Proj` subterms. -/
inductive ProjFree (nodes : Nat → Option Kernel.expr_ast.Node) : U32 → Prop where
  | bound {e i} : nodes e.val = some (.Bound i) → ProjFree nodes e
  | free {e i} : nodes e.val = some (.Free i) → ProjFree nodes e
  | sort {e l} : nodes e.val = some (.«Sort» l) → ProjFree nodes e
  | const {e c us} : nodes e.val = some (.Const c us) → ProjFree nodes e
  | nat {e k} : nodes e.val = some (.Nat k) → ProjFree nodes e
  | str {e s} : nodes e.val = some (.Str s) → ProjFree nodes e
  | app {e f a} : nodes e.val = some (.App f a) → ProjFree nodes f → ProjFree nodes a → ProjFree nodes e
  | lam {e d b} : nodes e.val = some (.Lam d b) → ProjFree nodes d → ProjFree nodes b → ProjFree nodes e
  | pi {e d b} : nodes e.val = some (.Pi d b) → ProjFree nodes d → ProjFree nodes b → ProjFree nodes e
  | letE {e t v b} : nodes e.val = some (.Let t v b) →
      ProjFree nodes t → ProjFree nodes v → ProjFree nodes b → ProjFree nodes e

/-- Variable-only source telescope of length `k` (all entries are `snocVar`, so `letSubst = id`). -/
def varTele {ζ : Sigs} {ℓ : Nat} : (k : Nat) → LocalTele ζ ℓ k k
  | 0 => .nil
  | k + 1 => (varTele k).snocVar (.sort .zero)

/-- Whether a level handle in `levels` mentions no `Univ.Param`. -/
inductive LevelNoParam (levels : Nat → Option Kernel.level_ast.Univ) : U32 → Prop where
  | zero {l} : levels l.val = some .Zero → LevelNoParam levels l
  | succ {l a} : levels l.val = some (.Succ a) → LevelNoParam levels a → LevelNoParam levels l
  | max {l a b} : levels l.val = some (.Max a b) →
      LevelNoParam levels a → LevelNoParam levels b → LevelNoParam levels l
  | imax {l a b} : levels l.val = some (.IMax a b) →
      LevelNoParam levels a → LevelNoParam levels b → LevelNoParam levels l

/-- Whether a term handle in `(nodes, levels)` mentions no `Univ.Param` in any sort or constant
universe argument. -/
inductive NoLevelParam (nodes : Nat → Option Kernel.expr_ast.Node)
    (levels : Nat → Option Kernel.level_ast.Univ) : U32 → Prop where
  | bound {e i} : nodes e.val = some (.Bound i) → NoLevelParam nodes levels e
  | free {e i} : nodes e.val = some (.Free i) → NoLevelParam nodes levels e
  | sort {e l} : nodes e.val = some (.«Sort» l) → LevelNoParam levels l →
      NoLevelParam nodes levels e
  | const {e c us} : nodes e.val = some (.Const c us) →
      (∀ l ∈ UniverseArgs.toList us, LevelNoParam levels l) → NoLevelParam nodes levels e
  | nat {e k} : nodes e.val = some (.Nat k) → NoLevelParam nodes levels e
  | str {e s} : nodes e.val = some (.Str s) → NoLevelParam nodes levels e
  | app {e f a} : nodes e.val = some (.App f a) →
      NoLevelParam nodes levels f → NoLevelParam nodes levels a → NoLevelParam nodes levels e
  | lam {e d b} : nodes e.val = some (.Lam d b) →
      NoLevelParam nodes levels d → NoLevelParam nodes levels b → NoLevelParam nodes levels e
  | pi {e d b} : nodes e.val = some (.Pi d b) →
      NoLevelParam nodes levels d → NoLevelParam nodes levels b → NoLevelParam nodes levels e
  | letE {e t v b} : nodes e.val = some (.Let t v b) →
      NoLevelParam nodes levels t → NoLevelParam nodes levels v → NoLevelParam nodes levels b →
      NoLevelParam nodes levels e
  | proj {e owner idx s} : nodes e.val = some (.Proj owner idx s) →
      NoLevelParam nodes levels s → NoLevelParam nodes levels e

/-- Exact decoded loose-bvar upper bound of `scope_backend.Meta` (`scope_backend.rs:127-129`). -/
def metaLoose (m : Kernel.scope_backend.Meta) : Nat :=
  if m.short_bound = core.num.U16.MAX then m.support_or_bound.val else m.short_bound.val

/-- Exact soundness and short-range mask exactness of stored node metadata (`scope_backend.Meta`)
with respect to `(W.nodes, W.srcLevels)` (`scope_backend.rs:37–135`). Purely physical on arenas
and inductive across every `Storage.node` / `Meta.combine` construction (including depths > 64). -/
structure MetaWF (W : EvalWorld) : Prop where
  looseExact : ∀ (e : U32) m, W.meta e.val = some m →
    ∀ k : Nat, (∀ i, LooseIn W.nodes e i → i < k) ↔ metaLoose m ≤ k
  largeBound : ∀ (e : U32) m, W.meta e.val = some m →
    m.short_bound = core.num.U16.MAX → core.num.U16.MAX.val ≤ m.support_or_bound.val
  keySupportEq : ∀ (e : U32) m, W.meta e.val = some m →
    (m.key_support = .Closed ↔ m.short_bound = 0#u16) ∧
    (m.key_support = .Masked ↔
      m.short_bound ≠ 0#u16 ∧ m.short_bound ≠ core.num.U16.MAX ∧
      m.support_or_bound ≠ ALL_VARIABLES) ∧
    (m.key_support = .Sparse ↔
      m.short_bound ≠ 0#u16 ∧
      (m.short_bound = core.num.U16.MAX ∨ m.support_or_bound = ALL_VARIABLES))
  maskExact : ∀ (e : U32) m, W.meta e.val = some m →
    m.short_bound ≠ core.num.U16.MAX →
    m.support_or_bound ≠ ALL_VARIABLES →
    (∀ i, LooseIn W.nodes e i → i < 64) ∧
    (∀ i, i < 64 → ((m.support_or_bound.val >>> i) % 2 = 1 ↔ LooseIn W.nodes e i))
  freeSound : ∀ (e : U32) m, W.meta e.val = some m →
    m.free = 0#u32 → ¬ HasFree W.nodes e
  noParamSound : ∀ (e : U32) m, W.meta e.val = some m →
    m.polymorphic = false → NoLevelParam W.nodes W.srcLevels e

theorem MetaWF.shortBoundZero {W : EvalWorld} (h : MetaWF W) {e : U32} {m}
    (hm : W.meta e.val = some m) (hz : m.short_bound = 0#u16) : ∀ i, ¬ LooseIn W.nodes e i := by
  intro i hl
  have hle : metaLoose m ≤ 0 := by
    simp only [metaLoose, hz, show (0#u16 : U16) ≠ core.num.U16.MAX by decide, ↓reduceIte]
    exact le_rfl
  have := (h.looseExact e m hm 0).mpr hle i hl
  omega

theorem MetaWF.closedSound {W : EvalWorld} (h : MetaWF W) {e : U32} {m}
    (hm : W.meta e.val = some m) (hc : m.key_support = .Closed) : ∀ i, ¬ LooseIn W.nodes e i :=
  h.shortBoundZero hm ((h.keySupportEq e m hm).1.mp hc)

theorem MetaWF.closedExact {W : EvalWorld} (h : MetaWF W) {e : U32} {m}
    (hm : W.meta e.val = some m) (hcl : ∀ i, ¬ LooseIn W.nodes e i) :
    m.short_bound = 0#u16 ∧ m.key_support = .Closed := by
  have hle : metaLoose m ≤ 0 := (h.looseExact e m hm 0).mp (fun i hi => (hcl i hi).elim)
  have hsb : m.short_bound = 0#u16 := by
    by_cases hmax : m.short_bound = core.num.U16.MAX
    · have hge := h.largeBound e m hm hmax
      simp only [metaLoose, hmax, ↓reduceIte] at hle
      have hpos : 0 < core.num.U16.MAX.val := by decide
      omega
    · simp only [metaLoose, hmax, ↓reduceIte] at hle
      have h0 : (0#u16).val = 0 := rfl
      exact UScalar.eq_of_val_eq (by omega)
  exact ⟨hsb, (h.keySupportEq e m hm).1.mpr hsb⟩

theorem MetaWF.of_arenasEq {W₁ W₂ : EvalWorld} (h : MetaWF W₁)
    (hn : ∀ i, W₂.nodes i = W₁.nodes i)
    (hm : ∀ i, W₂.meta i = W₁.meta i)
    (hl : ∀ i, W₂.srcLevels i = W₁.srcLevels i) : MetaWF W₂ := by
  have hne : W₂.nodes = W₁.nodes := funext hn
  have hme : W₂.meta = W₁.meta := funext hm
  have hle : W₂.srcLevels = W₁.srcLevels := funext hl
  exact {
    looseExact := by rw [hne, hme]; exact h.looseExact
    largeBound := by rw [hme]; exact h.largeBound
    keySupportEq := by rw [hme]; exact h.keySupportEq
    maskExact := by rw [hne, hme]; exact h.maskExact
    freeSound := by rw [hne, hme]; exact h.freeSound
    noParamSound := by rw [hne, hme, hle]; exact h.noParamSound
  }

/-- Telescope-annotation independence for projection-free expressions: when `e` contains no
`Node::Proj`, `ExprDenotes` depends only on the binder count `k`, bridging `varTele k` readings
in `InferFullPost` to source-telescope readings in `ExprDenotes.lam`/`pi` and `TypedRead`. -/
def TeleAnnotIndep (W : EvalWorld) (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (e : U32) : Prop :=
  ProjFree W.nodes e →
  ∀ {k : Nat} (Ξ₁ Ξ₂ : LocalTele W.ζ ps₀.length k k) (φ : U32 → Option (Var k))
    (r : Expr W.ζ ps₀.length k),
    ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ Ξ₁ φ e r ↔
    ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ Ξ₂ φ e r

/-- Support re-indexing for projection-free expressions (`ideas/kernel-refinement.md` §3, Lemma 2):
whenever all free de Bruijn positions of `e` lie below both `k` and `k'`, any `ExprDenotes`
reading at arity `k` re-indexes to one at arity `k'` preserving every loose index in `FV(e)`,
and any two substitutions agreeing on `FV(e)` produce equal instances. -/
def SupportReindexProp (W : EvalWorld) (ps₀ : List U32) (hnd₀ : ps₀.Nodup)
    (e : U32) (k k' : Nat) : Prop :=
  ProjFree W.nodes e →
  (∀ i, LooseIn W.nodes e i → i < k ∧ i < k') →
  ∀ {n : Nat} (σ : Subst W.ζ ps₀.length k n) (σ' : Subst W.ζ ps₀.length k' n),
    (∀ i (hk : i < k) (hk' : i < k'), LooseIn W.nodes e i →
      σ ⟨k - 1 - i, by omega⟩ = σ' ⟨k' - 1 - i, by omega⟩) →
    ∀ (r : Expr W.ζ ps₀.length k),
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e r →
      ∃ r' : Expr W.ζ ps₀.length k',
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k') (fun _ => none) e r' ∧
        r.subst σ = r'.subst σ'

/-! ### 4. Abstract Decoded Environments (All Four Rust `EnvNode` Shapes + Universe Substitution) -/

/-- Accessor for the immutable `Val` payload of slot `v` in `s.vals`. -/
def slotVal (s : Kernel.nbe.Store) (v : U32) : Option Kernel.nbe.Val :=
  (s.vals.val[v.val]?).map (·.val)

/-- Decoded argument handle list of spine `sp` in `s.spines` / `s.spine_args`. -/
def spineArgs (s : Kernel.nbe.Store) (sp : U32) : Option (List U32) :=
  match s.spines.val[sp.val]? with
  | none => none
  | some spNode =>
    let st := spNode.start.val
    let ln := spNode.len.val
    if st + ln ≤ s.spine_args.val.length then
      some ((s.spine_args.val.drop st).take ln)
    else
      none

/-- Apply a list of arguments left-to-right to a head expression. -/
def applySpineExpr {ζ : Sigs} {ℓ n : Nat} (h : Expr ζ ℓ n) (args : List (Expr ζ ℓ n)) :
    Expr ζ ℓ n :=
  args.foldl Expr.app h

/-- Bit test and low-bit popcount for 64-bit sparse-frame presence masks. -/
def bitSet64 (mask : U64) (i : Nat) : Bool :=
  decide (i < 64) && ((mask.val >>> i) % 2 == 1)

def popcountBelow (mask : U64) : Nat → Nat
  | 0 => 0
  | i + 1 => popcountBelow mask i + (if bitSet64 mask i then 1 else 0)

/-- Decoding of a store universe list handle `lsIdx` into a list of `Metalean.Level`s. -/
def ListDenotes (W : EvalWorld) (s : Kernel.nbe.Store) (lsIdx : Kernel.nbe.List)
    (ls : List (Level W.ps.length)) : Prop :=
  ∃ (h : lsIdx.val < s.lists.val.length),
    List.Forall₂ (UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup)
      (s.lists.val[lsIdx.val]'h).val ls

/-- Decoding of an environment's `subst` field into a source parameter list `ps₀` and level
instantiation `ls : Param ps₀.length → Level W.ps.length`:
- `substId = NONE_U32`: ambient `W.ps` with the identity level substitution `Level.param`.
- `substId ≠ NONE_U32`: entry in `s.substs` mapping formal `params` to denoted `levels`. -/
def SubstDenotes (W : EvalWorld) (s : Kernel.nbe.Store) (substId : U32)
    (ps₀ : List U32) (_hnodup₀ : ps₀.Nodup) (ls : Param ps₀.length → Level W.ps.length) : Prop :=
  (substId = NONE_U32 ∧
    ∃ (hp : ps₀ = W.ps),
      ∀ i : Param ps₀.length, ls i = Level.param (i.cast (congrArg List.length hp))) ∨
  (substId ≠ NONE_U32 ∧
    ∃ (h : substId.val < s.substs.val.length) (lvList : List (Level W.ps.length)),
      let sub := s.substs.val[substId.val]'h
      ps₀ = sub.params.val ∧
      ListDenotes W s sub.levels lvList ∧
      ∃ (hlen : lvList.length = ps₀.length),
        ∀ i : Param ps₀.length, ls i = lvList[i.val]'(by omega))

/-- One-slot extension of a decoded environment lookup map. -/
def extendGet (get : Nat → Option U32) (val : U32) : Nat → Option U32
  | 0 => some val
  | j + 1 => get j

/-- Exact decoding of all four disjoint Rust `EnvNode` shapes (`nbe.rs:73–92, 276–295, 1013–1057,
1666–1742, 1931–2060`):
1. `root`: `parent = id`, `len = 0`, `frame_start = NONE_U32`, `base = id`, `presence = 0`;
   every index absent.
2. `cons`: `parent ≠ id`, `frame_start = NONE_U32`, `len = parent.len + 1`, same `subst` as
   `parent`, `base = parent` when `parent` is a frame or empty and `parent.base` otherwise,
   `presence = (parent.presence << 1) | 1` (mod `2^64`, always odd); index `0` is `value`,
   `i + 1` is `parent` at `i`.
3. `dense`: `isDenseFrame frame_start = true` (bit 31 set, `frame_start ≠ NONE_U32`),
   `start = frame_start.val - DENSE_FRAME.val`, `base = id`, `presence = ALL_VARIABLES`; all
   `len` values live contiguously at `frame_values[start .. start + len]` with no recursion.
4. `sparse`: `frame_start ≠ NONE_U32`, `isDenseFrame frame_start = false`, `base = id`,
   `presence` the 64-bit mask of present positions in `[0, 64)` (possibly `0`); for `i < 64`
   with bit `i` set, `frame_values[frame_start + popcountBelow presence i]`; for `i ≥ 64`,
   `width = len - parent.len`, absent below `width` and `parent` at `i - width` otherwise. -/
inductive EnvDenotes (s : Kernel.nbe.Store) :
    U32 → Nat → U32 → (Nat → Option U32) → Prop where
  | root {id : U32} (hi : id.val < s.envs.val.length) :
      (s.envs.val[id.val]'hi).parent = id →
      (s.envs.val[id.val]'hi).len = 0#u32 →
      (s.envs.val[id.val]'hi).frame_start = NONE_U32 →
      (s.envs.val[id.val]'hi).base = id →
      (s.envs.val[id.val]'hi).presence = 0#u64 →
      EnvDenotes s id 0 (s.envs.val[id.val]'hi).subst (fun _ => none)
  | cons {id : U32} {k : Nat} {sub : U32} {getP : Nat → Option U32}
      (hi : id.val < s.envs.val.length)
      (hp : (s.envs.val[id.val]'hi).parent.val < s.envs.val.length) :
      (s.envs.val[id.val]'hi).parent ≠ id →
      (s.envs.val[id.val]'hi).frame_start = NONE_U32 →
      (s.envs.val[id.val]'hi).len.val = k + 1 →
      (s.envs.val[id.val]'hi).subst = sub →
      (s.envs.val[id.val]'hi).base =
        (if (s.envs.val[(s.envs.val[id.val]'hi).parent.val]'hp).frame_start ≠ NONE_U32 ∨
            (s.envs.val[(s.envs.val[id.val]'hi).parent.val]'hp).len = 0#u32
         then (s.envs.val[id.val]'hi).parent
         else (s.envs.val[(s.envs.val[id.val]'hi).parent.val]'hp).base) →
      (s.envs.val[id.val]'hi).presence.val =
        ((s.envs.val[(s.envs.val[id.val]'hi).parent.val]'hp).presence.val * 2 + 1) % 2 ^ 64 →
      EnvDenotes s (s.envs.val[id.val]'hi).parent k sub getP →
      EnvDenotes s id (k + 1) sub (extendGet getP (s.envs.val[id.val]'hi).value)
  | dense {id : U32} (hi : id.val < s.envs.val.length) :
      isDenseFrame (s.envs.val[id.val]'hi).frame_start = true →
      (s.envs.val[id.val]'hi).base = id →
      (s.envs.val[id.val]'hi).presence = ALL_VARIABLES →
      DENSE_FRAME.val ≤ (s.envs.val[id.val]'hi).frame_start.val →
      (hbound : ((s.envs.val[id.val]'hi).frame_start.val - DENSE_FRAME.val) +
        (s.envs.val[id.val]'hi).len.val ≤ s.frame_values.val.length) →
      EnvDenotes s id (s.envs.val[id.val]'hi).len.val (s.envs.val[id.val]'hi).subst
        (fun i =>
          if h : i < (s.envs.val[id.val]'hi).len.val then
            some (s.frame_values.val[((s.envs.val[id.val]'hi).frame_start.val - DENSE_FRAME.val) + i]'(by omega))
          else
            none)
  | sparse {id : U32} {kP : Nat} {subP : U32} {getP : Nat → Option U32}
      (hi : id.val < s.envs.val.length) :
      (s.envs.val[id.val]'hi).frame_start ≠ NONE_U32 →
      isDenseFrame (s.envs.val[id.val]'hi).frame_start = false →
      (s.envs.val[id.val]'hi).base = id →
      (s.envs.val[id.val]'hi).value = UNUSED_V →
      (s.envs.val[id.val]'hi).frame_start.val +
        popcountBelow (s.envs.val[id.val]'hi).presence 64 ≤ s.frame_values.val.length →
      kP ≤ (s.envs.val[id.val]'hi).len.val →
      ((s.envs.val[id.val]'hi).len.val ≤ 64 ∨ subP = (s.envs.val[id.val]'hi).subst) →
      EnvDenotes s (s.envs.val[id.val]'hi).parent kP subP getP →
      EnvDenotes s id (s.envs.val[id.val]'hi).len.val (s.envs.val[id.val]'hi).subst
        (fun i =>
          if i < (s.envs.val[id.val]'hi).len.val then
            if i < 64 then
              if bitSet64 (s.envs.val[id.val]'hi).presence i = true then
                s.frame_values.val[(s.envs.val[id.val]'hi).frame_start.val +
                  popcountBelow (s.envs.val[id.val]'hi).presence i]?
              else
                none
            else
              let width := (s.envs.val[id.val]'hi).len.val - kP
              if i < width then none else getP (i - width)
          else
            none)

/-! #### Concrete `EnvDenotes` examples for all four Rust `EnvNode` shapes -/

section EnvDenotesExamples

private def mkRootNode (id sub : U32) : Kernel.nbe.EnvNode :=
  { parent := id, value := UNUSED_V, len := 0#u32, subst := sub,
    frame_start := NONE_U32, base := id, presence := 0#u64,
    pruned := ROOT_ENV, pruned_before := ROOT_ENV }

private def mkConsNode (parent base val : U32) (len : U32) (sub : U32) (pres : U64) :
    Kernel.nbe.EnvNode :=
  { parent := parent, value := val, len := len, subst := sub,
    frame_start := NONE_U32, base := base, presence := pres,
    pruned := ROOT_ENV, pruned_before := ROOT_ENV }

private def mkDenseNode (id parent val len sub start : U32) : Kernel.nbe.EnvNode :=
  { parent := parent, value := val, len := len, subst := sub,
    frame_start := start ||| DENSE_FRAME, base := id, presence := ALL_VARIABLES,
    pruned := ROOT_ENV, pruned_before := ROOT_ENV }

private def mkSparseNode (id parent len sub start : U32) (mask : U64) : Kernel.nbe.EnvNode :=
  { parent := parent, value := UNUSED_V, len := len, subst := sub,
    frame_start := start, base := id, presence := mask,
    pruned := ROOT_ENV, pruned_before := ROOT_ENV }

/-- Shape 1 (`root`): `Store::init` root node at id 0. -/
example (s : Kernel.nbe.Store)
    (henvs : s.envs.val = mkRootNode 0#u32 NONE_U32 :: []) :
    EnvDenotes s 0#u32 0 NONE_U32 (fun _ => none) := by
  have hi : (0#u32).val < s.envs.val.length := by simp [henvs]
  have h := EnvDenotes.root (s := s) (id := 0#u32) hi
    (by simp [henvs, mkRootNode])
    (by simp [henvs, mkRootNode])
    (by simp [henvs, mkRootNode])
    (by simp [henvs, mkRootNode])
    (by simp [henvs, mkRootNode])
  simpa [henvs, mkRootNode] using h

/-- Shape 2 (`cons`): `extend(ROOT, v)` writes `presence = (0 << 1) | 1 = 1` and `base = ROOT`. -/
example (s : Kernel.nbe.Store) (v : U32)
    (henvs : s.envs.val = mkRootNode 0#u32 NONE_U32 :: mkConsNode 0#u32 0#u32 v 1#u32 NONE_U32 1#u64 :: []) :
    EnvDenotes s 1#u32 1 NONE_U32 (extendGet (fun _ => none) v) := by
  have h0 : EnvDenotes s 0#u32 0 NONE_U32 (fun _ => none) := by
    have hi : (0#u32).val < s.envs.val.length := by simp [henvs]
    simpa [henvs, mkRootNode] using EnvDenotes.root (s := s) (id := 0#u32) hi
      (by simp [henvs, mkRootNode]) (by simp [henvs, mkRootNode])
      (by simp [henvs, mkRootNode]) (by simp [henvs, mkRootNode])
      (by simp [henvs, mkRootNode])
  have hi1 : (1#u32).val < s.envs.val.length := by simp [henvs]
  have hp1 : (s.envs.val[(1#u32).val]'hi1).parent.val < s.envs.val.length := by
    simp [henvs, mkConsNode]
  have hc := EnvDenotes.cons (s := s) (id := 1#u32) (k := 0) (sub := NONE_U32)
    (getP := fun _ => none) hi1 hp1
    (by simp [henvs, mkConsNode])
    (by simp [henvs, mkConsNode])
    (by simp [henvs, mkConsNode])
    (by simp [henvs, mkConsNode])
    (by simp [henvs, mkConsNode, mkRootNode])
    (by simp [henvs, mkConsNode, mkRootNode])
    (by simpa [henvs, mkConsNode] using h0)
  simpa [henvs, mkConsNode] using hc

/-- Shape 3 (`dense`): dense-collapsed frame with `frame_start = 0 | DENSE_FRAME`, `base = self`,
`presence = ALL_VARIABLES`, and flat values in `frame_values`. -/
example (s : Kernel.nbe.Store) (v₀ v₁ : U32)
    (henvs : s.envs.val = mkRootNode 0#u32 NONE_U32 :: mkDenseNode 1#u32 0#u32 v₀ 2#u32 NONE_U32 0#u32 :: [])
    (hvals : s.frame_values.val = v₀ :: v₁ :: []) :
    ∃ get, EnvDenotes s 1#u32 2 NONE_U32 get ∧ get 0 = some v₀ ∧ get 1 = some v₁ ∧ get 2 = none := by
  have hi1 : (1#u32).val < s.envs.val.length := by simp [henvs]
  have hdense := EnvDenotes.dense (s := s) (id := 1#u32) hi1
    (by simp [henvs, mkDenseNode, isDenseFrame, DENSE_FRAME, NONE_U32])
    (by simp [henvs, mkDenseNode])
    (by simp [henvs, mkDenseNode])
    (by simp [henvs, mkDenseNode, DENSE_FRAME])
    (by simp [henvs, mkDenseNode, hvals, DENSE_FRAME])
  simp only [henvs, mkDenseNode] at hdense
  exact ⟨_, hdense,
    by simp [hvals, DENSE_FRAME],
    by simp [hvals, DENSE_FRAME],
    by simp⟩

/-- Shape 4 (`sparse`): chained 2-frame sparse environment (`len = 65`) with index `0` in the top
frame and index `64` resolved by recursing into `parent` (`width = 64`). -/
example (s : Kernel.nbe.Store) (vTop vDeep : U32)
    (henvs : s.envs.val =
      mkRootNode 0#u32 NONE_U32 ::
      mkSparseNode 1#u32 0#u32 1#u32 NONE_U32 0#u32 1#u64 ::
      mkSparseNode 2#u32 1#u32 65#u32 NONE_U32 1#u32 1#u64 :: [])
    (hvals : s.frame_values.val = vDeep :: vTop :: []) :
    ∃ get, EnvDenotes s 2#u32 65 NONE_U32 get ∧
      get 0 = some vTop ∧ get 1 = none ∧ get 64 = some vDeep ∧ get 65 = none := by
  have h0 : EnvDenotes s 0#u32 0 NONE_U32 (fun _ => none) := by
    have hi : (0#u32).val < s.envs.val.length := by simp [henvs]
    simpa [henvs, mkRootNode] using EnvDenotes.root (s := s) (id := 0#u32) hi
      (by simp [henvs, mkRootNode]) (by simp [henvs, mkRootNode])
      (by simp [henvs, mkRootNode]) (by simp [henvs, mkRootNode])
      (by simp [henvs, mkRootNode])
  have hpop1 : popcountBelow 1#u64 64 = 1 := by decide
  have hi1 : (1#u32).val < s.envs.val.length := by simp [henvs]
  have h1 := EnvDenotes.sparse (s := s) (id := 1#u32) (kP := 0) (subP := NONE_U32)
    (getP := fun _ => none) hi1
    (by simp [henvs, mkSparseNode, NONE_U32])
    (by simp [henvs, mkSparseNode, isDenseFrame, DENSE_FRAME, NONE_U32])
    (by simp [henvs, mkSparseNode])
    (by simp [henvs, mkSparseNode])
    (by simp [henvs, mkSparseNode, hvals, hpop1])
    (by simp [henvs, mkSparseNode])
    (Or.inr (by simp [henvs, mkSparseNode]))
    (by simpa [henvs, mkSparseNode] using h0)
  have hi2 : (2#u32).val < s.envs.val.length := by simp [henvs]
  have h2 := EnvDenotes.sparse (s := s) (id := 2#u32) (kP := 1) (subP := NONE_U32) hi2
    (by simp [henvs, mkSparseNode, NONE_U32])
    (by simp [henvs, mkSparseNode, isDenseFrame, DENSE_FRAME, NONE_U32]; decide)
    (by simp [henvs, mkSparseNode])
    (by simp [henvs, mkSparseNode])
    (by simp [henvs, mkSparseNode, hvals, hpop1])
    (by simp [henvs, mkSparseNode])
    (Or.inr (by simp [henvs, mkSparseNode]))
    (by simpa [henvs, mkSparseNode] using h1)
  simp only [henvs, mkSparseNode] at h2
  have hb0 : bitSet64 1#u64 0 = true := by decide
  have hb1 : bitSet64 1#u64 1 = false := by decide
  have hp0 : popcountBelow 1#u64 0 = 0 := rfl
  exact ⟨_, h2,
    by simp [hvals, hb0, hp0],
    by simp [hb1],
    by simp [hvals, hb0, hp0],
    by simp⟩

/-- Shape 4b (polymorphic mask frame): `intern_frame` sets `parent = ROOT` even for a non-`NONE`
universe substitution `sub = 7#u32`; `EnvDenotes` reads `subst` directly from the frame node,
never by walking to `parent = ROOT`. -/
example (s : Kernel.nbe.Store) (v₀ v₂ : U32)
    (henvs : s.envs.val =
      mkRootNode 0#u32 NONE_U32 ::
      mkSparseNode 1#u32 0#u32 3#u32 7#u32 0#u32 5#u64 :: [])
    (hvals : s.frame_values.val = v₀ :: v₂ :: []) :
    ∃ get, EnvDenotes s 1#u32 3 7#u32 get ∧
      get 0 = some v₀ ∧ get 1 = none ∧ get 2 = some v₂ ∧ get 3 = none := by
  have h0 : EnvDenotes s 0#u32 0 NONE_U32 (fun _ => none) := by
    have hi : (0#u32).val < s.envs.val.length := by simp [henvs]
    simpa [henvs, mkRootNode] using EnvDenotes.root (s := s) (id := 0#u32) hi
      (by simp [henvs, mkRootNode]) (by simp [henvs, mkRootNode])
      (by simp [henvs, mkRootNode]) (by simp [henvs, mkRootNode])
      (by simp [henvs, mkRootNode])
  have hpop5 : popcountBelow 5#u64 64 = 2 := by decide
  have hi1 : (1#u32).val < s.envs.val.length := by simp [henvs]
  have h1 := EnvDenotes.sparse (s := s) (id := 1#u32) (kP := 0) (subP := NONE_U32)
    (getP := fun _ => none) hi1
    (by simp [henvs, mkSparseNode, NONE_U32])
    (by simp [henvs, mkSparseNode, isDenseFrame, DENSE_FRAME, NONE_U32])
    (by simp [henvs, mkSparseNode])
    (by simp [henvs, mkSparseNode])
    (by simp [henvs, mkSparseNode, hvals, hpop5])
    (by simp [henvs, mkSparseNode])
    (Or.inl (by simp [henvs, mkSparseNode]))
    (by simpa [henvs, mkSparseNode] using h0)
  simp only [henvs, mkSparseNode] at h1
  have hb0 : bitSet64 5#u64 0 = true := by decide
  have hb1 : bitSet64 5#u64 1 = false := by decide
  have hb2 : bitSet64 5#u64 2 = true := by decide
  have hp0 : popcountBelow 5#u64 0 = 0 := by decide
  have hp2 : popcountBelow 5#u64 2 = 1 := by decide
  exact ⟨_, h1,
    by simp [hvals, hb0, hp0],
    by simp [hb1],
    by simp [hvals, hb2, hp2],
    by simp⟩

end EnvDenotesExamples

/-- `EnvIndex` invariant for `s.extended` (`ideas/kernel-refinement.md:72`): every occupied slot
holds a nonzero `extend`-allocated `EnvId` — a `cons` (`frame_start = NONE_U32`) or `dense`
(`isDenseFrame frame_start = true`) node — excluding all four non-`extend` shapes (`ROOT`,
self-parented `subst_root` nodes, mask frames, and sparse frames, each of which has `value = UNUSED`
and can otherwise match `extend(parent, UNUSED)`), with `len = parent.len + 1`,
`subst = parent.subst`, and decoded environment pointwise equal on `[0, k + 1)` to the one-slot
extension of its parent (including dense collapse). -/
def EnvIndexInv (idx : Kernel.nbe.env_index.EnvIndex) (s : Kernel.nbe.Store) : Prop :=
  ∀ i (hi : i < idx.slots.val.length),
    let word := idx.slots.val[i]'hi
    word.val ≠ 0 →
    let envId : U32 := word &&& idx.id_mask
    ∃ (he : envId.val < s.envs.val.length),
      let nd := s.envs.val[envId.val]'he
      envId ≠ 0#u32 ∧
      nd.parent ≠ envId ∧
      (nd.frame_start = NONE_U32 ∨ isDenseFrame nd.frame_start = true) ∧
      ∃ (hp : nd.parent.val < s.envs.val.length),
        let pnd := s.envs.val[nd.parent.val]'hp
        nd.len.val = pnd.len.val + 1 ∧
        nd.subst = pnd.subst ∧
        ∀ k sub getP, EnvDenotes s nd.parent k sub getP →
          ∃ getE, EnvDenotes s envId (k + 1) sub getE ∧
            ∀ j, j < k + 1 → getE j = extendGet getP nd.value j

/-! ### 5. Partial Rigid-Variable Assignment & Value Representation `RepR` -/

/-- Extend a partial rigid-variable assignment `β : Nat → Option (Var n)` (whose domain lies below
engine binder depth `d`) under a new binder at depth `d`: maps level `d` to the fresh last variable
`Fin.last n`, and weakens every `lvl ≠ d`. A level is not a context position and `d` is not `n`. -/
def extendRigid {n : Nat} (ρ : Nat → Option (Var n)) (d : Nat) : Nat → Option (Var (n + 1)) :=
  fun lvl => if lvl = d then some (Fin.last n) else (ρ lvl).map Fin.castSucc

/-- Restrict a partial rigid-variable assignment to levels strictly below `d` (used on cache hits
at depth `n > m` without strengthening typing; for `n ≤ m` the caller's assignment is used as-is
and nothing is extended). -/
def restrictRigid {n : Nat} (ρ : Nat → Option (Var n)) (d : Nat) : Nat → Option (Var n) :=
  fun lvl => if lvl < d then ρ lvl else none

/-- Domain of `ρ` lies strictly below `d`. -/
def RigidDomBelow {n : Nat} (ρ : Nat → Option (Var n)) (d : Nat) : Prop :=
  ∀ lvl, ρ lvl ≠ none → lvl < d

/- Structural bound: every rigid `Head::Var(lvl, ty)` reachable from value `v` (or environment
`env`) has `lvl.val < d`. Used for frame lemmas and binder-entry weakening. -/
mutual
  inductive ValRigidsBelow (s : Kernel.nbe.Store) (d : Nat) : U32 → Prop where
    | unused {v} : slotVal s v = some .Unused → ValRigidsBelow s d v
    | sort {v l} : slotVal s v = some (.«Sort» l) → ValRigidsBelow s d v
    | nat {v i} : slotVal s v = some (.Nat i) → ValRigidsBelow s d v
    | str {v e} : slotVal s v = some (.Str e) → ValRigidsBelow s d v
    | lam {v dom env body} :
        slotVal s v = some (.Lam dom env body) →
        EnvRigidsBelow s d env →
        ValRigidsBelow s d v
    | pi {v dom env body} :
        slotVal s v = some (.Pi dom env body) →
        EnvRigidsBelow s d env →
        ValRigidsBelow s d v
    | lamType {v dv env body} :
        slotVal s v = some (.LamType dv env body) →
        ValRigidsBelow s d dv →
        EnvRigidsBelow s d env →
        ValRigidsBelow s d v
    | neuVar {v lvl ty sp argVs} :
        slotVal s v = some (.Neutral (.Var lvl ty) sp) →
        lvl.val < d →
        ValRigidsBelow s d ty →
        spineArgs s sp = some argVs →
        (∀ a ∈ argVs, ValRigidsBelow s d a) →
        ValRigidsBelow s d v
    | neuConst {v cname lsIdx cls sp argVs} :
        slotVal s v = some (.Neutral (.Const cname lsIdx cls) sp) →
        spineArgs s sp = some argVs →
        (∀ a ∈ argVs, ValRigidsBelow s d a) →
        ValRigidsBelow s d v
    | neuLocal {v id sp argVs} :
        slotVal s v = some (.Neutral (.Local id) sp) →
        spineArgs s sp = some argVs →
        (∀ a ∈ argVs, ValRigidsBelow s d a) →
        ValRigidsBelow s d v
    | neuProj {v owner idx maj sp argVs} :
        slotVal s v = some (.Neutral (.Proj owner idx maj) sp) →
        ValRigidsBelow s d maj →
        spineArgs s sp = some argVs →
        (∀ a ∈ argVs, ValRigidsBelow s d a) →
        ValRigidsBelow s d v

  inductive EnvRigidsBelow (s : Kernel.nbe.Store) (d : Nat) : U32 → Prop where
    | mk {env k sub get} :
        EnvDenotes s env k sub get →
        (∀ i u, get i = some u → ValRigidsBelow s d u) →
        EnvRigidsBelow s d env
end

/- Representation of stored values (`RepR`) and heads (`HeadRep`) in `W.E[Γ]` under a partial
rigid assignment `ρ : Nat → Option (Var n)`, using `EnvDenotes`, `SubstDenotes`, and
`ExprDenotes`. -/
mutual
  inductive HeadRep (W : EvalWorld) (s : Kernel.nbe.Store) {n : Nat}
      (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n)) :
      Kernel.nbe.Head → Expr W.ζ W.ps.length n → Prop where
    | var {lvl ty x} :
        ρ lvl.val = some x →
        RepR W s Γ ρ ty (Γ.get x) →
        HeadRep W s Γ ρ (.Var lvl ty) (.var x)
    | const {cname lsIdx cls occ rc ls t} :
        W.B.resolve cname = some occ →
        W.B.coord occ = some rc →
        ListDenotes W s lsIdx ls →
        denoteCoord W.E W.B rc ls = some t →
        HeadRep W s Γ ρ (.Const cname lsIdx cls) t.wkClosed

  inductive RepR (W : EvalWorld) (s : Kernel.nbe.Store) {n : Nat}
      (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n)) :
      U32 → Expr W.ζ W.ps.length n → Prop where
    | sort {v l u} :
        slotVal s v = some (.«Sort» l) →
        UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup l u →
        RepR W s Γ ρ v (.sort u)
    | neutral {v h sp argVs h' argEs} :
        slotVal s v = some (.Neutral h sp) →
        HeadRep W s Γ ρ h h' →
        spineArgs s sp = some argVs →
        (hlen : argVs.length = argEs.length) →
        (∀ (i : Nat) (hi : i < argVs.length),
          RepR W s Γ ρ (argVs[i]'hi) (argEs[i]'(hlen ▸ hi))) →
        RepR W s Γ ρ v (applySpineExpr h' argEs)
    | lam {v dom env body ps₀ hnd₀ k sub get ls σ d b} (vals : Fin k → U32) :
        slotVal s v = some (.Lam dom env body) →
        EnvDenotes s env k sub get →
        SubstDenotes W s sub ps₀ hnd₀ ls →
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) dom d →
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele (k + 1)) (fun _ => none) body b →
        (∀ i (hi : i < k), (LooseIn W.nodes dom i ∨ LooseIn W.nodes body (i + 1)) →
          get i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), (LooseIn W.nodes dom i ∨ LooseIn W.nodes body (i + 1)) →
          RepR W s Γ ρ (vals ⟨i, hi⟩) (σ ⟨k - 1 - i, by omega⟩)) →
        RepR W s Γ ρ v (.lam ((d{ls}).subst σ) ((b{ls}).subst σ.lift))
    | pi {v dom env body ps₀ hnd₀ k sub get ls σ d b} (vals : Fin k → U32) :
        slotVal s v = some (.Pi dom env body) →
        EnvDenotes s env k sub get →
        SubstDenotes W s sub ps₀ hnd₀ ls →
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) dom d →
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele (k + 1)) (fun _ => none) body b →
        (∀ i (hi : i < k), (LooseIn W.nodes dom i ∨ LooseIn W.nodes body (i + 1)) →
          get i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), (LooseIn W.nodes dom i ∨ LooseIn W.nodes body (i + 1)) →
          RepR W s Γ ρ (vals ⟨i, hi⟩) (σ ⟨k - 1 - i, by omega⟩)) →
        RepR W s Γ ρ v (.forallE ((d{ls}).subst σ) ((b{ls}).subst σ.lift))
    | lamType {v dv env body ps₀ hnd₀ k sub get ls} {σ : Subst W.ζ W.ps.length k n} {D b B}
        (vals : Fin k → U32) :
        slotVal s v = some (.LamType dv env body) →
        RepR W s Γ ρ dv D →
        EnvDenotes s env k sub get →
        SubstDenotes W s sub ps₀ hnd₀ ls →
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele (k + 1)) (fun _ => none) body b →
        (∀ i (hi : i < k), LooseIn W.nodes body (i + 1) →
          get i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), LooseIn W.nodes body (i + 1) →
          RepR W s Γ ρ (vals ⟨i, hi⟩) (σ ⟨k - 1 - i, by omega⟩)) →
        (W.E[Γ.snoc D] ⊢[W.K] (b{ls}).subst σ.lift : B) →
        RepR W s Γ ρ v (.forallE D B)
end

/-- Support-relative environment completion: `env` decodes to `(k, sub, get)` with level
substitution `(ps₀, ls)`, and every de Bruijn position in `support` is present in `get` and
represented by the corresponding slot of `σ`. -/
def EnvRepOn (W : EvalWorld) (s : Kernel.nbe.Store) {n : Nat}
    (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n))
    (env : U32) (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
    (ls : Param ps₀.length → Level W.ps.length) (σ : Subst W.ζ W.ps.length k n)
    (support : Nat → Prop) : Prop :=
  ∃ sub get,
    EnvDenotes s env k sub get ∧
    SubstDenotes W s sub ps₀ hnd₀ ls ∧
    ∀ i (hi : i < k), support i →
      ∃ u, get i = some u ∧ RepR W s Γ ρ u (σ ⟨k - 1 - i, by omega⟩)

/-- Every variable in `support` mapped by `σ` is well typed in `W.E[Γ]` under `W.K`. -/
def EnvTypedOn (W : EvalWorld) {n k : Nat} (Γ : Ctx W.ζ W.ps.length 0 n)
    (σ : Subst W.ζ W.ps.length k n) (support : Nat → Prop) : Prop :=
  ∀ i (hi : i < k), support i →
    ∃ T : Expr W.ζ W.ps.length n, W.E[Γ] ⊢[W.K] σ ⟨k - 1 - i, by omega⟩ : T

/-- Representation of a `Kernel.nbe.Ty` (`Ty.Value` or delayed `Ty.Term`). -/
def TyRep (W : EvalWorld) (s : Kernel.nbe.Store) {n : Nat}
    (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n))
    (t : Kernel.nbe.Ty) (T : Expr W.ζ W.ps.length n) : Prop :=
  match t with
  | .Value v => RepR W s Γ ρ v T
  | .Term env e =>
    ∃ (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
      (ls : Param ps₀.length → Level W.ps.length) (σ : Subst W.ζ W.ps.length k n)
      (e' : Expr W.ζ ps₀.length k),
      EnvRepOn W s Γ ρ env ps₀ hnd₀ k ls σ (LooseIn W.nodes e) ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' ∧
      T = (e'{ls}).subst σ

/-- Representation of a `Kernel.nbe.Pi` (`Pi.Term`, `Pi.Closure`, or `Pi.Value`). -/
def PiRep (W : EvalWorld) (s : Kernel.nbe.Store) {n : Nat}
    (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n))
    (pi : Kernel.nbe.Pi) (D : Expr W.ζ W.ps.length n) (B : Expr W.ζ W.ps.length (n + 1)) : Prop :=
  match pi with
  | .Term env d b =>
    ∃ (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
      (ls : Param ps₀.length → Level W.ps.length) (σ : Subst W.ζ W.ps.length k n)
      (d' : Expr W.ζ ps₀.length k) (b' : Expr W.ζ ps₀.length (k + 1)),
      EnvRepOn W s Γ ρ env ps₀ hnd₀ k ls σ (fun i => LooseIn W.nodes d i ∨ LooseIn W.nodes b (i + 1)) ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) d d' ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele (k + 1)) (fun _ => none) b b' ∧
      D = (d'{ls}).subst σ ∧ B = (b'{ls}).subst σ.lift
  | .Closure p env b =>
    RepR W s Γ ρ p (.forallE D B) ∧
    ∃ dom, slotVal s p = some (.Pi dom env b)
  | .Value p =>
    RepR W s Γ ρ p (.forallE D B)

/-! ### 6. Store Extension and Structural Store Invariant (`StoreCore`) -/

/-- Monotone extension of the immutable store structures (`u.levels`, `vals.val`, `envs`
structural fields, `frame_values`, `spines`, `spine_args`, `lists`, `substs`).
Mutable cache slots (`whnf_or_domain`, `red`, `pruned`, `pruned_before`, tables) may change. -/
structure StoreExtends (s s' : Kernel.nbe.Store) : Prop where
  uLevelsExt : ArenaExtends s.u.levels s'.u.levels
  valsLen : s.vals.val.length ≤ s'.vals.val.length
  valsSame : ∀ i (hi : i < s.vals.val.length),
    (s'.vals.val[i]'(by omega)).val = (s.vals.val[i]'hi).val
  envsLen : s.envs.val.length ≤ s'.envs.val.length
  envsSame : ∀ i (hi : i < s.envs.val.length),
    let n₀ := s.envs.val[i]'hi
    let n₁ := s'.envs.val[i]'(by omega)
    n₁.parent = n₀.parent ∧ n₁.value = n₀.value ∧ n₁.len = n₀.len ∧
    n₁.subst = n₀.subst ∧ n₁.frame_start = n₀.frame_start ∧
    n₁.base = n₀.base ∧ n₁.presence = n₀.presence
  frameValsLen : s.frame_values.val.length ≤ s'.frame_values.val.length
  frameValsSame : ∀ i (hi : i < s.frame_values.val.length),
    s'.frame_values.val[i]'(by omega) = s.frame_values.val[i]'hi
  spinesLen : s.spines.val.length ≤ s'.spines.val.length
  spinesSame : ∀ i (hi : i < s.spines.val.length),
    s'.spines.val[i]'(by omega) = s.spines.val[i]'hi
  spineArgsLen : s.spine_args.val.length ≤ s'.spine_args.val.length
  spineArgsSame : ∀ i (hi : i < s.spine_args.val.length),
    s'.spine_args.val[i]'(by omega) = s.spine_args.val[i]'hi
  listsLen : s.lists.val.length ≤ s'.lists.val.length
  listsSame : ∀ i (hi : i < s.lists.val.length),
    s'.lists.val[i]'(by omega) = s.lists.val[i]'hi
  substsLen : s.substs.val.length ≤ s'.substs.val.length
  substsSame : ∀ i (hi : i < s.substs.val.length),
    s'.substs.val[i]'(by omega) = s.substs.val[i]'hi

theorem StoreExtends.refl (s : Kernel.nbe.Store) : StoreExtends s s where
  uLevelsExt := fun _ _ h => h
  valsLen := Nat.le_refl _
  valsSame := fun _ _ => rfl
  envsLen := Nat.le_refl _
  envsSame := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  frameValsLen := Nat.le_refl _
  frameValsSame := fun _ _ => rfl
  spinesLen := Nat.le_refl _
  spinesSame := fun _ _ => rfl
  spineArgsLen := Nat.le_refl _
  spineArgsSame := fun _ _ => rfl
  listsLen := Nat.le_refl _
  listsSame := fun _ _ => rfl
  substsLen := Nat.le_refl _
  substsSame := fun _ _ => rfl

theorem StoreExtends.trans {s₁ s₂ s₃ : Kernel.nbe.Store}
    (h₁₂ : StoreExtends s₁ s₂) (h₂₃ : StoreExtends s₂ s₃) : StoreExtends s₁ s₃ where
  uLevelsExt := fun i lv h => h₂₃.uLevelsExt i lv (h₁₂.uLevelsExt i lv h)
  valsLen := Nat.le_trans h₁₂.valsLen h₂₃.valsLen
  valsSame := fun i hi => by
    rw [h₂₃.valsSame i (by have := h₁₂.valsLen; omega), h₁₂.valsSame i hi]
  envsLen := Nat.le_trans h₁₂.envsLen h₂₃.envsLen
  envsSame := fun i hi => by
    have h1 := h₁₂.envsSame i hi
    have h2 := h₂₃.envsSame i (by have := h₁₂.envsLen; omega)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
      h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
      h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩
  frameValsLen := Nat.le_trans h₁₂.frameValsLen h₂₃.frameValsLen
  frameValsSame := fun i hi => by
    rw [h₂₃.frameValsSame i (by have := h₁₂.frameValsLen; omega), h₁₂.frameValsSame i hi]
  spinesLen := Nat.le_trans h₁₂.spinesLen h₂₃.spinesLen
  spinesSame := fun i hi => by
    rw [h₂₃.spinesSame i (by have := h₁₂.spinesLen; omega), h₁₂.spinesSame i hi]
  spineArgsLen := Nat.le_trans h₁₂.spineArgsLen h₂₃.spineArgsLen
  spineArgsSame := fun i hi => by
    rw [h₂₃.spineArgsSame i (by have := h₁₂.spineArgsLen; omega), h₁₂.spineArgsSame i hi]
  listsLen := Nat.le_trans h₁₂.listsLen h₂₃.listsLen
  listsSame := fun i hi => by
    rw [h₂₃.listsSame i (by have := h₁₂.listsLen; omega), h₁₂.listsSame i hi]
  substsLen := Nat.le_trans h₁₂.substsLen h₂₃.substsLen
  substsSame := fun i hi => by
    rw [h₂₃.substsSame i (by have := h₁₂.substsLen; omega), h₁₂.substsSame i hi]

/-- Acyclicity, allocation-order well-foundedness, and handle range bounds of store values,
environments, frames, and spines. -/
def StoreAcyclicWF (s : Kernel.nbe.Store) : Prop :=
  (∀ i (hi : i < s.vals.val.length),
    match (s.vals.val[i]'hi).val with
    | .Neutral (.Var _ ty) sp => ty.val < i ∧ sp.val < s.spines.val.length
    | .Neutral (.Proj _ _ maj) sp => maj.val < i ∧ sp.val < s.spines.val.length
    | .Neutral (.Const _ lsIdx _) sp => lsIdx.val < s.lists.val.length ∧ sp.val < s.spines.val.length
    | .Neutral (.Local id) sp => id.val < s.locals.val.length ∧ sp.val < s.spines.val.length
    | .Lam _ env _ | .Pi _ env _ =>
      env.val < s.envs.val.length ∧
      (∀ k sub get, EnvDenotes s env k sub get → ∀ j u, get j = some u → u.val < i)
    | .LamType dv env _ =>
      dv.val < i ∧ env.val < s.envs.val.length ∧
      (∀ k sub get, EnvDenotes s env k sub get → ∀ j u, get j = some u → u.val < i)
    | .«Sort» l => l.val < arenaLen s.u.levels
    | .Nat idx => idx.val < s.nats.val.length
    | .Str _ | .Unused => True) ∧
  (∀ e : U32, e.val < s.envs.val.length → ∃ k sub get, EnvDenotes s e k sub get) ∧
  (∀ i (hi : i < s.envs.val.length), (s.envs.val[i]'hi).value.val < s.vals.val.length) ∧
  (∀ i (hi : i < s.frame_values.val.length), (s.frame_values.val[i]'hi).val < s.vals.val.length) ∧
  (∀ i (hi : i < s.spine_args.val.length), (s.spine_args.val[i]'hi).val < s.vals.val.length)

/-- Scope-stamp table invariant (`nbe.rs:1371–1389`): nonzero stamps `< ANY_SCOPE`, injective on
`(params, unsafe_, partial)`, and `last_scope` agrees with `scopes` when nonzero. -/
def ScopeMatches (s : Kernel.nbe.Store) (stamp : U32)
    (ps : List U32) (unsafe_ partial_ : Bool) : Prop :=
  ∃ pv : alloc.vec.Vec U32, pv.val = ps ∧ ((pv, unsafe_, partial_), stamp) ∈ s.scopes.contents.entries

def ScopesInv (s : Kernel.nbe.Store) : Prop :=
  (∀ k stamp, (k, stamp) ∈ s.scopes.contents.entries →
    stamp ≠ 0#u32 ∧ stamp ≠ ANY_SCOPE ∧ stamp.val ≤ s.scopes.contents.entries.length) ∧
  (∀ k₁ k₂ stamp, (k₁, stamp) ∈ s.scopes.contents.entries → (k₂, stamp) ∈ s.scopes.contents.entries →
    k₁.1.val = k₂.1.val ∧ k₁.2.1 = k₂.2.1 ∧ k₁.2.2 = k₂.2.2) ∧
  (s.last_scope.2.2.2 ≠ 0#u32 →
    ((s.last_scope.1, s.last_scope.2.1, s.last_scope.2.2.1), s.last_scope.2.2.2) ∈ s.scopes.contents.entries)

/-- Non-circular structural store invariant (`StoreCore`): bounds, sentinels, `LevelArenaWF`,
`StoreAcyclicWF`, `EnvIndexInv`, `LossyWF`, `ScopesInv`, and pure structural interning tables
(`sorts`, `vars`, `imported`, `prop_val`, `subst_ids`). Note on `srcZeroLevel`: slot 0 of the
source level arena is `Univ::Zero` for `Input::new` (`Terms::default` / `Universes::default`),
and is NOT a snapshot-load invariant (`flat.rs:188` checks only non-emptiness; for a loaded image
it rests on the writer or root byte premise). -/
structure StoreCore (W : EvalWorld) (s : Kernel.nbe.Store) : Prop where
  uLevelsWF : LevelArenaWF s.u.levels
  srcZeroLevel : W.srcLevels 0 = some .Zero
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
    ∀ (W' : EvalWorld), WorldCompat W W' →
      ∀ (ps' : List U32) (hnd' : ps'.Nodup) (r : RawLevel ps'.length),
        RawUnivDenotes W'.srcLevels ps' hnd' srcL r ↔
        RawUnivDenotes (arenaCell s.u.levels) ps' hnd' dstL r
  propValInv : s.prop_val ≠ UNUSED_V → slotVal s s.prop_val = some (.«Sort» 0#u32)
  substIdsInv : TableInv s.subst_ids fun _ lsIdx subIdx =>
    subIdx.val < s.substs.val.length ∧
    ∃ (h : subIdx.val < s.substs.val.length),
      let sub := s.substs.val[subIdx.val]'h
      sub.levels = lsIdx ∧ sub.root.val < s.envs.val.length

/-- Structural store invariant transport across a monotone world step `WorldCompat W₁ W₂`. -/
theorem StoreCore.monoWorld {W₁ W₂ : EvalWorld} {s : Kernel.nbe.Store}
    (hc : StoreCore W₁ s) (hW : WorldCompat W₁ W₂) : StoreCore W₂ s where
  uLevelsWF := hc.uLevelsWF
  srcZeroLevel := hW.srcLevelsExt 0 .Zero hc.srcZeroLevel
  valsNonEmpty := hc.valsNonEmpty
  envsNonEmpty := hc.envsNonEmpty
  listsNonEmpty := hc.listsNonEmpty
  spinesNonEmpty := hc.spinesNonEmpty
  acyclic := hc.acyclic
  envIndexInv := hc.envIndexInv
  instsWF := hc.instsWF
  scopesInv := hc.scopesInv
  sortsInv := hc.sortsInv
  varsInv := hc.varsInv
  importedInv := fun i hi hne =>
    let ⟨hdst, hsem⟩ := hc.importedInv i hi hne
    ⟨hdst, fun W' hW' => hsem W' (hW.trans hW')⟩
  propValInv := hc.propValInv
  substIdsInv := hc.substIdsInv

/-! ### 7. Shared Operation Postconditions -/

/-- Lemma 1 (`StrongConvPost`): separately typed readings of two live values in any compatible
later world and store (`WorldCompat`, `StoreExtends`, `StoreCore`) and any context `(Γ, ρ)` are
definitionally equal at the left type. -/
def StrongConvPost (W : EvalWorld) (s : Kernel.nbe.Store) (x y : U32) : Prop :=
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (e₁ e₂ T₁ T₂ : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ x e₁ → RepR W' s' Γ ρ y e₂ →
      (W'.E[Γ] ⊢[W'.K] e₁ : T₁) → (W'.E[Γ] ⊢[W'.K] e₂ : T₂) →
      (W'.E[Γ] ⊢[W'.K] e₁ ≡ e₂ : T₁)

/-- `EvalPost`: conditional typed equality of evaluated value `v` for `(env, e)` at every
compatible future `(W', s')` and context `(Γ, ρ)`, plus rigid reachability preservation. -/
def EvalPost (W : EvalWorld) (s : Kernel.nbe.Store) (env e v : U32) : Prop :=
  v.val < s.vals.val.length ∧
  (∀ s' d, StoreExtends s s' → EnvRigidsBelow s' d env → ValRigidsBelow s' d v) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
      (ls : Param ps₀.length → Level W'.ps.length) (σ : Subst W'.ζ W'.ps.length k n)
      (e' : Expr W'.ζ ps₀.length k),
      CtxWFR W'.E W'.K Γ →
      ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' →
      EnvRepOn W' s' Γ ρ env ps₀ hnd₀ k ls σ (LooseIn W'.nodes e) →
      ∃ r : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ v r ∧
        ∀ T, (W'.E[Γ] ⊢[W'.K] (e'{ls}).subst σ : T) →
          (W'.E[Γ] ⊢[W'.K] (e'{ls}).subst σ ≡ r : T)

/-- `WhnfPost`: conditional typed equality of weak-head-reduced value `w` for `v` at every
supplied typing, plus rigid reachability preservation. -/
def WhnfPost (W : EvalWorld) (s : Kernel.nbe.Store) (v w : U32) : Prop :=
  w.val < s.vals.val.length ∧
  (∀ s' d, StoreExtends s s' → ValRigidsBelow s' d v → ValRigidsBelow s' d w) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (e : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ v e →
      (∃ T, W'.E[Γ] ⊢[W'.K] e : T) →
      ∃ r : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ w r ∧
        ∀ T, (W'.E[Γ] ⊢[W'.K] e : T) → (W'.E[Γ] ⊢[W'.K] e ≡ r : T)

/-- `DomainPost`: for a binder value `v` (`Lam`, `Pi`, `LamType`), `dv` represents a domain
typed-equal to the domain of any reading of `v`. -/
def DomainPost (W : EvalWorld) (s : Kernel.nbe.Store) (v dv : U32) : Prop :=
  dv.val < s.vals.val.length ∧
  (∀ s' d, StoreExtends s s' → ValRigidsBelow s' d v → ValRigidsBelow s' d dv) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (D : Expr W'.ζ W'.ps.length n) (B : Expr W'.ζ W'.ps.length (n + 1)),
      CtxWFR W'.E W'.K Γ →
      (RepR W' s' Γ ρ v (.forallE D B) ∨ RepR W' s' Γ ρ v (.lam D B)) →
      ∃ D' : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ dv D' ∧
        ∀ u, (W'.E[Γ] ⊢[W'.K] D : .sort u) → (W'.E[Γ] ⊢[W'.K] D ≡ D' : .sort u)

/-- `InstPost`: instantiating a Π/LamType value `p` with argument `a` yields `res` typed-equal to
the substituted codomain `B.subst (Subst.id.extend a')` (allowing `a = UNUSED_V` when the codomain
is syntactically independent of the bound variable or `p` is a `LamType` whose body does not
mention bound variable 0). -/
def InstPost (W : EvalWorld) (s : Kernel.nbe.Store) (p a res : U32) : Prop :=
  res.val < s.vals.val.length ∧
  (∀ s' d, StoreExtends s s' → ValRigidsBelow s' d p → ValRigidsBelow s' d a → ValRigidsBelow s' d res) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (D a' : Expr W'.ζ W'.ps.length n) (B : Expr W'.ζ W'.ps.length (n + 1))
      (u : Level W'.ps.length),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ p (.forallE D B) →
      (W'.E[Γ] ⊢[W'.K] .forallE D B : .sort u) →
      (W'.E[Γ] ⊢[W'.K] a' : D) →
      (RepR W' s' Γ ρ a a' ∨
        (a = UNUSED_V ∧
          ((∀ b₁ b₂ : Expr W'.ζ W'.ps.length n,
            B.subst (Subst.id.extend b₁) = B.subst (Subst.id.extend b₂)) ∨
           ∃ dv env body, slotVal s' p = some (.LamType dv env body) ∧
             ¬ LooseIn W'.nodes body 0))) →
      ∃ R : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ res R ∧
        ∀ u', (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') : .sort u') →
          (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') ≡ R : .sort u')

/-- `InferValPost` (`value_type` / `head_type`): conditional value type inference. -/
def InferValPost (W : EvalWorld) (s : Kernel.nbe.Store) (v vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧
  (∀ s' d, StoreExtends s s' → ValRigidsBelow s' d v → ValRigidsBelow s' d vt) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (e T : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ v e →
      (W'.E[Γ] ⊢[W'.K] e : T) →
      ∃ T' : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ vt T' ∧ (W'.E[Γ] ⊢[W'.K] e : T')

/-- `InferOnlyPost`: conditional source inference (`check = false`, or stamp `0` in `s.infer`). -/
def InferOnlyPost (W : EvalWorld) (s : Kernel.nbe.Store) (env e vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧
  (∀ s' d, StoreExtends s s' → EnvRigidsBelow s' d env → ValRigidsBelow s' d vt) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
      (ls : Param ps₀.length → Level W'.ps.length) (σ : Subst W'.ζ W'.ps.length k n)
      (e' : Expr W'.ζ ps₀.length k) (T : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' →
      EnvRepOn W' s' Γ ρ env ps₀ hnd₀ k ls σ (LooseIn W'.nodes e) →
      (W'.E[Γ] ⊢[W'.K] (e'{ls}).subst σ : T) →
      ∃ T' : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ vt T' ∧ (W'.E[Γ] ⊢[W'.K] (e'{ls}).subst σ : T')

/-- `InferFullPost`: full source inference (`check = true`, or matching scope stamp / `ANY_SCOPE`
in `s.infer`). Constructs `e'` with `ExprDenotes`, a typing `e'.subst σ : T'`, representation
`RepR ... vt T'`, and alternate-reading agreement. -/
def InferFullPost (W : EvalWorld) (s : Kernel.nbe.Store) (env e vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧
  (∀ s' d, StoreExtends s s' → EnvRigidsBelow s' d env → ValRigidsBelow s' d vt) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' →
    W'.ps = W.ps → W'.unsafe_ = W.unsafe_ → W'.partial_ = W.partial_ →
    StoreExtends s s' → StoreCore W' s' →
    ∀ {n k : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (σ : Subst W'.ζ W'.ps.length k n),
      CtxWFR W'.E W'.K Γ →
      EnvRepOn W' s' Γ ρ env W'.ps W'.hnodup k Level.param σ (LooseIn W'.nodes e) →
      EnvTypedOn W' Γ σ (LooseIn W'.nodes e) →
      ∃ (e' : Expr W'.ζ W'.ps.length k) (T' : Expr W'.ζ W'.ps.length n),
        ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
          (varTele k) (fun _ => none) e e' ∧
        RepR W' s' Γ ρ vt T' ∧
        (W'.E[Γ] ⊢[W'.K] e'.subst σ : T') ∧
        (∀ e₂ : Expr W'.ζ W'.ps.length k,
          ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
            (varTele k) (fun _ => none) e e₂ →
          (W'.E[Γ] ⊢[W'.K] e'.subst σ ≡ e₂.subst σ : T'))

/-- Level-list agreement for `s.const_infer` entries: links the cache key's substitution word
`subKey` and the stored level-list handle `lsIdx` to the source `Node::Const` level arguments `us`. -/
def ConstLevelListMatches (W : EvalWorld) (s : Kernel.nbe.Store)
    (subKey lsIdx : U32) (us : Option (alloc.vec.Vec U32)) : Prop :=
  (UniverseArgs.toList us = [] → subKey = NONE_U32 ∧ lsIdx = 0#u32) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (ls₀ : Param ps₀.length → Level W'.ps.length),
      SubstDenotes W' s' subKey ps₀ hnd₀ ls₀ →
      (∀ rawUs,
        List.Forall₂ (UnivDenotes W'.srcLevels ps₀ hnd₀) (UniverseArgs.toList us) rawUs →
        ListDenotes W' s' lsIdx (rawUs.map (Level.inst ls₀))) ∧
      (subKey = NONE_U32 →
        ∀ ls', ListDenotes W' s' lsIdx ls' →
          List.Forall₂ (UnivDenotes W'.srcLevels W'.ps W'.hnodup) (UniverseArgs.toList us) ls')

/-- `ConstCheckPost` (`check_constant`): constant `cname` at store level list `lsIdx` is
authorized in `W`, has matching universe arity, and every level in `lsIdx` denotes under `W.ps`. -/
def ConstCheckPost (W : EvalWorld) (s : Kernel.nbe.Store) (cname : U32)
    (lsIdx : Kernel.nbe.List) : Prop :=
  ∃ (occ : Occurrence) (rc : RoleCoord (ζ := W.ζ)) (ls : List (Level W.ps.length))
    (t : Expr W.ζ W.ps.length 0),
    W.B.resolve cname = some occ ∧
    W.B.coord occ = some rc ∧
    ListDenotes W s lsIdx ls ∧
    denoteCoord W.E W.B rc ls = some t

/-- `ConstTypePost` (`const_type` / `s.const_types`): `vt` represents a type of `denoteCoord`
at `(cname, lsIdx)` in every compatible future world/store and context `(Γ, ρ)`, with no rigids. -/
def ConstTypePost (W : EvalWorld) (s : Kernel.nbe.Store) (cname : U32)
    (lsIdx : Kernel.nbe.List) (vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧
  (∀ s', StoreExtends s s' → ValRigidsBelow s' 0 vt) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (occ : Occurrence) (rc : RoleCoord (ζ := W'.ζ))
      (ls : List (Level W'.ps.length)) (t : Expr W'.ζ W'.ps.length 0),
      CtxWFR W'.E W'.K Γ →
      W'.B.resolve cname = some occ →
      W'.B.coord occ = some rc →
      ListDenotes W' s' lsIdx ls →
      denoteCoord W'.E W'.B rc ls = some t →
      ∃ T' : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ vt T' ∧ (W'.E[Γ] ⊢[W'.K] t.wkClosed : T')

/-- `SortLevelPost` (`sort_level` / `source_sort_level` / `value_sort_level`): `l` is a live store
level whose denotation `u` is typed-equal as `.sort u` to any typed reading of `v`. -/
def SortLevelPost (W : EvalWorld) (s : Kernel.nbe.Store) (v l : U32) : Prop :=
  l.val < arenaLen s.u.levels ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (T S : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ v T →
      (W'.E[Γ] ⊢[W'.K] T : S) →
      ∃ u : Level W'.ps.length,
        UnivDenotes (arenaCell s'.u.levels) W'.ps W'.hnodup l u ∧
        (W'.E[Γ] ⊢[W'.K] T ≡ .sort u : S)

/-- `TypeLevelPost` (`type_level`): `l` is a live store level denoting a universe `u` at which
every typed reading `T` of `ty` has type `.sort u`. -/
def TypeLevelPost (W : EvalWorld) (s : Kernel.nbe.Store) (ty l : U32) : Prop :=
  l.val < arenaLen s.u.levels ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (T S : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ ty T →
      (W'.E[Γ] ⊢[W'.K] T : S) →
      ∃ u : Level W'.ps.length,
        UnivDenotes (arenaCell s'.u.levels) W'.ps W'.hnodup l u ∧
        (W'.E[Γ] ⊢[W'.K] T : .sort u)

/-- `PropTypePost` (`is_prop_type` / `s.props`): every typed reading `T` of `ty` is a
proposition (`T : .sort .zero`). -/
def PropTypePost (W : EvalWorld) (s : Kernel.nbe.Store) (ty : U32) : Prop :=
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (T S : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ ty T →
      (W'.E[Γ] ⊢[W'.K] T : S) →
      (W'.E[Γ] ⊢[W'.K] T : .sort .zero)

end Probe
