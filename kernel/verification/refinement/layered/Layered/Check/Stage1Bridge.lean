import Layered.Check.Strengthen
import Layered.Nbe.Sound.DerivesSound
import Metalean.Builtin.Blocks
import Metalean.SetSemantics.Environment.Inductive.Constructor

/-!
# Stage-1 Operational Bridges for Inductive Admission (`B2-2`, `B3-Opt1`, and `Nat`/`Bool`)

Bridges physical Stage-1 `Derives` trees (where newly declared inductive formers `S_new` are
temporarily installed as `.Axiom` during `generate_inner` or as `.Inductive` with undeclared
constructors during `generate_nested`) to `rekindWorld` (`Kind::Axiom` for `famAxEnv`) and to the
predecessor world `(W₀, Δ₀)`:

1. **B2-2 (`derives_rekind_stage1` and `derives_rekind_sound`):** `rekindWorld S_new W` re-kinds
   every `n ∈ S_new` to `.Axiom`, and `retagVal S_new` erases ONLY
   `.const n us .Inductive ↦ .const n us .Opaque` on `n ∈ S_new`.
   - Under `Stage1AxiomWorld W S_new` (all `n ∈ S_new` already have `d.kind = .Axiom`), every
     `Derives W Δ f` replays in `rekindWorld S_new W` (`derives_rekind_stage1`).
   - Under `Stage1World W S_new` (covering both `generate_inner` and `generate_nested`), every
     `Derives W Δ f` satisfies `SoundnessMotiveP (NewHeadsAreAxioms S_new)` in `rekindWorld S_new W`
     (`derives_rekind_sound`), closing `unitFieldsEnd` on `cn ∈ S_new` via
     `typeEq_axiom_apps_ne_forallE` + `sound_unitFieldsEnd_axiom`.
2. **B3-Opt1 (`derives_strengthen_stage1`, in `Strengthen.lean`):** Under `WorldSubClosed W₀ W S_new`,
   `KnownClean W₀ S_new`, and `LocalsSubClosed W₀ S_new F_ok Δ₀ Δ`, any `Derives W Δ f` on clean
   inputs produces clean outputs and replays verbatim as `Derives W₀ Δ₀ f`.
3. **Sub-derivation extractors** (`derives_inferFull_pi_inv`, `derives_inferFull_app_inv`,
   `derives_inferFull_let_inv`, `derives_inferFull_const_inv`) for extracting `hrecTele`, `htgt`,
   and `SetRegular` indices from `minor_premise` and `check_ctor`.
4. **Direct `Nat` / `Bool` self-declaration witnesses** (`nat_inductiveBlockWF`, `nat_setSmall`,
   `bool_inductiveBlockWF`, `bool_setSmall`), bypassing Stage-1 `WorldAgreesC.reservedBuiltins`
   when `Nat` or `Bool` itself is being declared.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### 1. Re-kinded World (`rekindWorld`) and Tag Erasure (`retagVal`) -/

/-- Re-kind every newly declared former `n ∈ S_new` to `.Axiom`, leaving all other rows intact. -/
def rekindDecl (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) : DeclInfo :=
  if S_new n then { d with kind := .Axiom } else d

/-- Stage-1 family-axiom physical world: identical to `W` except `n ∈ S_new` have `kind := .Axiom`. -/
def rekindWorld (S_new : Std.U32 → Bool) (W : World) : World :=
  { W with decl := fun n => (W.decl n).map (rekindDecl S_new n) }

/-- Erase `.Inductive ↦ .Opaque` on `n ∈ S_new`, leaving all other classes untouched. -/
def retagClass (S_new : Std.U32 → Bool) (n : Std.U32) : nbe.Class → nbe.Class
  | .Inductive => if S_new n then .Opaque else .Inductive
  | c => c

mutual
def retagHead (S_new : Std.U32 → Bool) : CHead → CHead
  | .rigid k ty => .rigid k (retagVal S_new ty)
  | .loc id i ty val => .loc id i (retagVal S_new ty) val
  | .const n us c => .const n us (retagClass S_new n c)
  | .proj o f r => .proj o f (retagVal S_new r)
  | .stuck fn => .stuck (retagVal S_new fn)
  | .letVal v ty => .letVal (retagVal S_new v) (retagVal S_new ty)

def retagVal (S_new : Std.U32 → Bool) : CVal → CVal
  | .neutral h args => .neutral (retagHead S_new h) (retagSpine S_new args)
  | .lam d σ b => .lam d (retagEnv S_new σ) b
  | .pi d σ b => .pi d (retagEnv S_new σ) b
  | .lamType d σ b => .lamType (retagVal S_new d) (retagEnv S_new σ) b
  | .sort u => .sort u
  | .nat k => .nat k
  | .str e => .str e
  | .byteArray bs => .byteArray bs
  | .unused => .unused

def retagSpine (S_new : Std.U32 → Bool) : List CVal → List CVal
  | [] => []
  | a :: rest => retagVal S_new a :: retagSpine S_new rest

def retagEnv (S_new : Std.U32 → Bool) : CEnv → CEnv
  | .mk s cs => .mk s (retagCells S_new cs)

def retagCells (S_new : Std.U32 → Bool) : List (Option CVal) → List (Option CVal)
  | [] => []
  | none :: cs => none :: retagCells S_new cs
  | some a :: cs => some (retagVal S_new a) :: retagCells S_new cs
end

def retagLocal (S_new : Std.U32 → Bool) (l : LocalCode) : LocalCode :=
  { l with ty := retagVal S_new l.ty }

def retagLocals (S_new : Std.U32 → Bool) (L : Nat → Option LocalCode) : Nat → Option LocalCode :=
  fun lid => (L lid).map (retagLocal S_new)

def retagLocalTable (S_new : Std.U32 → Bool) (T : LocalTable) : LocalTable :=
  fun c => retagLocals S_new (T c)

def retagCtx (S_new : Std.U32 → Bool) (Δ : Ctx) : Ctx :=
  { Δ with locals := retagLocals S_new Δ.locals }

def retagForm (S_new : Std.U32 → Bool) : Form → Form
  | .eval σ e v => .eval (retagEnv S_new σ) e (retagVal S_new v)
  | .apply f a r => .apply (retagVal S_new f) (retagVal S_new a) (retagVal S_new r)
  | .applySpine f args r => .applySpine (retagVal S_new f) (retagSpine S_new args) (retagVal S_new r)
  | .project s n i r => .project (retagVal S_new s) n i (retagVal S_new r)
  | .byteList bs r => .byteList bs (retagVal S_new r)
  | .byteArrayData bs r => .byteArrayData bs (retagVal S_new r)
  | .byteArrayType g v τ => .byteArrayType g (retagVal S_new v) (retagVal S_new τ)
  | .stringType g s τ => .stringType g (retagVal S_new s) (retagVal S_new τ)
  | .asNat v k => .asNat (retagVal S_new v) k
  | .whnf v r => .whnf (retagVal S_new v) (retagVal S_new r)
  | .step v r => .step (retagVal S_new v) (retagVal S_new r)
  | .iotaK k ind np m m' => .iotaK k ind np (retagVal S_new m) (retagVal S_new m')
  | .iotaEta ind m m' => .iotaEta ind (retagVal S_new m) (retagVal S_new m')
  | .iotaLit m m' => .iotaLit (retagVal S_new m) (retagVal S_new m')
  | .iotaCheck k n us pre m => .iotaCheck k n us (retagSpine S_new pre) (retagVal S_new m)
  | .quotCheck n us pre m => .quotCheck n us (retagSpine S_new pre) (retagVal S_new m)
  | .kCtor ind np m c => .kCtor ind np (retagVal S_new m) (retagVal S_new c)
  | .structEta ind m r => .structEta ind (retagVal S_new m) (retagVal S_new r)
  | .etaFields m ind f fs acc r => .etaFields (retagVal S_new m) ind f fs (retagVal S_new acc) (retagVal S_new r)
  | .instMany T args R => .instMany (retagVal S_new T) (retagSpine S_new args) (retagVal S_new R)
  | .majorPremise n us pre D => .majorPremise n us (retagSpine S_new pre) (retagVal S_new D)
  | .sameFamily a e => .sameFamily (retagVal S_new a) (retagVal S_new e)
  | .convArgs xs ys => .convArgs (retagSpine S_new xs) (retagSpine S_new ys)
  | .conv x y => .conv (retagVal S_new x) (retagVal S_new y)
  | .cong x y => .cong (retagVal S_new x) (retagVal S_new y)
  | .congBody x y => .congBody (retagVal S_new x) (retagVal S_new y)
  | .congArgs xs ys => .congArgs (retagSpine S_new xs) (retagSpine S_new ys)
  | .spines h xs ys => .spines (retagHead S_new h) (retagSpine S_new xs) (retagSpine S_new ys)
  | .sigArg n k => .sigArg n k
  | .teleArg T j k => .teleArg (retagVal S_new T) j k
  | .etaConv x y => .etaConv (retagVal S_new x) (retagVal S_new y)
  | .etaConvFields x ind f args => .etaConvFields (retagVal S_new x) ind f (retagSpine S_new args)
  | .etaConvUnder x y t => .etaConvUnder (retagVal S_new x) (retagVal S_new y) (retagVal S_new t)
  | .dom v D => .dom (retagVal S_new v) (retagVal S_new D)
  | .constType n us T => .constType n us (retagVal S_new T)
  | .headTy g h τ => .headTy g (retagHead S_new h) (retagVal S_new τ)
  | .infer g σ e τ => .infer g (retagEnv S_new σ) e (retagVal S_new τ)
  | .vtype g v τ => .vtype g (retagVal S_new v) (retagVal S_new τ)
  | .inst p a τ => .inst (retagVal S_new p) (retagVal S_new a) (retagVal S_new τ)
  | .spine g c T args τ => .spine g (retagVal S_new c) (retagVal S_new T) (retagSpine S_new args) (retagVal S_new τ)
  | .level T u => .level (retagVal S_new T) u
  | .isProp T b => .isProp (retagVal S_new T) b
  | .projType g s st n i τ => .projType g (retagVal S_new s) (retagVal S_new st) n i (retagVal S_new τ)
  | .projFields s n f i T R => .projFields (retagVal S_new s) n f i (retagVal S_new T) (retagVal S_new R)
  | .checkValue a σ v t => .checkValue a (retagEnv S_new σ) v t
  | .unitLike T => .unitLike (retagVal S_new T)
  | .unitFields T => .unitFields (retagVal S_new T)
  | .partialRec o ot s st rem =>
      .partialRec (retagVal S_new o) (retagVal S_new ot) (retagVal S_new s) (retagVal S_new st) rem

/-! #### Algebraic and structural lemmas for `rekindWorld` and `retag*` -/

@[simp] theorem rekindWorld_node (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).node = W.node := rfl
@[simp] theorem rekindWorld_srcLevel (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).srcLevel = W.srcLevel := rfl
@[simp] theorem rekindWorld_level (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).level = W.level := rfl
@[simp] theorem rekindWorld_known (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).known = W.known := rfl
@[simp] theorem rekindWorld_natOp (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).natOp = W.natOp := rfl
@[simp] theorem rekindWorld_byteOp (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).byteOp = W.byteOp := rfl
@[simp] theorem rekindWorld_authorized (S_new : Std.U32 → Bool) (W : World) :
    (rekindWorld S_new W).authorized = W.authorized := rfl

@[simp] theorem rekindDecl_params (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).params = d.params := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_ty (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).ty = d.ty := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_unsafe (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).unsafe_ = d.unsafe_ := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_partial (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).partial_ = d.partial_ := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_safe (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).Safe ↔ d.Safe := by
  simp [DeclInfo.Safe, rekindDecl_unsafe, rekindDecl_partial]

theorem rekindWorld_decl_false {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} (h : S_new n = false) :
    (rekindWorld S_new W).decl n = W.decl n := by
  simp only [rekindWorld]
  cases hd : W.decl n <;> simp [rekindDecl, h]

theorem rekindWorld_cls_false {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} (h : S_new n = false) :
    (rekindWorld S_new W).cls n = W.cls n := by
  simp [World.cls, rekindWorld_decl_false h]

theorem rekindWorld_cls_true {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} (h : S_new n = true) :
    (rekindWorld S_new W).cls n = .Opaque := by
  simp only [World.cls, rekindWorld]
  cases hd : W.decl n <;> simp [classOf, rekindDecl, h]

theorem rekindWorld_maskWorld_comm (H S : Std.U32 → Bool) (W : World) :
    rekindWorld H (maskWorld W S) = maskWorld (rekindWorld H W) S := by
  unfold rekindWorld maskWorld
  congr 1
  funext n
  cases hs : S n <;> simp [hs]

@[simp] theorem rekindWorld_args (S_new : Std.U32 → Bool) (W : World) (us : expr_ast.universe_args.UniverseArgs) :
    (rekindWorld S_new W).args us = W.args us := rfl
@[simp] theorem rekindWorld_schemaHead (S_new : Std.U32 → Bool) (W : World) (e n : Std.U32) :
    (rekindWorld S_new W).SchemaHead e n = W.SchemaHead e n := rfl
@[simp] theorem rekindWorld_schemaApplied (S_new : Std.U32 → Bool) (W : World) (e n a : Std.U32) :
    (rekindWorld S_new W).SchemaApplied e n a = W.SchemaApplied e n a := rfl
@[simp] theorem rekindWorld_schemaDomain (S_new : Std.U32 → Bool) (W : World) (e u : Std.U32) :
    (rekindWorld S_new W).SchemaDomain e u = W.SchemaDomain e u := rfl
@[simp] theorem rekindWorld_schemaListType (S_new : Std.U32 → Bool) (W : World) (l e u : Std.U32) (i : Nat) :
    (rekindWorld S_new W).SchemaListType l e u i = W.SchemaListType l e u i := rfl

theorem rekindWorld_decl_isSome {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} :
    ((rekindWorld S_new W).decl n).isSome = (W.decl n).isSome := by
  simp [rekindWorld]

theorem rekindWorld_known_iff {S_new : Std.U32 → Bool} {W : World} {k : Option Std.U32} {n : Std.U32} :
    (rekindWorld S_new W).Known k n ↔ W.Known k n := by
  simp [World.Known, rekindWorld_decl_isSome]

theorem rekindWorld_reservedSafe_iff {S_new : Std.U32 → Bool} {W : World} {k : Option Std.U32} {n : Std.U32} :
    (rekindWorld S_new W).ReservedSafe k n ↔ W.ReservedSafe k n := by
  constructor
  · rintro ⟨hk, d', hd', hs⟩
    simp only [rekindWorld, Option.map_eq_some_iff] at hd'
    obtain ⟨d, hd, rfl⟩ := hd'
    exact ⟨hk, d, hd, (rekindDecl_safe S_new n d).mp hs⟩
  · rintro ⟨hk, d, hd, hs⟩
    exact ⟨hk, rekindDecl S_new n d, by simp [rekindWorld, hd], (rekindDecl_safe S_new n d).mpr hs⟩

theorem rekindWorld_levelUsesOnly_iff {S_new : Std.U32 → Bool} {W : World} {l : Std.U32} {ps : List Std.U32} :
    (rekindWorld S_new W).LevelUsesOnly l ps ↔ W.LevelUsesOnly l ps := by
  constructor
  · intro h; induction h with
    | zero h1 => exact .zero h1
    | param h1 h2 => exact .param h1 h2
    | succ h1 _ ih => exact .succ h1 ih
    | max h1 _ _ ih1 ih2 => exact .max h1 ih1 ih2
    | imax h1 _ _ ih1 ih2 => exact .imax h1 ih1 ih2
  · intro h; induction h with
    | zero h1 => exact .zero h1
    | param h1 h2 => exact .param h1 h2
    | succ h1 _ ih => exact .succ h1 ih
    | max h1 _ _ ih1 ih2 => exact .max h1 ih1 ih2
    | imax h1 _ _ ih1 ih2 => exact .imax h1 ih1 ih2

theorem retagSpine_eq_map (S_new : Std.U32 → Bool) (xs : List CVal) :
    retagSpine S_new xs = xs.map (retagVal S_new) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [retagSpine, ih]

theorem retagCells_eq_map (S_new : Std.U32 → Bool) (cs : List (Option CVal)) :
    retagCells S_new cs = cs.map (Option.map (retagVal S_new)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [retagCells, ih]

@[simp] theorem retagSpine_length (S_new : Std.U32 → Bool) (xs : List CVal) :
    (retagSpine S_new xs).length = xs.length := by
  rw [retagSpine_eq_map, List.length_map]

@[simp] theorem retagSpine_append (S_new : Std.U32 → Bool) (xs ys : List CVal) :
    retagSpine S_new (xs ++ ys) = retagSpine S_new xs ++ retagSpine S_new ys := by
  simp [retagSpine_eq_map]

@[simp] theorem retagSpine_take (S_new : Std.U32 → Bool) (n : Nat) (xs : List CVal) :
    retagSpine S_new (xs.take n) = (retagSpine S_new xs).take n := by
  simp [retagSpine_eq_map]

@[simp] theorem retagSpine_drop (S_new : Std.U32 → Bool) (n : Nat) (xs : List CVal) :
    retagSpine S_new (xs.drop n) = (retagSpine S_new xs).drop n := by
  simp [retagSpine_eq_map]

@[simp] theorem retagSpine_getElem? (S_new : Std.U32 → Bool) (xs : List CVal) (i : Nat) :
    (retagSpine S_new xs)[i]? = xs[i]?.map (retagVal S_new) := by
  simp [retagSpine_eq_map]

@[simp] theorem retagEnv_substOpt (S_new : Std.U32 → Bool) (σ : CEnv) :
    (retagEnv S_new σ).substOpt = σ.substOpt := by cases σ; rfl
@[simp] theorem retagEnv_subst (S_new : Std.U32 → Bool) (σ : CEnv) :
    (retagEnv S_new σ).subst = σ.subst := by cases σ; rfl
@[simp] theorem retagEnv_noSubst (S_new : Std.U32 → Bool) (σ : CEnv) :
    (retagEnv S_new σ).noSubst = σ.noSubst := by cases σ; rfl
@[simp] theorem retagEnv_empty (S_new : Std.U32 → Bool) :
    retagEnv S_new CEnv.empty = CEnv.empty := rfl
@[simp] theorem retagEnv_push (S_new : Std.U32 → Bool) (σ : CEnv) (a : CVal) :
    retagEnv S_new (σ.push a) = (retagEnv S_new σ).push (retagVal S_new a) := by
  cases σ; rfl
@[simp] theorem retagEnv_cell (S_new : Std.U32 → Bool) (σ : CEnv) (i : Nat) :
    (retagEnv S_new σ).cell i = (σ.cell i).map (retagVal S_new) := by
  cases σ with | mk s cs =>
  simp only [retagEnv, CEnv.cell, CEnv.cells, retagCells_eq_map, List.getElem?_map]
  cases cs[i]? with
  | none => rfl
  | some oc => cases oc <;> rfl
@[simp] theorem retagVal_rigidVar (S_new : Std.U32 → Bool) (k : Nat) (d : CVal) :
    retagVal S_new (.rigidVar k d) = .rigidVar k (retagVal S_new d) := rfl
@[simp] theorem retagHead_bare (S_new : Std.U32 → Bool) (h : CHead) :
    retagVal S_new h.bare = (retagHead S_new h).bare := rfl
@[simp] theorem retagVal_snocApp (S_new : Std.U32 → Bool) (v a : CVal) :
    retagVal S_new (v.snocApp a) = (retagVal S_new v).snocApp (retagVal S_new a) := by
  cases v <;> simp [CVal.snocApp, retagVal, retagSpine_eq_map]
@[simp] theorem retagLocal_code (S_new : Std.U32 → Bool) (l : LocalCode) (lid : Nat) :
    retagVal S_new (l.code lid) = (retagLocal S_new l).code lid := rfl
@[simp] theorem retagCtx_rescope (S_new : Std.U32 → Bool) (Δ : Ctx) (ps : List Std.U32) (sc : Nat) (u p : Bool) :
    retagCtx S_new (Δ.rescope ps sc u p) = (retagCtx S_new Δ).rescope ps sc u p := rfl
@[simp] theorem retagCtx_params (S_new : Std.U32 → Bool) (Δ : Ctx) : (retagCtx S_new Δ).params = Δ.params := rfl
@[simp] theorem retagCtx_unsafe (S_new : Std.U32 → Bool) (Δ : Ctx) : (retagCtx S_new Δ).unsafe_ = Δ.unsafe_ := rfl
@[simp] theorem retagCtx_allows (S_new : Std.U32 → Bool) (Δ : Ctx) (u : Lvl) :
    (retagCtx S_new Δ).Allows u ↔ Δ.Allows u := Iff.rfl

theorem retagEnv_isRoot {S_new : Std.U32 → Bool} {σ : CEnv} {ps : List Std.U32} {us : List Lvl}
    (h : σ.IsRoot ps us) : (retagEnv S_new σ).IsRoot ps us := by
  cases σ with | mk s cs =>
  rcases h with ⟨hcs, hsub⟩
  dsimp [CEnv.cells] at hcs
  subst hcs
  exact ⟨rfl, hsub⟩

theorem retagEnv_restricts {S_new : Std.U32 → Bool} {σ' σ : CEnv} (h : σ'.Restricts σ) :
    (retagEnv S_new σ').Restricts (retagEnv S_new σ) := by
  refine ⟨by simpa using h.1, fun i a ha => ?_⟩
  rw [retagEnv_cell, Option.map_eq_some_iff] at ha
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  rw [retagEnv_cell, h.2 i a₀ ha₀]; rfl

@[simp] theorem lvl_under_retag (S_new : Std.U32 → Bool) (u : Lvl) (σ : CEnv) :
    u.under (retagEnv S_new σ) = u.under σ := by
  funext φ; simp [Lvl.under]

theorem avoids_rekind_iff {S_new : Std.U32 → Bool} {W : World} {e : Std.U32} {i : Nat} :
    Avoids (rekindWorld S_new W) e i ↔ Avoids W e i :=
  avoids_world_eq (W₁ := rekindWorld S_new W) (W₂ := W) rfl

theorem agree_retag {S_new : Std.U32 → Bool} {W : World} {e : Std.U32} {σ σ' : CEnv}
    (h : Agree W e σ σ') : Agree (rekindWorld S_new W) e (retagEnv S_new σ) (retagEnv S_new σ') :=
  ⟨by simpa using h.1, fun i hna => by
    rw [retagEnv_cell, retagEnv_cell, h.2 i (fun ha => hna (avoids_rekind_iff.mpr ha))]⟩

theorem piAvoids_retag {S_new : Std.U32 → Bool} {W : World} {v : CVal} (h : PiAvoids W v) :
    PiAvoids (rekindWorld S_new W) (retagVal S_new v) := by
  cases v <;> simp [PiAvoids, retagVal] at h ⊢
  all_goals exact avoids_rekind_iff.mpr h

theorem sameClosure_retag {S_new : Std.U32 → Bool} {W : World} {x y : CVal} (h : SameClosure W x y) :
    SameClosure (rekindWorld S_new W) (retagVal S_new x) (retagVal S_new y) := by
  cases x <;> cases y <;> simp [SameClosure, retagVal] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl, h1, h2, h3⟩
    exact ⟨rfl, rfl,
      fun i hna => by rw [h1 i (fun ha => hna (avoids_rekind_iff.mpr ha))],
      fun i hna => by rw [h2 i (fun ha => hna (avoids_rekind_iff.mpr ha))], h3⟩

theorem isPi_retag_iff (S_new : Std.U32 → Bool) (v : CVal) : IsPi (retagVal S_new v) ↔ IsPi v := by
  cases v <;> simp [IsPi, retagVal]
theorem isTypeV_retag_iff (S_new : Std.U32 → Bool) (v : CVal) : IsTypeV (retagVal S_new v) ↔ IsTypeV v := by
  cases v <;> simp [IsTypeV, retagVal]
theorem isTypeOrLit_retag_iff (S_new : Std.U32 → Bool) (v : CVal) :
    IsTypeOrLit (retagVal S_new v) ↔ IsTypeOrLit v := by
  cases v <;> simp [IsTypeOrLit, retagVal]
theorem isCtorV_retag_iff (S_new : Std.U32 → Bool) (v : CVal) : IsCtorV (retagVal S_new v) ↔ IsCtorV v := by
  cases v with
  | neutral h args =>
    cases h with
    | const n us c =>
      cases c with
      | Inductive => cases hs : S_new n <;> simp [IsCtorV, retagVal, retagHead, retagClass, hs]
      | _ => simp [IsCtorV, retagVal, retagHead, retagClass]
    | _ => simp [IsCtorV, retagVal, retagHead]
  | _ => simp [IsCtorV, retagVal]

theorem etaGrade_retag {S_new : Std.U32 → Bool} {m : CVal} {g : Grade} (h : m.EtaGrade g) :
    (retagVal S_new m).EtaGrade g := by
  rcases h with ⟨hd, args, rfl, rfl⟩ | ⟨hstr, rfl⟩
  · left
    refine ⟨retagHead S_new hd, retagSpine S_new args, rfl, ?_⟩
    cases hd <;> rfl
  · right
    rcases hstr with ⟨e, rfl⟩ | ⟨bs, rfl⟩
    · exact ⟨.inl ⟨e, rfl⟩, rfl⟩
    · exact ⟨.inr ⟨bs, rfl⟩, rfl⟩

mutual
theorem retagVal_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ v : CVal, v.Below k → (retagVal S_new v).Below k
  | .neutral h args, .neutral hh ha =>
      .neutral (retagHead_below S_new k h hh) (retagSpine_below S_new k args ha)
  | .lam _ σ _, .lam hσ => .lam (retagEnv_below S_new k σ hσ)
  | .pi _ σ _, .pi hσ => .pi (retagEnv_below S_new k σ hσ)
  | .lamType d σ _, .lamType hd hσ =>
      .lamType (retagVal_below S_new k d hd) (retagEnv_below S_new k σ hσ)
  | .sort _, .sort => .sort
  | .nat _, .nat => .nat
  | .str _, .str => .str
  | .byteArray _, .byteArray => .byteArray
  | .unused, .unused => .unused

theorem retagHead_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ h : CHead, h.Below k → (retagHead S_new h).Below k
  | .rigid _ ty, .rigid hlt hty => .rigid hlt (retagVal_below S_new k ty hty)
  | .loc _ _ ty _, .loc hty => .loc (retagVal_below S_new k ty hty)
  | .const _ _ _, .const => .const
  | .proj _ _ recv, .proj hr => .proj (retagVal_below S_new k recv hr)
  | .stuck fn, .stuck hf => .stuck (retagVal_below S_new k fn hf)
  | .letVal v ty, .letVal hv hty => .letVal (retagVal_below S_new k v hv) (retagVal_below S_new k ty hty)

theorem retagSpine_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ xs : List CVal, (∀ a ∈ xs, a.Below k) → ∀ a ∈ retagSpine S_new xs, a.Below k
  | [], _, _, h => by cases h
  | x :: xs, hx, a, ha => by
    simp only [retagSpine, List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact retagVal_below S_new k x (hx x (List.mem_cons_self ..))
    · exact retagSpine_below S_new k xs (fun b hb => hx b (List.mem_cons_of_mem _ hb)) a hmem

theorem retagEnv_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ σ : CEnv, σ.Below k → (retagEnv S_new σ).Below k
  | .mk _ cs, .mk hcs => .mk (retagCells_below S_new k cs hcs)

theorem retagCells_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ cs : List (Option CVal), (∀ a, some a ∈ cs → a.Below k) →
      ∀ a, some a ∈ retagCells S_new cs → a.Below k
  | [], _, _, h => by cases h
  | none :: cs, hcs, a, ha => by
    simp only [retagCells, List.mem_cons, reduceCtorEq, false_or] at ha
    exact retagCells_below S_new k cs (fun b hb => hcs b (List.mem_cons_of_mem _ hb)) a ha
  | some x :: cs, hcs, a, ha => by
    simp only [retagCells, List.mem_cons, Option.some.injEq] at ha
    rcases ha with rfl | hmem
    · exact retagVal_below S_new k x (hcs x (List.mem_cons_self ..))
    · exact retagCells_below S_new k cs (fun b hb => hcs b (List.mem_cons_of_mem _ hb)) a hmem
end

private theorem retag_neutral_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (h : CHead) (args : List CVal) (c : Std.U32)
    (hh : CHeadNames node (retagHead S_new h) c ↔ CHeadNames node h c)
    (hs : CValListNames node (retagSpine S_new args) c ↔ CValListNames node args c) :
    CValNames node (retagVal S_new (.neutral h args)) c ↔ CValNames node (.neutral h args) c :=
  ⟨fun hv => by cases hv with
    | neuHead h1 => exact .neuHead (hh.mp h1)
    | neuSpine hm h1 =>
      obtain ⟨a, ha, haN⟩ := hs.mp ⟨_, hm, h1⟩
      exact .neuSpine ha haN,
   fun hv => by cases hv with
    | neuHead h1 => exact .neuHead (hh.mpr h1)
    | neuSpine hm h1 =>
      obtain ⟨a, ha, haN⟩ := hs.mpr ⟨_, hm, h1⟩
      exact .neuSpine ha haN⟩

private theorem retag_lam_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (dom : Std.U32) (σ : CEnv) (body : Std.U32) (c : Std.U32)
    (he : CEnvNames node (retagEnv S_new σ) c ↔ CEnvNames node σ c) :
    CValNames node (retagVal S_new (.lam dom σ body)) c ↔ CValNames node (.lam dom σ body) c :=
  ⟨fun hv => by cases hv with
    | lamDom h1 => exact .lamDom h1
    | lamBody h1 => exact .lamBody h1
    | lamEnv h1 => exact .lamEnv (he.mp h1),
   fun hv => by cases hv with
    | lamDom h1 => exact .lamDom h1
    | lamBody h1 => exact .lamBody h1
    | lamEnv h1 => exact .lamEnv (he.mpr h1)⟩

private theorem retag_pi_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (dom : Std.U32) (σ : CEnv) (body : Std.U32) (c : Std.U32)
    (he : CEnvNames node (retagEnv S_new σ) c ↔ CEnvNames node σ c) :
    CValNames node (retagVal S_new (.pi dom σ body)) c ↔ CValNames node (.pi dom σ body) c :=
  ⟨fun hv => by cases hv with
    | piDom h1 => exact .piDom h1
    | piBody h1 => exact .piBody h1
    | piEnv h1 => exact .piEnv (he.mp h1),
   fun hv => by cases hv with
    | piDom h1 => exact .piDom h1
    | piBody h1 => exact .piBody h1
    | piEnv h1 => exact .piEnv (he.mpr h1)⟩

private theorem retag_lamType_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (d : CVal) (σ : CEnv) (body : Std.U32) (c : Std.U32)
    (hd : CValNames node (retagVal S_new d) c ↔ CValNames node d c)
    (he : CEnvNames node (retagEnv S_new σ) c ↔ CEnvNames node σ c) :
    CValNames node (retagVal S_new (.lamType d σ body)) c ↔ CValNames node (.lamType d σ body) c :=
  ⟨fun hv => by cases hv with
    | lamTypeDom h1 => exact .lamTypeDom (hd.mp h1)
    | lamTypeBody h1 => exact .lamTypeBody h1
    | lamTypeEnv h1 => exact .lamTypeEnv (he.mp h1),
   fun hv => by cases hv with
    | lamTypeDom h1 => exact .lamTypeDom (hd.mpr h1)
    | lamTypeBody h1 => exact .lamTypeBody h1
    | lamTypeEnv h1 => exact .lamTypeEnv (he.mpr h1)⟩

private theorem retag_spine_cons_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (x : CVal) (xs : List CVal) (c : Std.U32)
    (hx : CValNames node (retagVal S_new x) c ↔ CValNames node x c)
    (hTail : CValListNames node (retagSpine S_new xs) c ↔ CValListNames node xs c) :
    CValListNames node (retagSpine S_new (x :: xs)) c ↔ CValListNames node (x :: xs) c :=
  ⟨fun ⟨v, hv, hvN⟩ => by
    simp only [retagSpine, List.mem_cons] at hv
    rcases hv with rfl | hmem
    · exact ⟨x, List.mem_cons_self .., hx.mp hvN⟩
    · obtain ⟨a, ha, haN⟩ := hTail.mp ⟨v, hmem, hvN⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, haN⟩,
   fun ⟨v, hv, hvN⟩ => by
    simp only [List.mem_cons] at hv
    rcases hv with he | hmem
    · subst v
      exact ⟨retagVal S_new x, List.mem_cons_self .., hx.mpr hvN⟩
    · obtain ⟨a, ha, haN⟩ := hTail.mpr ⟨v, hmem, hvN⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, haN⟩⟩

private theorem retag_cells_cons_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (x : CVal) (cs : List (Option CVal)) (c : Std.U32)
    (hx : CValNames node (retagVal S_new x) c ↔ CValNames node x c)
    (hTail : (∃ a, some a ∈ retagCells S_new cs ∧ CValNames node a c) ↔
      (∃ a, some a ∈ cs ∧ CValNames node a c)) :
    (∃ a, some a ∈ retagCells S_new (some x :: cs) ∧ CValNames node a c) ↔
      (∃ a, some a ∈ (some x :: cs) ∧ CValNames node a c) :=
  ⟨fun ⟨a, ha, haN⟩ => by
    simp only [retagCells, List.mem_cons, Option.some.injEq] at ha
    rcases ha with rfl | hmem
    · exact ⟨x, List.mem_cons_self .., hx.mp haN⟩
    · obtain ⟨b, hb, hbN⟩ := hTail.mp ⟨a, hmem, haN⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩,
   fun ⟨a, ha, haN⟩ => by
    simp only [List.mem_cons, Option.some.injEq] at ha
    rcases ha with he | hmem
    · subst a
      exact ⟨retagVal S_new x, List.mem_cons_self .., hx.mpr haN⟩
    · obtain ⟨b, hb, hbN⟩ := hTail.mpr ⟨a, hmem, haN⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩⟩

/- `retagVal` preserves all declaration names (`CValNames`, `CHeadNames`, `CEnvNames`). -/
mutual
theorem retagHead_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (h : CHead) (c : Std.U32), CHeadNames node (retagHead S_new h) c ↔ CHeadNames node h c
  | .rigid _ ty, c => ⟨fun h => by cases h with | rigid h1 => exact .rigid ((retagVal_names_iff node S_new ty c).mp h1),
      fun h => by cases h with | rigid h1 => exact .rigid ((retagVal_names_iff node S_new ty c).mpr h1)⟩
  | .loc _ _ ty _, c =>
      ⟨fun h => by cases h with
        | locTy h1 => exact .locTy ((retagVal_names_iff node S_new ty c).mp h1)
        | locVal h1 => exact .locVal h1,
       fun h => by cases h with
        | locTy h1 => exact .locTy ((retagVal_names_iff node S_new ty c).mpr h1)
        | locVal h1 => exact .locVal h1⟩
  | .const _ _ _, _ => ⟨fun h => by cases h; exact .const, fun h => by cases h; exact .const⟩
  | .proj _ _ recv, c =>
      ⟨fun h => by cases h with
        | projOwner => exact .projOwner
        | projRecv h1 => exact .projRecv ((retagVal_names_iff node S_new recv c).mp h1),
       fun h => by cases h with
        | projOwner => exact .projOwner
        | projRecv h1 => exact .projRecv ((retagVal_names_iff node S_new recv c).mpr h1)⟩
  | .stuck fn, c =>
      ⟨fun h => by cases h with | stuck h1 => exact .stuck ((retagVal_names_iff node S_new fn c).mp h1),
       fun h => by cases h with | stuck h1 => exact .stuck ((retagVal_names_iff node S_new fn c).mpr h1)⟩
  | .letVal v ty, c =>
      ⟨fun h => by
          cases h with
          | letVal h1 => exact .letVal ((retagVal_names_iff node S_new v c).mp h1)
          | letTy h1 => exact .letTy ((retagVal_names_iff node S_new ty c).mp h1),
       fun h => by
          cases h with
          | letVal h1 => exact .letVal ((retagVal_names_iff node S_new v c).mpr h1)
          | letTy h1 => exact .letTy ((retagVal_names_iff node S_new ty c).mpr h1)⟩
termination_by structural h => h

theorem retagVal_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (v : CVal) (c : Std.U32), CValNames node (retagVal S_new v) c ↔ CValNames node v c
  | .neutral h args, c =>
    retag_neutral_names node S_new h args c (retagHead_names_iff node S_new h c) (retagSpine_names_iff node S_new args c)
  | .lam dom σ body, c =>
    retag_lam_names node S_new dom σ body c (retagEnv_names_iff node S_new σ c)
  | .pi dom σ body, c =>
    retag_pi_names node S_new dom σ body c (retagEnv_names_iff node S_new σ c)
  | .lamType d σ body, c =>
    retag_lamType_names node S_new d σ body c (retagVal_names_iff node S_new d c) (retagEnv_names_iff node S_new σ c)
  | .sort _, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | .nat _, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | .str _, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | .byteArray _, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | .unused, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
termination_by structural v => v

theorem retagSpine_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (xs : List CVal) (c : Std.U32), CValListNames node (retagSpine S_new xs) c ↔ CValListNames node xs c
  | [], _ => Iff.intro (fun ⟨_, h, _⟩ => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | x :: xs, c =>
    retag_spine_cons_names node S_new x xs c
      (retagVal_names_iff node S_new x c) (retagSpine_names_iff node S_new xs c)
termination_by structural xs => xs

theorem retagEnv_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (σ : CEnv) (c : Std.U32), CEnvNames node (retagEnv S_new σ) c ↔ CEnvNames node σ c
  | .mk _ cs, c =>
      ⟨fun h => by cases h with
        | cell hm hN =>
          obtain ⟨a, ha, haN⟩ := (retagCells_names_iff node S_new cs c).mp ⟨_, hm, hN⟩
          exact .cell ha haN,
       fun h => by cases h with
        | cell hm hN =>
          obtain ⟨a, ha, haN⟩ := (retagCells_names_iff node S_new cs c).mpr ⟨_, hm, hN⟩
          exact .cell ha haN⟩
termination_by structural σ => σ

theorem retagCells_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (cs : List (Option CVal)) (c : Std.U32),
      (∃ a, some a ∈ retagCells S_new cs ∧ CValNames node a c) ↔
      (∃ a, some a ∈ cs ∧ CValNames node a c)
  | [], _ => Iff.intro (fun ⟨_, h, _⟩ => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | none :: cs, c =>
      ⟨fun ⟨a, ha, haN⟩ => by
        simp only [retagCells, List.mem_cons, reduceCtorEq, false_or] at ha
        obtain ⟨b, hb, hbN⟩ := (retagCells_names_iff node S_new cs c).mp ⟨a, ha, haN⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩,
       fun ⟨a, ha, haN⟩ => by
        simp only [List.mem_cons, reduceCtorEq, false_or] at ha
        obtain ⟨b, hb, hbN⟩ := (retagCells_names_iff node S_new cs c).mpr ⟨a, ha, haN⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩⟩
  | some x :: cs, c =>
    retag_cells_cons_names node S_new x cs c
      (retagVal_names_iff node S_new x c) (retagCells_names_iff node S_new cs c)
termination_by structural cs => cs
end

/-! #### Preservation of `Clean*` and commutation with `mask*` -/

theorem cleanTerm_rekind_iff {W : World} {H S : Std.U32 → Bool} {F : Nat → Prop} {e : Std.U32} :
    CleanTerm (rekindWorld H W) S F e ↔ CleanTerm W S F e := by
  simp only [CleanTerm, rekindWorld_node]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun _ hl => (h3 hl).of_known_eq rfl⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun _ hl => (h3 hl).of_known_eq rfl⟩⟩

mutual
theorem retagHead_clean_iff (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop) :
    ∀ h : CHead, CleanHead (rekindWorld H W) S F (retagHead H h) ↔ CleanHead W S F h
  | .rigid _ ty => retagVal_clean_iff W H S F ty
  | .letVal v ty => and_congr (retagVal_clean_iff W H S F v) (retagVal_clean_iff W H S F ty)
  | .loc _ _ ty _ => by
      simp only [retagHead, CleanHead, retagVal_clean_iff W H S F ty, cleanTerm_rekind_iff]
  | .const _ _ _ => Iff.rfl
  | .proj _ _ recv => by
      simp only [retagHead, CleanHead, retagVal_clean_iff W H S F recv]
  | .stuck fn => retagVal_clean_iff W H S F fn
termination_by h => sizeOf h

theorem retagVal_clean_iff (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop) :
    ∀ v : CVal, CleanVal (rekindWorld H W) S F (retagVal H v) ↔ CleanVal W S F v
  | .neutral h args => by
      simp only [retagVal, CleanVal, retagHead_clean_iff W H S F h, retagSpine_clean_iff W H S F args]
  | .lam d σ b => by
      simp only [retagVal, CleanVal, cleanTerm_rekind_iff,
        retagEnvFor_clean_iff W H S F d σ, retagEnvForBody_clean_iff W H S F b σ]
  | .pi d σ b => by
      simp only [retagVal, CleanVal, cleanTerm_rekind_iff,
        retagEnvFor_clean_iff W H S F d σ, retagEnvForBody_clean_iff W H S F b σ]
  | .lamType d σ b => by
      simp only [retagVal, CleanVal, retagVal_clean_iff W H S F d, cleanTerm_rekind_iff,
        retagEnvForBody_clean_iff W H S F b σ]
  | .sort _ => Iff.rfl
  | .nat _ => Iff.rfl
  | .str _ => ⟨fun h => h.of_known_eq rfl, fun h => h.of_known_eq rfl⟩
  | .byteArray _ => Iff.rfl
  | .unused => Iff.rfl
termination_by v => sizeOf v

theorem retagSpine_clean_iff (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop) :
    ∀ xs : List CVal, CleanSpine (rekindWorld H W) S F (retagSpine H xs) ↔ CleanSpine W S F xs
  | [] => Iff.rfl
  | a :: rest => by
      simp only [retagSpine, CleanSpine, retagVal_clean_iff W H S F a, retagSpine_clean_iff W H S F rest]
termination_by xs => sizeOf xs

theorem retagCellsFor_clean_iff (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop)
    (P Q : Nat → Prop) (hPQ : ∀ i, P i ↔ Q i) :
    ∀ (k : Nat) (cs : List (Option CVal)),
      CleanCellsFor (rekindWorld H W) S F P k (retagCells H cs) ↔ CleanCellsFor W S F Q k cs
  | _, [] => Iff.rfl
  | k, none :: cs => retagCellsFor_clean_iff W H S F P Q hPQ (k + 1) cs
  | k, some a :: cs => by
      simp only [retagCells, CleanCellsFor, hPQ k, retagVal_clean_iff W H S F a,
        retagCellsFor_clean_iff W H S F P Q hPQ (k + 1) cs]
termination_by _ cs => sizeOf cs

theorem retagEnvFor_clean_iff (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop) (e : Std.U32) :
    ∀ σ : CEnv, CleanEnvFor (rekindWorld H W) S F e (retagEnv H σ) ↔ CleanEnvFor W S F e σ
  | .mk _ cs =>
      retagCellsFor_clean_iff W H S F (fun i => ¬ Avoids (rekindWorld H W) e i)
        (fun i => ¬ Avoids W e i) (fun _ => not_congr avoids_rekind_iff) 0 cs
termination_by σ => sizeOf σ

theorem retagEnvForBody_clean_iff (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop) (b : Std.U32) :
    ∀ σ : CEnv, CleanEnvForBody (rekindWorld H W) S F b (retagEnv H σ) ↔ CleanEnvForBody W S F b σ
  | .mk _ cs =>
      retagCellsFor_clean_iff W H S F (fun i => ¬ Avoids (rekindWorld H W) b (i + 1))
        (fun i => ¬ Avoids W b (i + 1)) (fun _ => not_congr avoids_rekind_iff) 0 cs
termination_by σ => sizeOf σ
end

mutual
theorem retagHead_maskHead_comm (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop) :
    ∀ h : CHead,
      retagHead H (maskHead W S F h) = maskHead (rekindWorld H W) S F (retagHead H h)
  | .rigid _ ty => by simp only [maskHead, retagHead, retagVal_maskVal_comm W H S F ty]
  | .letVal v ty => by
      simp only [maskHead, retagHead, retagVal_maskVal_comm W H S F v, retagVal_maskVal_comm W H S F ty]
  | .loc _ _ ty _ => by simp only [maskHead, retagHead, retagVal_maskVal_comm W H S F ty]
  | .const _ _ _ => rfl
  | .proj _ _ recv => by simp only [maskHead, retagHead, retagVal_maskVal_comm W H S F recv]
  | .stuck fn => by simp only [maskHead, retagHead, retagVal_maskVal_comm W H S F fn]
termination_by structural h => h

theorem retagVal_maskVal_comm (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop) :
    ∀ v : CVal,
      retagVal H (maskVal W S F v) = maskVal (rekindWorld H W) S F (retagVal H v)
  | .neutral h args => by
      simp only [maskVal, retagVal, retagHead_maskHead_comm W H S F h, retagSpine_maskSpine_comm W H S F args]
  | .lam _ σ _ => by simp only [maskVal, retagVal, retagEnv_maskEnv_comm W H S F σ]
  | .pi _ σ _ => by simp only [maskVal, retagVal, retagEnv_maskEnv_comm W H S F σ]
  | .lamType d σ _ => by
      simp only [maskVal, retagVal, retagVal_maskVal_comm W H S F d, retagEnv_maskEnv_comm W H S F σ]
  | .sort _ => rfl
  | .nat _ => rfl
  | .str _ => rfl
  | .byteArray _ => rfl
  | .unused => rfl
termination_by structural v => v

theorem retagSpine_maskSpine_comm (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop) :
    ∀ xs : List CVal,
      retagSpine H (maskSpine W S F xs) = maskSpine (rekindWorld H W) S F (retagSpine H xs)
  | [] => rfl
  | a :: rest => by
      simp only [maskSpine, retagSpine, retagVal_maskVal_comm W H S F a, retagSpine_maskSpine_comm W H S F rest]
termination_by structural xs => xs

theorem retagCells_maskCells_comm (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop) :
    ∀ cs : List (Option CVal),
      retagCells H (maskCells W S F cs) = maskCells (rekindWorld H W) S F (retagCells H cs)
  | [] => rfl
  | none :: cs => by
      simp only [maskCells, retagCells, retagCells_maskCells_comm W H S F cs]
  | some a :: cs => by
      classical
      have hiff := retagVal_clean_iff W H S F a
      by_cases hc : CleanVal W S F a
      · have hc' : CleanVal (rekindWorld H W) S F (retagVal H a) := hiff.mpr hc
        simp only [maskCells, retagCells, hc, hc', decide_true, ↓reduceIte,
          retagVal_maskVal_comm W H S F a, retagCells_maskCells_comm W H S F cs]
      · have hc' : ¬ CleanVal (rekindWorld H W) S F (retagVal H a) := fun h => hc (hiff.mp h)
        simp only [maskCells, retagCells, hc, hc', decide_false, Bool.false_eq_true, ↓reduceIte,
          retagCells_maskCells_comm W H S F cs]
termination_by structural cs => cs

theorem retagEnv_maskEnv_comm (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop) :
    ∀ σ : CEnv,
      retagEnv H (maskEnv W S F σ) = maskEnv (rekindWorld H W) S F (retagEnv H σ)
  | .mk _ cs => by simp only [maskEnv, retagEnv, retagCells_maskCells_comm W H S F cs]
termination_by structural σ => σ
end

theorem retagLocal_maskLocal_comm (W : World) (H S : Std.U32 → Bool) (F : Nat → Prop) (l : LocalCode) :
    retagLocal H (maskLocal W S F l) = maskLocal (rekindWorld H W) S F (retagLocal H l) := by
  simp only [retagLocal, maskLocal, retagVal_maskVal_comm]


/-! ### 2. Stage-1 World Invariants & Shared Premise Transport (`Stage1World`, `Stage1AxiomWorld`) -/

/-- Stage-1 physical world invariant for newly declared inductive formers `S_new`:
every `n ∈ S_new` is declared either as a temporary `.Axiom` (during `generate_inner`'s
`declare_inductive_formers_as_axioms` pass) or as `.Inductive` whose constructors are NOT yet
declared (during `generate_nested`'s `check_occurrences` / `check_original_ctors` pass), and no
existing `.Constructor` points to any `n ∈ S_new`. -/
structure Stage1World (W : World) (S_new : Std.U32 → Bool) : Prop where
  isIndNoCtor : ∀ n, S_new n = true →
    ∃ d, W.decl n = some d ∧
      (d.kind = .Axiom ∨
       ∃ np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge,
         d.kind = .Inductive np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge ∧
         ∀ c ∈ ctors.val, W.decl c = none)
  noCtorParent : ∀ c cd ind np nf,
    W.decl c = some cd → cd.kind = .Constructor ind np nf → S_new ind = false

/-- Stronger Stage-1 physical world invariant for `generate_inner`: every `n ∈ S_new` is already
installed as `.Axiom` (`declare_inductive_formers_as_axioms`), and no existing `.Constructor`
points to any `n ∈ S_new`. -/
structure Stage1AxiomWorld (W : World) (S_new : Std.U32 → Bool) : Prop where
  isAxiom : ∀ n, S_new n = true → ∃ d, W.decl n = some d ∧ d.kind = .Axiom
  noCtorParent : ∀ c cd ind np nf,
    W.decl c = some cd → cd.kind = .Constructor ind np nf → S_new ind = false

namespace Stage1AxiomWorld

theorem toStage1World {W : World} {S_new : Std.U32 → Bool} (hAx : Stage1AxiomWorld W S_new) :
    Stage1World W S_new :=
  ⟨fun n hn => let ⟨d, hd, hk⟩ := hAx.isAxiom n hn; ⟨d, hd, .inl hk⟩, hAx.noCtorParent⟩

theorem not_new_of_cls_ind {W : World} {S_new : Std.U32 → Bool} (hAx : Stage1AxiomWorld W S_new)
    {n : Std.U32} (hcls : W.ClassIs n .Inductive) : S_new n = false := by
  cases h : S_new n
  · rfl
  · obtain ⟨d, hd, hk⟩ := hAx.isAxiom n h
    have heq : W.cls n = .Opaque := by simp [World.cls, classOf, hd, hk]
    have hcontra := hcls.1.symm.trans heq
    cases hcontra

theorem rekindWorld_eq {W : World} {S_new : Std.U32 → Bool} (hAx : Stage1AxiomWorld W S_new) :
    rekindWorld S_new W = W := by
  cases W with | mk node srcLevel level decl known natOp byteOp authorized =>
  simp only [rekindWorld, World.mk.injEq, true_and, and_true]
  funext n
  cases h : S_new n
  · cases decl n <;> simp [rekindDecl, h]
  · obtain ⟨d, hd, hk⟩ := hAx.isAxiom n h
    dsimp only at hd
    rw [hd]
    simp only [Option.map_some, rekindDecl, h, ↓reduceIte, Option.some.injEq]
    cases d; simp only at hk; subst hk; rfl

end Stage1AxiomWorld

namespace Stage1World

theorem not_new_of_nonInd {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {d : DeclInfo} (hd : W.decl n = some d)
    (hax : d.kind ≠ .Axiom)
    (hni : ∀ np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge,
      d.kind ≠ .Inductive np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge) :
    S_new n = false := by
  cases h : S_new n
  · rfl
  · obtain ⟨d', hd', hkind⟩ := hS1.isIndNoCtor n h
    rw [hd] at hd'; cases hd'
    rcases hkind with hax' | ⟨np, ni, ctors, rec, nst, all, res, idx, isImp, isK, hasProj, hasEta, hasLarge, hk', _⟩
    · exact (hax hax').elim
    · exact (hni np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge hk').elim

theorem not_new_of_cls_ne_ind {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {c : nbe.Class} (hc : W.ClassIs n c) (hne : c ≠ .Inductive ∧ c ≠ .Opaque) :
    S_new n = false := by
  cases h : S_new n
  · rfl
  · obtain ⟨d, hd, hkind⟩ := hS1.isIndNoCtor n h
    rcases hkind with hax | ⟨np, ni, ctors, rec, nst, all, res, idx, isImp, isK, hasProj, hasEta, hasLarge, hk, _⟩
    · have hcls : W.cls n = .Opaque := by simp [World.cls, classOf, hd, hax]
      exact (hne.2 (hc.1.symm.trans hcls)).elim
    · have hcls : W.cls n = .Inductive := by simp [World.cls, classOf, hd, hk]
      exact (hne.1 (hc.1.symm.trans hcls)).elim

theorem not_new_of_ind_ctor_decl {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n c : Std.U32} {d : DeclInfo} {np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge}
    (hd : W.decl n = some d)
    (hk : d.kind = .Inductive np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge)
    (hmem : c ∈ ctors.val) (hc : (W.decl c).isSome) : S_new n = false := by
  cases h : S_new n
  · rfl
  · obtain ⟨d', hd', hkind⟩ := hS1.isIndNoCtor n h
    rw [hd] at hd'; cases hd'
    rcases hkind with hax | ⟨_, _, ctors', _, _, _, _, _, _, _, _, _, _, hk', hnone⟩
    · rw [hk] at hax; cases hax
    · rw [hk] at hk'; cases hk'
      rw [hnone c hmem] at hc
      simp at hc

theorem classFits_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {c : nbe.Class} (hf : W.ClassFits n c) :
    (rekindWorld S_new W).ClassFits n (retagClass S_new n c) := by
  cases h : S_new n
  · have hrc : retagClass S_new n c = c := by cases c <;> simp [retagClass, h]
    rw [hrc, World.ClassFits, rekindWorld_cls_false h]
    exact hf
  · obtain ⟨d, hd, hkind⟩ := hS1.isIndNoCtor n h
    rcases hkind with hax | ⟨np, ni, ctors, rec, nst, all, res, idx, isImp, isK, hasProj, hasEta, hasLarge, hk, _⟩
    · have hcls : W.cls n = .Opaque := by simp [World.cls, classOf, hd, hax]
      rcases hf with rfl | rfl
      · rw [hcls]; simp [retagClass, World.ClassFits]
      · simp [retagClass, World.ClassFits]
    · have hcls : W.cls n = .Inductive := by simp [World.cls, classOf, hd, hk]
      rcases hf with rfl | rfl
      · rw [hcls]; simp [retagClass, h, World.ClassFits]
      · simp [retagClass, World.ClassFits]

theorem named_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {us : List Lvl} {v : CVal} (hn : W.Named n us v) :
    (rekindWorld S_new W).Named n us (retagVal S_new v) := by
  rcases hn with ⟨c, hf, rfl⟩
  exact ⟨retagClass S_new n c, hS1.classFits_retag hf, rfl⟩

theorem sameHead_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {h₁ h₂ : CHead} (hs : SameHead W h₁ h₂) :
    SameHead (rekindWorld S_new W) (retagHead S_new h₁) (retagHead S_new h₂) := by
  cases h₁ <;> cases h₂ <;> simp [SameHead, retagHead] at hs ⊢
  · rcases hs with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases hs with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases hs with ⟨rfl, rfl, hf1, hf2⟩
    exact ⟨rfl, rfl, hS1.classFits_retag hf1, hS1.classFits_retag hf2⟩
  · rcases hs with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  · subst hs; rfl
  · rcases hs with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem neutralApp_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {h : CHead} {args : List CVal} {a : CVal} (hna : NeutralApplication W h args a) :
    NeutralApplication (rekindWorld S_new W) (retagHead S_new h) (retagSpine S_new args) (retagVal S_new a) := by
  have hctor_inv : ∀ {hd : CHead} {n us}, retagHead S_new hd = .const n us .Constructor →
      hd = .const n us .Constructor := by
    intro hd n us heq
    cases hd with
    | const n' us' c =>
      cases c with
      | Inductive =>
        simp only [retagHead, retagClass] at heq
        cases hs : S_new n' <;> simp [hs] at heq
      | Constructor =>
        simp only [retagHead, retagClass, CHead.const.injEq] at heq
        rcases heq with ⟨rfl, rfl, _⟩; rfl
      | _ => simp [retagHead, retagClass] at heq
    | _ => simp [retagHead] at heq
  intro n us k hhd hsp ha
  have hh := hctor_inv hhd
  have hargs : args = [] := by cases args <;> simp [retagSpine] at hsp; rfl
  have ha' : a = .nat k := by cases a <;> simp [retagVal] at ha; subst ha; rfl
  have hci := hna n us k hh hargs ha'
  have hfn := hS1.not_new_of_cls_ne_ind hci ⟨(fun h => by cases h), (fun h => by cases h)⟩
  exact ⟨by rw [rekindWorld_cls_false hfn]; exact hci.1, hci.2⟩

theorem projStuck_retag {W : World} {S_new : Std.U32 → Bool}
    {s : CVal} {n : Std.U32} {i : Nat} (hp : ProjStuck W s n i) :
    ProjStuck (rekindWorld S_new W) (retagVal S_new s) n i := by
  cases s with
  | neutral h args =>
    cases h with
    | const c us cls =>
      cases cls with
      | Constructor =>
        simp only [ProjStuck, retagVal, retagHead, retagClass] at hp ⊢
        obtain ⟨d, hd, hbad⟩ := hp
        cases hs : S_new c
        · refine ⟨d, by rw [rekindWorld_decl_false hs]; exact hd, fun n' p f hk => ?_⟩
          simpa only [retagSpine_length] using hbad n' p f hk
        · refine ⟨rekindDecl S_new c d, by simp [rekindWorld, hd], fun n' p f hk => ?_⟩
          simp [rekindDecl, hs] at hk
      | Inductive =>
        simp only [retagVal, retagHead, retagClass]
        cases S_new c <;> trivial
      | _ => trivial
    | _ => trivial
  | str _ | byteArray _ | sort _ | pi _ _ _ | lam _ _ _ | nat _ => trivial
  | _ => cases hp

theorem natZeroV_retag {W : World} {S_new : Std.U32 → Bool} {v : CVal} (h : NatZeroV W v) :
    NatZeroV (rekindWorld S_new W) (retagVal S_new v) := by
  cases v with
  | nat k => cases k with | zero => trivial | succ _ => cases h
  | neutral hd args =>
    cases hd with
    | const z us cls =>
      cases cls with
      | Constructor =>
        cases args with
        | nil => exact h
        | cons _ _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem natPredV_retag {W : World} {S_new : Std.U32 → Bool} {v p : CVal} (h : NatPredV W v p) :
    NatPredV (rekindWorld S_new W) (retagVal S_new v) (retagVal S_new p) := by
  cases v with
  | nat k =>
    cases k with
    | zero => cases h
    | succ k' => simp [NatPredV] at h; subst h; rfl
  | neutral hd args =>
    cases hd with
    | const s us cls =>
      cases cls with
      | Constructor =>
        cases args with
        | cons a rest =>
          cases rest with
          | nil =>
            rcases h with ⟨hkn, rfl⟩
            exact ⟨hkn, rfl⟩
          | cons _ _ => cases h
        | nil => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem natCtor_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {k : Nat} {c : CVal} (h : NatCtor W k c) :
    NatCtor (rekindWorld S_new W) k (retagVal S_new c) := by
  cases k with
  | zero =>
    obtain ⟨z, hrs, hnm⟩ := h
    exact ⟨z, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
  | succ k' =>
    obtain ⟨s, hrs, cls, hf, rfl⟩ := h
    exact ⟨s, rekindWorld_reservedSafe_iff.mpr hrs, retagClass S_new s cls, hS1.classFits_retag hf, rfl⟩

theorem nativeResult_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {op : native.Op} {x y : Nat} {r : CVal} (h : NativeResult W op x y r) :
    NativeResult (rekindWorld S_new W) op x y (retagVal S_new r) := by
  cases op with
  | Beq =>
    simp only [NativeResult] at h ⊢
    by_cases hxy : (x == y) = true
    · simp only [hxy] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
    · simp only [hxy] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
  | Ble =>
    simp only [NativeResult] at h ⊢
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
    · simp only [hxy, ↓reduceIte] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
  | _ => simp only [NativeResult] at h ⊢; subst h; rfl

theorem schemaStructure_rekind {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {indName ctorName : Std.U32} {d dCtor : DeclInfo} {fields : Nat}
    (h : W.SchemaStructure indName d fields ctorName dCtor) :
    S_new indName = false ∧ S_new ctorName = false ∧
    (rekindWorld S_new W).SchemaStructure indName d fields ctorName dCtor := by
  obtain ⟨hind, hdCtor, hsCtor, hpCtor, nf, hkCtor, hnf⟩ := h
  have hfi := hS1.noCtorParent ctorName dCtor indName 0#usize nf hdCtor hkCtor
  have hfc := hS1.not_new_of_nonInd hdCtor (by rw [hkCtor]; simp)
    (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [hkCtor] at h'; cases h')
  exact ⟨hfi, hfc, hind, by rw [rekindWorld_decl_false hfc]; exact hdCtor, hsCtor, hpCtor, nf, hkCtor, hnf⟩

theorem byteArrayTypeSchema_rekind {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    (h : W.ByteArrayTypeSchema) : (rekindWorld S_new W).ByteArrayTypeSchema := by
  rcases h with ⟨nNat, nZero, nSucc, nList, nNil, nCons, nByte, nU8OfNat, nArray, nArrayMk, nBytes, nBaMk,
    dNat, dZero, dSucc, dList, dNil, dCons, dByte, dU8OfNat, dArray, dArrayMk, dBytes, dBaMk,
    h1, hd1, hs1, h2, hd2, hs2, h3, hd3, hs3, h4, hd4, hs4, h5, hd5, hs5,
    h6, hd6, hs6, h7, hd7, hs7, h8, hd8, hs8, h9, hd9, hs9, h10, hd10, hs10,
    h11, hd11, hs11, h12, hStruct,
    s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩
  obtain ⟨hfBytes, _, hStruct'⟩ := hS1.schemaStructure_rekind hStruct
  refine ⟨nNat, nZero, nSucc, nList, nNil, nCons, nByte, nU8OfNat, nArray, nArrayMk, nBytes, nBaMk,
    rekindDecl S_new nNat dNat, rekindDecl S_new nZero dZero, rekindDecl S_new nSucc dSucc,
    rekindDecl S_new nList dList, rekindDecl S_new nNil dNil, rekindDecl S_new nCons dCons,
    rekindDecl S_new nByte dByte, rekindDecl S_new nU8OfNat dU8OfNat,
    rekindDecl S_new nArray dArray, rekindDecl S_new nArrayMk dArrayMk, dBytes, dBaMk, ?_⟩
  refine ⟨h1, by simp [rekindWorld, hd1], by simpa using hs1,
    h2, by simp [rekindWorld, hd2], by simpa using hs2,
    h3, by simp [rekindWorld, hd3], by simpa using hs3,
    h4, by simp [rekindWorld, hd4], by simpa using hs4,
    h5, by simp [rekindWorld, hd5], by simpa using hs5,
    h6, by simp [rekindWorld, hd6], by simpa using hs6,
    h7, by simp [rekindWorld, hd7], by simpa using hs7,
    h8, by simp [rekindWorld, hd8], by simpa using hs8,
    h9, by simp [rekindWorld, hd9], by simpa using hs9,
    h10, by simp [rekindWorld, hd10], by simpa using hs10,
    h11, by rw [rekindWorld_decl_false hfBytes]; exact hd11, hs11,
    h12, hStruct', ?_⟩
  refine ⟨by simpa [World.SchemaTypeOne] using s1, by simpa using s2, by simpa using s3,
    by simpa [World.SchemaTypeOne] using s4, by simpa using s5,
    by simpa [World.SchemaTypeOne] using s6, by simpa using s7, by simpa using s8,
    by simpa using s9, by simpa using s10, by simpa using s11, by simpa using s12⟩

theorem stringTypeSchema_rekind {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {e : Std.U32} (h : W.StringTypeSchema e) : (rekindWorld S_new W).StringTypeSchema e := by
  rcases h with ⟨hstr, hba, nStr, nCtor, nOfList, nChar, nOfNat, nList, nNat, nBytes,
    dStr, dCtor, dOfList, dChar, dOfNat,
    h1, hd1, hs1, hStruct, h2, hd2, hs2, h3, hd3, hs3, h4, hd4, hs4,
    h5, h6, h7, s1, s2, s3, s4, s5⟩
  obtain ⟨hfStr, _, hStruct'⟩ := hS1.schemaStructure_rekind hStruct
  refine ⟨hstr, hS1.byteArrayTypeSchema_rekind hba,
    nStr, nCtor, nOfList, nChar, nOfNat, nList, nNat, nBytes,
    dStr, dCtor, rekindDecl S_new nOfList dOfList, rekindDecl S_new nChar dChar,
    rekindDecl S_new nOfNat dOfNat, ?_⟩
  refine ⟨h1, by rw [rekindWorld_decl_false hfStr]; exact hd1, hs1, hStruct',
    h2, by simp [rekindWorld, hd2], by simpa using hs2,
    h3, by simp [rekindWorld, hd3], by simpa using hs3,
    h4, by simp [rekindWorld, hd4], by simpa using hs4,
    h5, h6, h7, ?_⟩
  refine ⟨by simpa [World.SchemaTypeOne] using s1, by simpa [World.SchemaTypeOne] using s2,
    by simpa using s3, by simpa using s4, by simpa using s5⟩

theorem nonrecStructure_rekind {W : World} {S_new : Std.U32 → Bool}
    {i : Std.U32} (hfi : S_new i = false) (h : NonrecStructure W i) :
    NonrecStructure (rekindWorld S_new W) i := by
  obtain ⟨d, p, ni, cts, rec, ns, al, rs, ix, isImp, isK, hasProj, hasLarge, hd, hk⟩ := h
  exact ⟨d, p, ni, cts, rec, ns, al, rs, ix, isImp, isK, hasProj, hasLarge,
    by rw [rekindWorld_decl_false hfi]; exact hd, hk⟩

theorem unitLikeStructure_rekind {W : World} {S_new : Std.U32 → Bool}
    {induct ctor : Std.U32} {params : Nat} (hfi : S_new induct = false)
    (h : UnitLikeStructure W induct params ctor) :
    UnitLikeStructure (rekindWorld S_new W) induct params ctor := by
  obtain ⟨hnr, d, np, ni, cts, rec, ns, al, rs, ix, isImp, isK, hasProj, hasLarge, hd, hk, hnp, hcts⟩ := h
  exact ⟨nonrecStructure_rekind hfi hnr,
    d, np, ni, cts, rec, ns, al, rs, ix, isImp, isK, hasProj, hasLarge,
    by rw [rekindWorld_decl_false hfi]; exact hd, hk, hnp, hcts⟩

theorem absentArg_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {i : Nat} (h : AbsentArg W n i) : AbsentArg (rekindWorld S_new W) n i := by
  obtain ⟨d, value, hints, k, body, t, dom, rest, hd, hk, hs, hl, hlt, hav, hp, hnt, hav2⟩ := h
  have hfn := hS1.not_new_of_nonInd hd (by rw [hk]; simp)
    (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [hk] at h'; cases h')
  exact ⟨d, value, hints, k, body, t, dom, rest, by rw [rekindWorld_decl_false hfn]; exact hd, hk, hs,
    (lamsTo_world_eq (W₁ := rekindWorld S_new W) (W₂ := W) rfl).mpr hl, hlt,
    avoids_rekind_iff.mpr hav,
    (pisTo_world_eq (W₁ := rekindWorld S_new W) (W₂ := W) rfl).mpr hp, hnt,
    avoids_rekind_iff.mpr hav2⟩

theorem tagRel_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {k : TagKind} {x y : k.Code} (ht : TagRel W.ClassFits k x y) :
    match k, x, y with
    | .val, x, y => TagRel (rekindWorld S_new W).ClassFits .val (retagVal S_new x) (retagVal S_new y)
    | .head, x, y => TagRel (rekindWorld S_new W).ClassFits .head (retagHead S_new x) (retagHead S_new y)
    | .spine, x, y => TagRel (rekindWorld S_new W).ClassFits .spine (retagSpine S_new x) (retagSpine S_new y)
    | .env, x, y => TagRel (rekindWorld S_new W).ClassFits .env (retagEnv S_new x) (retagEnv S_new y)
    | .cells, x, y => TagRel (rekindWorld S_new W).ClassFits .cells (retagCells S_new x) (retagCells S_new y) := by
  induction ht with
  | neutral _ _ ih1 ih2 => exact .neutral ih1 ih2
  | lam _ ih => exact .lam ih
  | pi _ ih => exact .pi ih
  | lamType _ _ ih1 ih2 => exact .lamType ih1 ih2
  | sort => exact .sort
  | nat => exact .nat
  | str => exact .str
  | byteArray => exact .byteArray
  | unused => exact .unused
  | rigid _ ih => exact .rigid ih
  | loc _ ih => exact .loc ih
  | const hf1 hf2 => exact .const (hS1.classFits_retag hf1) (hS1.classFits_retag hf2)
  | proj _ ih => exact .proj ih
  | stuck _ ih => exact .stuck ih
  | letVal _ _ ihv iht => exact .letVal ihv iht
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | env _ ih => exact .env ih
  | cellsNil => exact .cellsNil
  | none _ ih => exact .none ih
  | some _ _ ih1 ih2 => exact .some ih1 ih2

/-- Retagging a neutral-headed `.apply` derivation directly under `Stage1World` (used for the
raw `.apply` premises in `sound_byteListNil` and `sound_byteListCons`). -/
theorem retag_derives_apply_neutral {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {Δ : Ctx} {hd : CHead} {args : List CVal} {a r : CVal}
    (h : Derives W Δ (.apply (.neutral hd args) a r)) :
    Derives (rekindWorld S_new W) (retagCtx S_new Δ)
      (.apply (retagVal S_new (.neutral hd args)) (retagVal S_new a) (retagVal S_new r)) := by
  generalize hf : Form.apply (.neutral hd args) a r = fm at h
  cases h with
  | neutralApp hna =>
    cases hf
    dsimp only [retagVal]
    rw [retagSpine_append]
    exact .neutralApp (hS1.neutralApp_retag hna)
  | stuckApp hs => cases hf; cases hs
  | _ => cases hf

/-- Retagging a neutral-headed `.applySpine` derivation directly under `Stage1World` (used for the
raw `.applySpine` premise in `sound_byteArrayData`). -/
theorem retag_derives_applySpine_neutral {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {Δ : Ctx} {hd : CHead} {args xs : List CVal} {r : CVal}
    (h : Derives W Δ (.applySpine (.neutral hd args) xs r)) :
    Derives (rekindWorld S_new W) (retagCtx S_new Δ)
      (.applySpine (retagVal S_new (.neutral hd args)) (retagSpine S_new xs) (retagVal S_new r)) := by
  generalize hf : Form.applySpine (.neutral hd args) xs r = fm at h
  induction h generalizing args xs with
  | applySpineNil =>
    cases hf
    exact .applySpineNil
  | applySpineCons ha _ _ ih2 =>
    cases hf
    cases ha with
    | neutralApp hna =>
      refine .applySpineCons ?_ (ih2 rfl)
      dsimp only [retagVal]
      rw [retagSpine_append]
      exact .neutralApp (hS1.neutralApp_retag hna)
    | stuckApp hs => cases hs
  | _ => cases hf

/-- Retagging a `.byteArrayType .io` derivation directly under `Stage1World` (used for the raw
`.byteArrayType .io` premise in `sound_byteArrayProj`). -/
theorem retag_derives_byteArrayTypeIO {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {Δ : Ctx} {bs : List UInt8} {τ : CVal}
    (h : Derives W Δ (.byteArrayType .io (.byteArray bs) τ)) :
    Derives (rekindWorld S_new W) (retagCtx S_new Δ)
      (.byteArrayType .io (.byteArray bs) (retagVal S_new τ)) := by
  generalize hf : Form.byteArrayType .io (.byteArray bs) τ = fm at h
  cases h with
  | byteArrayTypeIO hk hn hsch =>
    cases hf
    exact .byteArrayTypeIO (rekindWorld_known_iff.mpr hk) (hS1.named_retag hn)
      (hS1.byteArrayTypeSchema_rekind hsch)
  | _ => cases hf

end Stage1World

/-- Helper: `.constType n us T` implies `(W.decl n).isSome`. -/
theorem derives_constType_decl {W : World} {Δ : Ctx} {n : Std.U32} {us : List Lvl} {T : CVal}
    (h : Derives W Δ (.constType n us T)) : (W.decl n).isSome := by
  cases h with
  | constType hd _ _ _ => simp [hd]

/-- Helper: applying a spine to an `.Opaque` constant neutral preserves the head `.const n us .Opaque`. -/
theorem derives_applySpine_neutral_opaque {W : World} {Δ : Ctx} {n : Std.U32} {us : List Lvl}
    {args xs : List CVal} {r : CVal}
    (h : Derives W Δ (.applySpine (.neutral (.const n us .Opaque) args) xs r)) :
    ∃ args', r = .neutral (.const n us .Opaque) args' := by
  generalize hf : Form.applySpine (.neutral (.const n us .Opaque) args) xs r = fm at h
  induction h generalizing args xs with
  | applySpineNil =>
    cases hf; exact ⟨args, rfl⟩
  | applySpineCons ha _ _ ih2 =>
    cases hf
    cases ha with
    | neutralApp _ => exact ih2 rfl
    | stuckApp hs => cases hs
  | _ => cases hf

/-- Helper: `.vtype g (.neutral (.const n us cls) args) τ` requires `(W.decl n).isSome`. -/
theorem derives_vtype_const_decl {W : World} {Δ : Ctx} {g : Grade} {n : Std.U32} {us : List Lvl}
    {cls : nbe.Class} {args : List CVal} {τ : CVal}
    (h : Derives W Δ (.vtype g (.neutral (.const n us cls) args) τ)) :
    (W.decl n).isSome := by
  generalize hf : Form.vtype g (.neutral (.const n us cls) args) τ = fm at h
  induction h generalizing g cls args τ with
  | vPiIO hpi _ _ => cases hf; cases hpi
  | vNeutral hhd _ _ _ =>
    cases hf
    cases hhd with
    | headConst hd _ _ _ => simp [hd]
  | vtypeVariant htv _ ih =>
    cases hf
    cases htv with
    | neutral hhd _ =>
      cases hhd with
      | const _ _ => exact ih rfl
  | vtypeIOOfFull _ ih =>
    cases hf
    exact ih rfl
  | _ => cases hf

/-- Induction motive for `derives_rekind_stage1`. -/
abbrev RekindMotive (S_new : Std.U32 → Bool) (W : World) (Δ : Ctx) (f : Form) : Prop :=
  Derives (rekindWorld S_new W) (retagCtx S_new Δ) (retagForm S_new f)

/-- **B2-2 Operational Transfer Theorem (`generate_inner`):** under `Stage1AxiomWorld W S_new`
(where every `n ∈ S_new` already has `d.kind = .Axiom`), every Stage-1 `Derives W Δ f` replays in
`rekindWorld S_new W` under tag erasure `retagVal S_new`. -/
theorem derives_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hAx : Stage1AxiomWorld W S_new) {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    RekindMotive S_new W Δ f := by
  have hS1 : Stage1World W S_new := hAx.toStage1World
  let W' := rekindWorld S_new W
  induction h with
  | bound h1 h2 =>
    exact .bound h1 (by simp [retagEnv_cell, h2])
  | free h1 h2 h3 =>
    exact .free (l := retagLocal S_new _) h1 (by simp [retagCtx, retagLocals, h2]) h3
  | sort h1 h2 h3 =>
    subst h3; exact .sort h1 h2 (by simp [retagVal, lvl_under_retag])
  | const h1 h2 h3 h4 =>
    subst h4
    exact .const h1 h2 (hS1.classFits_retag h3) (by simp [retagVal, retagHead, retagSpine, lvl_under_retag])
  | nat h1 => exact .nat h1
  | str h1 => exact .str h1
  | byteArray h1 => exact .byteArray h1
  | lam h1 h2 h3 => exact .lam h1 (agree_retag h2) (retagEnv_restricts h3)
  | pi h1 h2 h3 => exact .pi h1 (agree_retag h2) (retagEnv_restricts h3)
  | app h1 _ _ _ ih1 ih2 ih3 => exact .app h1 ih1 ih2 ih3
  | letE h1 _ _ ih1 ih2 =>
    exact .letE h1 ih1 (by simpa [RekindMotive, retagForm, retagEnv_push] using ih2)
  | proj h1 _ _ ih1 ih2 => exact .proj h1 ih1 ih2
  | beta _ ih =>
    exact .beta (by simpa [RekindMotive, retagForm, retagEnv_push] using ih)
  | @stuckApp _ f _ h1 =>
    exact .stuckApp (by cases f <;> simp [StuckHead, retagVal] at h1 ⊢)
  | neutralApp h1 =>
    dsimp only [RekindMotive, retagForm, retagVal]
    rw [retagSpine_append]
    exact .neutralApp (hS1.neutralApp_retag h1)
  | applySpineNil => exact .applySpineNil
  | applySpineCons _ _ ih1 ih2 => exact .applySpineCons ih1 ih2
  | @ctorProjNever _ c us args n i d p f r h1 h2 h3 h4 h5 =>
    have hfc := hS1.not_new_of_nonInd h1 (by rw [h2]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    have hfn := hS1.noCtorParent _ _ _ _ _ h1 h2
    have h5' : NeverZeroOwner W' n := by
      obtain ⟨d', np, ni, ctors, rec, nst, all, res, idx, isImp, isK, hasProj, hasEta, hasLarge, u, hdn, hkn, hlv, hpos⟩ := h5
      exact ⟨d', np, ni, ctors, rec, nst, all, res, idx, isImp, isK, hasProj, hasEta, hasLarge, u,
        by rw [rekindWorld_decl_false hfn]; exact hdn, hkn, hlv, hpos⟩
    exact .ctorProjNever (by rw [rekindWorld_decl_false hfc]; exact h1) h2
      (by simpa using h3) (by simp [h4]) h5'
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 =>
    have hfc := hS1.not_new_of_nonInd h1 (by rw [h2]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    exact .ctorProjChecked (by rw [rekindWorld_decl_false hfc]; exact h1) h2
      (by simpa using h3) (by simp [h4]) ih1 ih2
  | neutralProj h1 => exact .neutralProj (Stage1World.projStuck_retag h1)
  | strProjBytes h1 h2 h3 h4 h5 =>
    exact .strProjBytes h1 h2 (hS1.stringTypeSchema_rekind h3) h4 h5
  | byteArrayProj h1 _ _ ih1 ih2 => exact .byteArrayProj h1 ih1 ih2
  | byteListNil h1 h2 h3 h4 _ ih =>
    exact .byteListNil (rekindWorld_known_iff.mpr h1) (rekindWorld_known_iff.mpr h2)
      (hS1.named_retag h3) (hS1.named_retag h4) ih
  | byteListCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .byteListCons ih1 (rekindWorld_known_iff.mpr h2) (rekindWorld_known_iff.mpr h3)
      (rekindWorld_known_iff.mpr h4) (hS1.named_retag h5) (hS1.named_retag h6)
      (hS1.named_retag h7) ih2 ih3 ih4 ih5
  | byteArrayData h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    exact .byteArrayData (hS1.byteArrayTypeSchema_rekind h1) (rekindWorld_known_iff.mpr h2)
      (rekindWorld_known_iff.mpr h3) (hS1.named_retag h4) (hS1.named_retag h5) ih1 ih2
  | byteArrayTypeIO h1 h2 h3 =>
    exact .byteArrayTypeIO (rekindWorld_known_iff.mpr h1) (hS1.named_retag h2)
      (hS1.byteArrayTypeSchema_rekind h3)
  | byteArrayTypeFull h1 h2 h3 =>
    exact .byteArrayTypeFull (rekindWorld_known_iff.mpr h1) (hS1.named_retag h2)
      (hS1.byteArrayTypeSchema_rekind h3)
  | stringIO h1 h2 h3 =>
    exact .stringIO (rekindWorld_known_iff.mpr h1) (hS1.named_retag h2)
      (hS1.stringTypeSchema_rekind h3)
  | stringFullSchema h1 h2 h3 =>
    exact .stringFullSchema (rekindWorld_known_iff.mpr h1) (hS1.named_retag h2)
      (hS1.stringTypeSchema_rekind h3)
  | asNatLit _ ih => exact .asNatLit ih
  | asNatZero _ h2 ih => exact .asNatZero ih (rekindWorld_reservedSafe_iff.mpr h2)
  | asNatSucc _ h2 _ ih1 ih2 => exact .asNatSucc ih1 (rekindWorld_reservedSafe_iff.mpr h2) ih2
  | whnfRefl => exact .whnfRefl
  | whnfStep _ _ ih1 ih2 => exact .whnfStep ih1 ih2
  | stepLocal _ _ h3 ih1 ih2 =>
    exact .stepLocal ih1 ih2 (by simp [retagCtx, retagLocals, h3, retagLocal])
  | stepLet _ ih => exact .stepLet ih
  | stepProj _ _ _ ih1 ih2 ih3 => exact .stepProj ih1 ih2 ih3
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 =>
    have hfn := hS1.not_new_of_cls_ne_ind h1 ⟨(fun h => by cases h), (fun h => by cases h)⟩
    exact .stepNative ⟨by rw [rekindWorld_cls_false hfn]; exact h1.1, h1.2⟩ h2 h3
      ih1 ih2 (hS1.nativeResult_retag h6)
  | stepByteSize h1 h2 h3 _ ih =>
    have hfn := hS1.not_new_of_cls_ne_ind h1 ⟨(fun h => by cases h), (fun h => by cases h)⟩
    exact .stepByteSize ⟨by rw [rekindWorld_cls_false hfn]; exact h1.1, h1.2⟩ h2 h3 ih
  | stepByteGet h1 h2 h3 _ _ ih1 ih2 =>
    have hfn := hS1.not_new_of_cls_ne_ind h1 ⟨(fun h => by cases h), (fun h => by cases h)⟩
    exact .stepByteGet ⟨by rw [rekindWorld_cls_false hfn]; exact h1.1, h1.2⟩ h2 h3 ih1 ih2
  | stepSucc h1 h2 h3 h4 h5 _ ih =>
    have hfn := hS1.not_new_of_nonInd h3 (by rw [h4]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h4] at h'; cases h')
    exact .stepSucc h1 ⟨by rw [rekindWorld_cls_false hfn]; exact h2.1, h2.2⟩
      (by rw [rekindWorld_decl_false hfn]; exact h3) h4 h5 ih
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    have hfn := hS1.not_new_of_nonInd h1 (by rw [h2]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    exact .stepDelta (by rw [rekindWorld_decl_false hfn]; exact h1) h2 h3 h4
      (retagEnv_isRoot h5) ih1 ih2
  | @stepIota Δ n us args d np ni nm nmin rules k induct m0 m1 m2 m3 c cus cargs rule cd
      cparent cparams fields σ₀ rhs r h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    have hfn := hS1.not_new_of_nonInd h1 (by rw [h2]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    have hfc := hS1.not_new_of_nonInd h10 (by rw [h11]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h11] at h'; cases h')
    have ih5' : Derives (rekindWorld S_new W) (retagCtx S_new Δ)
        (.iotaCheck k n us ((retagSpine S_new args).take (np.val + nm.val + nmin.val + ni.val))
          (.neutral (.const c cus .Constructor) (retagSpine S_new cargs))) := by
      dsimp only [RekindMotive, retagForm, retagVal, retagHead, retagClass] at ih5
      rw [retagSpine_take] at ih5
      exact ih5
    have ih7' : Derives (rekindWorld S_new W) (retagCtx S_new Δ)
        (.applySpine (retagVal S_new rhs)
          ((retagSpine S_new args).take (np.val + nm.val + nmin.val) ++
            (retagSpine S_new cargs).drop ((retagSpine S_new cargs).length - rule.nfields.val) ++
            (retagSpine S_new args).drop (np.val + nm.val + nmin.val + ni.val + 1))
          (retagVal S_new r)) := by
      simpa [RekindMotive, retagForm, retagSpine_append, retagSpine_take, retagSpine_drop, retagSpine_length] using ih7
    exact .stepIota (by rw [rekindWorld_decl_false hfn]; exact h1) h2 h3
      (by simp [h4]) ih1 ih2 ih3 ih4 h9
      (by rw [rekindWorld_decl_false hfc]; exact h10) h11 h12
      (by simpa using h13) ih5' (retagEnv_isRoot h15) ih6 ih7'
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    have hfmc := hS1.not_new_of_cls_ne_ind h9 ⟨(fun h => by cases h), (fun h => by cases h)⟩
    rcases h1 with rfl | rfl
    · have hfn := hS1.not_new_of_cls_ne_ind h2 ⟨(fun h => by cases h), (fun h => by cases h)⟩
      dsimp only [RekindMotive, retagForm, retagVal, retagHead, retagClass]
      exact .stepQuot (.inl rfl) ⟨by rw [rekindWorld_cls_false hfn]; exact h2.1, h2.2⟩
        (by simp [h3]) ih1
        (by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, retagSpine,
          retagSpine_take] using ih2)
        (by simp [h6]) ih3
        (by simpa [RekindMotive, retagForm, retagSpine_drop] using ih4)
        ⟨by rw [rekindWorld_cls_false hfmc]; exact h9.1, h9.2⟩
    · have hfn := hS1.not_new_of_cls_ne_ind h2 ⟨(fun h => by cases h), (fun h => by cases h)⟩
      dsimp only [RekindMotive, retagForm, retagVal, retagHead, retagClass]
      exact .stepQuot (.inr rfl) ⟨by rw [rekindWorld_cls_false hfn]; exact h2.1, h2.2⟩
        (by simp [h3]) ih1
        (by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, retagSpine,
          retagSpine_take] using ih2)
        (by simp [h6]) ih3
        (by simpa [RekindMotive, retagForm, retagSpine_drop] using ih4)
        ⟨by rw [rekindWorld_cls_false hfmc]; exact h9.1, h9.2⟩
  | iotaPlain => exact .iotaPlain
  | iotaKLike _ ih => exact .iotaKLike ih
  | etaSame => exact .etaSame
  | etaExpand h1 _ ih => exact .etaExpand (fun hc => h1 ((isCtorV_retag_iff S_new _).mp hc)) ih
  | litSame => exact .litSame
  | litNat h1 => exact .litNat (hS1.natCtor_retag h1)
  | checkK => exact .checkK
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    have hfc := hS1.not_new_of_nonInd h5 (by rw [h6]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h6] at h'; cases h')
    exact .checkPositive ih1 ih2 ih3 h4
      (by rw [rekindWorld_decl_false hfc]; exact h5) h6
      (by simpa using h7) ih4
      (by simpa using h9)
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih5)
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => exact .checkFamily ih1 ih2 ih3 ih4 ih5
  | quotPositive h1 h2 h3 _ ih =>
    exact .quotPositive h1 (by simp [h2]) (by simp [h3]) ih
  | quotFamily _ _ _ ih1 ih2 ih3 => exact .quotFamily ih1 ih2 ih3
  | @kCtor Δ induct np m ty i ls ci targs id inp ini ctors rec nst all res idx
      isImp isK hasProj hasEta hasLarge ctor cc c ct dir
      _ _ h3 h4 h5 h6 h7 h8 hsp hvt _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    have hmem : ctor ∈ ctors.val := List.mem_of_head? h7
    have hfi : S_new i = false := by
      cases hsi : S_new i
      · rfl
      · exfalso
        obtain ⟨id', hd', hkind⟩ := hS1.isIndNoCtor i hsi
        rw [h5] at hd'; cases hd'
        rcases hkind with hax | ⟨_, _, ctors', _, _, _, _, _, _, _, _, _, _, hk', hnone⟩
        · rw [h6] at hax; cases hax
        · rw [h6] at hk'; cases hk'
          have hcNone : W.decl ctor = none := hnone ctor hmem
          obtain ⟨cls, hfit, rfl⟩ := h8
          have hcls : cls = .Opaque := by
            rcases hfit with rfl | rfl
            · simp [World.cls, classOf, hcNone]
            · rfl
          subst hcls
          obtain ⟨args', rfl⟩ := derives_applySpine_neutral_opaque hsp
          have hisSome := derives_vtype_const_decl hvt
          rw [hcNone] at hisSome
          simp at hisSome
    exact .kCtor ih1 ih2 h3 (by simpa using h4)
      (by rw [rekindWorld_decl_false hfi]; exact h5) h6 h7
      (hS1.named_retag h8)
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih3)
      ih4 ih5 ih6
  | structEta h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ ih1 ih2 ih3 ih4 =>
    have hmem : _ ∈ _ := List.mem_of_getElem? h7
    have hfi := hS1.not_new_of_ind_ctor_decl h5 h6 hmem (by simp [h8])
    have hfc := hS1.not_new_of_nonInd h8 (by rw [h9]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h9] at h'; cases h')
    exact .structEta (Stage1World.nonrecStructure_rekind hfi h1)
      (etaGrade_retag h2) ih1 ih2
      (by rw [rekindWorld_decl_false hfi]; exact h5) h6 h7
      (by rw [rekindWorld_decl_false hfc]; exact h8) h9
      (by simpa using h10) (hS1.named_retag h11)
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih3) ih4
  | etaFieldsDone => exact .etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 => exact .etaFieldsNext h1 ih1 ih2 ih3
  | instManyNil => exact .instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 =>
    exact .instManyCons ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 =>
    exact .majorPremise ih1 ih2 ih3 ((isPi_retag_iff S_new _).mpr h4) ih4
  | sameFamily _ _ h3 _ ih1 ih2 ih3 => exact .sameFamily ih1 ih2 (by simpa using h3) ih3
  | convArgsNil => exact .convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 => exact .convArgsCons ih1 ih2 ih3
  | convRefl => exact .convRefl
  | convCong _ ih => exact .convCong ih
  | convStepL _ _ _ ih1 ih2 ih3 => exact .convStepL ih1 ih2 ih3
  | convStepR _ _ _ ih1 ih2 ih3 => exact .convStepR ih1 ih2 ih3
  | convWhnfL _ _ _ ih1 ih2 ih3 => exact .convWhnfL ih1 ih2 ih3
  | convWhnfR _ _ _ ih1 ih2 ih3 => exact .convWhnfR ih1 ih2 ih3
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convLam ih1 ih2 ih3 ih4 (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih5 ih6 ih7 ih8
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convPi ((isPi_retag_iff S_new _).mpr h1) ((isPi_retag_iff S_new _).mpr h2) ih1 ih2 ih3 ih4
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8)
      (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h10) ih5 ih6 ih7 ih8
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convPiUnused ((isPi_retag_iff S_new _).mpr h1) ((isPi_retag_iff S_new _).mpr h2)
      (piAvoids_retag h3) (piAvoids_retag h4) ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | convNeutral h1 _ ih => exact .convNeutral (hS1.sameHead_retag h1) ih
  | convProj _ _ _ ih1 ih2 ih3 => exact .convProj ih1 ih2 ih3
  | convStuck _ _ _ ih1 ih2 ih3 => exact .convStuck ih1 ih2 ih3
  | convStrEq h1 h2 => exact .convStrEq h1 h2
  | convNatZero h1 h2 => exact .convNatZero (Stage1World.natZeroV_retag h1) (Stage1World.natZeroV_retag h2)
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    exact .convNatPred (Stage1World.natPredV_retag h1) (Stage1World.natPredV_retag h2) ih1 ih2
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .convProof (fun h => h1 ((isTypeOrLit_retag_iff S_new _).mp h))
      (fun h => h2 ((isTypeOrLit_retag_iff S_new _).mp h)) ih1 ih2 ih3 ih4 ih5
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 =>
    exact .convEta ih1 ih2 ((isPi_retag_iff S_new _).mpr h3) ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h8) (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h10)
      (retagVal_below S_new _ _ h11) (retagVal_below S_new _ _ h12)
      ih7 ih8 ih9 ih10
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 =>
    exact .convEtaR ih1 ih2 ((isPi_retag_iff S_new _).mpr h3) ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h8) (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h10)
      (retagVal_below S_new _ _ h11) (retagVal_below S_new _ _ h12)
      ih7 ih8 ih9 ih10
  | convNatL h1 _ ih => exact .convNatL (hS1.natCtor_retag h1) ih
  | convNatR h1 _ ih => exact .convNatR (hS1.natCtor_retag h1) ih
  | convStructEta _ ih => exact .convStructEta ih
  | convStructEtaR _ ih => exact .convStructEtaR ih
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfi := hS1.not_new_of_ind_ctor_decl h6 h7 (List.mem_of_getElem? h9) (by simp [h10])
    have hfc := hS1.not_new_of_nonInd h10 (by rw [h11]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h11] at h'; cases h')
    exact .convUnit (fun h => h1 ((isTypeV_retag_iff S_new _).mp h))
      (fun h => h2 ((isTypeV_retag_iff S_new _).mp h)) ih1
      (by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, hfi] using ih2)
      (Stage1World.nonrecStructure_rekind hfi h5)
      (by rw [rekindWorld_decl_false hfi]; exact h6) h7 (by simpa using h8) h9
      (by rw [rekindWorld_decl_false hfc]; exact h10) h11 ih3
      (fun hd => by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, hfi] using ih4 hd)
      (fun hd => by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, hfi] using ih5 hd)
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfc := hS1.not_new_of_nonInd h2 (by rw [h3]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h3] at h'; cases h')
    have hfi := hS1.noCtorParent _ _ _ _ _ h2 h3
    exact .etaConv (fun h => h1 ((isTypeV_retag_iff S_new _).mp h))
      (by rw [rekindWorld_decl_false hfc]; exact h2) h3
      (Stage1World.nonrecStructure_rekind hfi h4) (by simpa using h5)
      ih1 ih2 ih3 ih4 (by simpa [RekindMotive, retagForm, retagSpine_drop] using ih5)
  | etaConvFieldsNil => exact .etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 => exact .etaConvFieldsCons ih1 ih2 ih3 ih4
  | etaConvPartial h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfc := hS1.not_new_of_nonInd h2 (by rw [h3]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h3] at h'; cases h')
    have hfi := hS1.noCtorParent _ _ _ _ _ h2 h3
    exact .etaConvPartial (fun h => h1 ((isTypeV_retag_iff S_new _).mp h))
      (by rw [rekindWorld_decl_false hfc]; exact h2) h3
      (Stage1World.nonrecStructure_rekind hfi h4) (by simpa using h5)
      ih1 ih2 ih3 ih4 ih5
  | etaConvUnderStep _ h2 _ h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact .etaConvUnderStep ih1 ((isPi_retag_iff S_new _).mpr h2) ih2
      (retagVal_below S_new _ _ h4) (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih3 ih4 ih5 ih6
  | etaConvUnderDone h1 h2 h3 h4 _ ih1 =>
    have hfc := hS1.not_new_of_nonInd h1 (by rw [h2]; simp) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    have hfi := hS1.noCtorParent _ _ _ _ _ h1 h2
    exact .etaConvUnderDone (by rw [rekindWorld_decl_false hfc]; exact h1) h2
      (Stage1World.nonrecStructure_rekind hfi h3) (by simpa using h4)
      (by simpa [RekindMotive, retagForm, retagSpine_drop] using ih1)
  | spinesNil => exact .spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 =>
    dsimp only [RekindMotive, retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact .spinesApp ih1 ih2 ih3
  | spinesProof _ h2 _ ih1 ih2 =>
    dsimp only [RekindMotive, retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact .spinesProof ih1 (by simpa using h2) (by simpa [RekindMotive, retagForm, retagSpine_length] using ih2)
  | spinesAbsent _ h2 h3 ih =>
    dsimp only [RekindMotive, retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact .spinesAbsent ih (by simpa using h2) (by simpa [retagSpine_length] using hS1.absentArg_retag h3)
  | @sigArg Δ n k d T h1 _ _ ih1 ih2 =>
    exact .sigArg (d := rekindDecl S_new n d) (by simp [rekindWorld, h1])
      (by simpa [RekindMotive, retagForm] using ih1) ih2
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 =>
    exact .teleHere ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3 h5
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    exact .teleNext h1 ih1 ((isPi_retag_iff S_new _).mpr h3) ih2
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih3 ih4
  | congRefl => exact .congRefl
  | congClosure h1 => exact .congClosure (sameClosure_retag h1)
  | congConv _ _ ih1 ih2 => exact .congConv ih1 ih2
  | congOfBody _ ih => exact .congOfBody ih
  | congNeutral h1 _ ih => exact .congNeutral (hS1.sameHead_retag h1) ih
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .congPi ih1 ih2 ih3 ih4 (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih5 ih6 ih7 ih8
  | congArgsNil => exact .congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 => exact .congArgsCons ih1 ih2 ih3
  | congBodyRefl => exact .congBodyRefl
  | congBodyClosure h1 => exact .congBodyClosure (sameClosure_retag h1)
  | congBodyNeutral h1 _ ih => exact .congBodyNeutral (hS1.sameHead_retag h1) ih
  | congBodyProj _ _ _ ih1 ih2 ih3 => exact .congBodyProj ih1 ih2 ih3
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .congBodyLam ih1 ih2 ih3 ih4 (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih5 ih6 ih7 ih8
  | congBodyPi _ ih => exact .congBodyPi ih
  | domLam _ ih => exact .domLam ih
  | domPi _ ih => exact .domPi ih
  | domLamType => exact .domLamType
  | @constType Δ n us d σ₀ T h1 h2 h3 _ ih =>
    exact .constType (d := rekindDecl S_new n d) (by simp [rekindWorld, h1]) (by simpa using h2)
      (retagEnv_isRoot (S_new := S_new) (by simpa using h3))
      (by simpa [RekindMotive, retagForm] using ih)
  | headRigid => exact .headRigid
  | headLoc => exact .headLoc
  | @headConst Δ g n us c d T h1 h2 h3 _ ih =>
    exact .headConst (d := rekindDecl S_new n d) (by simp [rekindWorld, h1]) (by simpa using h2)
      (fun hg => ⟨fun hu => (rekindDecl_safe S_new n d).mpr ((h3 hg).1 hu), (h3 hg).2⟩) ih
  | headProj _ _ ih1 ih2 => exact .headProj ih1 ih2
  | headStuck _ ih => exact .headStuck ih
  | headLet => exact .headLet
  | inferBound h1 h2 _ ih => exact .inferBound h1 (by simp [retagEnv_cell, h2]) ih
  | @inferFree Δ g σ e i lid l h1 h2 h3 =>
    exact .inferFree (lid := lid) (l := retagLocal S_new l) h1 (by simp [retagCtx, retagLocals, h2]) h3
  | inferSort h1 h2 h3 =>
    dsimp only [RekindMotive, retagForm, retagVal]
    rw [← lvl_under_retag S_new]
    exact .inferSort h1 h2 (fun hg => ⟨by simpa [lvl_under_retag] using (h3 hg).1,
      fun hns => rekindWorld_levelUsesOnly_iff.mpr ((h3 hg).2 (by simpa using hns))⟩)
  | @inferConst Δ g σ e n us ls d T h1 h2 h3 h4 h5 _ ih =>
    exact .inferConst (d := rekindDecl S_new n d) h1 h2 (by simp [rekindWorld, h3]) (by simpa using h4)
      (fun hg => ⟨fun hu => (rekindDecl_safe S_new n d).mpr ((h5 hg).1 hu),
        by simpa [lvl_under_retag] using (h5 hg).2.1,
        fun hns j hj => rekindWorld_levelUsesOnly_iff.mpr ((h5 hg).2.2 (by simpa using hns) j hj)⟩)
      (by simpa [RekindMotive, retagForm, lvl_under_retag] using ih)
  | inferNat h1 h2 h3 =>
    exact .inferNat h1 (rekindWorld_reservedSafe_iff.mpr h2) (hS1.named_retag h3)
  | inferStr h1 _ ih => exact .inferStr h1 ih
  | inferByteArray h1 _ ih => exact .inferByteArray h1 ih
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 =>
    exact .appIOUses h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) ih3 ih4
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 =>
    exact .appIOAvoids h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) (piAvoids_retag h5) ih3
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .appFullUses h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) ih3 ih4 ih5 ih6 ih7 ih8
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .appFullAvoids h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) ih3 ih4 ih5 ih6
      (piAvoids_retag h9) ih7
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .appFullLamClosed h1 h2 ih1 ih2 ih3 (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4)
      ih5 ih6 ih7 (retagVal_below S_new _ _ h12)
  | inferAgree h1 h2 _ ih => exact .inferAgree (agree_retag h1) (retagEnv_restricts h2) ih
  | lamIO h1 _ h3 h4 ih => exact .lamIO h1 ih (agree_retag h3) (retagEnv_restricts h4)
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    exact .lamFull h1 ih1 ih2 ih3 (retagEnv_below S_new _ _ h5) (retagVal_below S_new _ _ h6)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4) (agree_retag h8) (retagEnv_restricts h9)
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .inferPi h1 ih1 ih2 ih3 (retagEnv_below S_new _ _ h5) (retagVal_below S_new _ _ h6)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4) ih5
  | letIO h1 _ _ ih1 ih2 =>
    exact .letIO h1 ih1 (by simpa [RekindMotive, retagForm, retagEnv_push] using ih2)
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    simp only [RekindMotive, retagForm] at ih8
    split at ih8
    · exact .letFull (wrapped := true) h1 ih1 ih2 ih3 ih4 ih5 ih6 ih7 (by
        simpa [retagEnv_push, retagVal, retagHead, retagSpine] using ih8)
    · exact .letFull (wrapped := false) h1 ih1 ih2 ih3 ih4 ih5 ih6 ih7 (by
        simpa [retagEnv_push] using ih8)
  | inferProj h1 _ _ _ ih1 ih2 ih3 => exact .inferProj h1 ih1 ih2 ih3
  | ioOfFull _ ih => exact .ioOfFull ih
  | vSortIO => exact .vSortIO
  | vSortFull h1 => exact .vSortFull h1
  | vNat h1 h2 => exact .vNat (rekindWorld_reservedSafe_iff.mpr h1) (hS1.named_retag h2)
  | vStr _ ih => exact .vStr ih
  | vByteArray _ ih => exact .vByteArray ih
  | vLamIO _ ih => exact .vLamIO ih
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 =>
    exact .vLamFull ih1 ih2 ih3 (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4)
  | vPiIO h1 _ ih => exact .vPiIO ((isPi_retag_iff S_new _).mpr h1) ih
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .vPiFull ih1 ih2 ih3 (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4) ih5
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .vLamTypeFull ih1 ih2 (retagVal_below S_new _ _ h3) (retagEnv_below S_new _ _ h4) ih3 ih4 ih5
  | vNeutral _ _ ih1 ih2 => exact .vNeutral ih1 ih2
  | vtypeVariant h1 _ ih => exact .vtypeVariant (hS1.tagRel_retag h1) ih
  | vtypeIOOfFull _ ih => exact .vtypeIOOfFull ih
  | spineNil => exact .spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 =>
    exact .spineAppIO ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 (by simpa [RekindMotive, retagForm] using ih3)
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .spineAppFull ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3 ih4 ih5 ih6
      (by simpa [RekindMotive, retagForm] using ih7)
  | instPi _ ih => exact .instPi (by simpa [RekindMotive, retagForm, retagEnv_push] using ih)
  | instLamType _ ih => exact .instLamType (by simpa [RekindMotive, retagForm, retagEnv_push] using ih)
  | levelSort _ ih => exact .levelSort ih
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .levelPi ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih4 ih5
  | levelNeutral _ _ _ ih1 ih2 ih3 => exact .levelNeutral ih1 ih2 ih3
  | propSort _ ih => exact .propSort ih
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    exact .propPi ih1 ((isPi_retag_iff S_new _).mpr h2) ih2
      (retagVal_below S_new _ _ h4) (retagVal_below S_new _ _ h5) ih3 ih4
  | propYes _ _ _ h4 ih1 ih2 ih3 => exact .propYes ih1 ih2 ih3 h4
  | propNo _ _ _ h4 ih1 ih2 ih3 => exact .propNo ih1 ih2 ih3 h4
  | @projType Δ g s st n i τ ls cs sargs d params indices ctors rec nst all res idx
      isImp isK hasEta hasLarge ctor T0 T1 T2 P _ h2 hs h3 h4 h5 hct _ _ _ h10 _
      ih1 ih2 ih3 ih4 ih5 ih6 =>
    have hmem : ctor ∈ ctors.val := by rw [h4]; exact List.mem_cons_self ..
    have hfn := hS1.not_new_of_ind_ctor_decl h2 h3 hmem (derives_constType_decl hct)
    exact .projType ih1 (by rw [rekindWorld_decl_false hfn]; exact h2) hs h3 h4
      ⟨h5.1, by simpa using h5.2⟩ ih2
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih3)
      ih4 ih5 ((isPi_retag_iff S_new _).mpr h10) ih6
  | projFieldsDone => exact .projFieldsDone
  | projFieldsUses h1 _ h3 _ _ _ ih1 ih2 ih3 ih4 =>
    exact .projFieldsUses h1 ih1 ((isPi_retag_iff S_new _).mpr h3) ih2 ih3 ih4
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    exact .projFieldsAvoids h1 ih1 ((isPi_retag_iff S_new _).mpr h3) (piAvoids_retag h4) ih2 ih3
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 => exact .checkValueBase ih1 ih2 ih3 ih4
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 =>
    exact .checkValueLamSame h1 h2 ih1 (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih2)
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .checkValueLamDiff h1 h2 h3 ih1 ih2 ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h10) (retagVal_below S_new _ _ h11)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih7)
  | unitLikePi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    exact .unitLikePi ih1 ((isPi_retag_iff S_new _).mpr h2) ih2
      (retagVal_below S_new _ _ h4) (retagVal_below S_new _ _ h5) ih3 ih4
  | @unitLikeStruct Δ T induct ls cls sp params ctor cty T0 _ h2 h3 hct _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨_, d, np, ni, ctors, rec, nst, all, res, idx, isImp, isK, hasProj, hasLarge, hd, hk, _, hctors⟩ := id h2
    have hmem : ctor ∈ ctors.val := by rw [hctors]; exact List.mem_cons_self ..
    have hfi := hS1.not_new_of_ind_ctor_decl hd hk hmem (derives_constType_decl hct)
    exact .unitLikeStruct ih1 (Stage1World.unitLikeStructure_rekind hfi h2)
      (by simpa using h3) ih2 ih3 ih4
  | @unitFieldsEnd Δ T cn ls sp _ hcls ih1 =>
    have hfn := hAx.not_new_of_cls_ind hcls
    exact .unitFieldsEnd (by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, hfn] using ih1)
      ⟨by rw [rekindWorld_cls_false hfn]; exact hcls.1, hcls.2⟩
  | unitFieldsProp _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .unitFieldsProp ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih4 ih5
  | unitFieldsUnit _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .unitFieldsUnit ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih4 ih5
  | convUnitLike h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .convUnitLike (fun h => h1 ((isTypeV_retag_iff S_new _).mp h))
      (fun h => h2 ((isTypeV_retag_iff S_new _).mp h)) ih1 ih2 ih3 ih4 ih5
  | partialRecBase h1 _ _ _ ih1 ih2 ih3 =>
    subst h1
    exact .partialRecBase rfl ih1 ih2 ih3
  | partialRecStep _ h2 _ h4 _ _ _ _ h9 h10 h11 h12 h13 h14 h15 h16 _ _ _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 =>
    exact .partialRecStep ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ((isPi_retag_iff S_new _).mpr h4)
      ih3 ih4 ih5 ih6
      (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h10)
      (retagVal_below S_new _ _ h11) (retagVal_below S_new _ _ h12)
      (retagVal_below S_new _ _ h13) (retagVal_below S_new _ _ h14)
      (retagVal_below S_new _ _ h15) (retagVal_below S_new _ _ h16)
      ih7 ih8 ih9 ih10 ih11 ih12 ih13
  | convPartialRec _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact .convPartialRec ih1 ih2 ih3 ih4

/-! #### `Replays`, `ConvReplays`, and `WhnfCert` wrappers for `Stage1AxiomWorld` -/

private theorem oframe_retag_pre {S_new : Std.U32 → Bool} {T : LocalTable} {Δ Δ' : Ctx}
    (hf : OFrame (retagLocalTable S_new T) (retagCtx S_new Δ) (.dependent (retagCtx S_new Δ).context) Δ') :
    OFrame T Δ (.dependent Δ.context) { Δ' with locals := T Δ'.context } ∧
    retagCtx S_new { Δ' with locals := T Δ'.context } = Δ' := by
  refine ⟨⟨fun _ => rfl, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩, ?_⟩
  cases Δ' with | mk dep ps sc u pa locs ctx =>
  simp only [retagCtx]
  congr 1
  funext i
  exact (hf.1 i).symm

theorem replays_infer_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hAx : Stage1AxiomWorld W S_new) {T : LocalTable} {Δ : Ctx} {g : Grade} {σ : CEnv} {e : Std.U32} {τ : CVal}
    (h : Replays W T Δ (.infer g σ e τ)) :
    Replays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (.infer g (retagEnv S_new σ) e (retagVal S_new τ)) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  have hd : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
      (.infer g (retagEnv S_new σ) e (retagVal S_new τ)) := derives_rekind_stage1 hAx (h _ hf0)
  rw [heq] at hd
  exact hd

theorem replays_whnf_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hAx : Stage1AxiomWorld W S_new) {T : LocalTable} {Δ : Ctx} {v r : CVal}
    (h : Replays W T Δ (.whnf v r)) :
    Replays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (.whnf (retagVal S_new v) (retagVal S_new r)) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  have hd : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
      (.whnf (retagVal S_new v) (retagVal S_new r)) := derives_rekind_stage1 hAx (h _ hf0)
  rw [heq] at hd
  exact hd

theorem replays_eval_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hAx : Stage1AxiomWorld W S_new) {T : LocalTable} {Δ : Ctx} {σ : CEnv} {e : Std.U32} {v : CVal}
    (h : Replays W T Δ (.eval σ e v)) :
    Replays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (.eval (retagEnv S_new σ) e (retagVal S_new v)) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  have hd : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
      (.eval (retagEnv S_new σ) e (retagVal S_new v)) := derives_rekind_stage1 hAx (h _ hf0)
  rw [heq] at hd
  exact hd

theorem convReplays_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hAx : Stage1AxiomWorld W S_new) {T : LocalTable} {Δ : Ctx} {a b : CVal}
    (h : ConvReplays W T Δ a b) :
    ConvReplays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (retagVal S_new a) (retagVal S_new b) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  rcases h _ hf0 with hd | hd
  · left
    have hd' : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
        (.conv (retagVal S_new a) (retagVal S_new b)) := derives_rekind_stage1 hAx hd
    rw [heq] at hd'; exact hd'
  · right
    have hd' : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
        (.conv (retagVal S_new b) (retagVal S_new a)) := derives_rekind_stage1 hAx hd
    rw [heq] at hd'; exact hd'

theorem whnfCert_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hAx : Stage1AxiomWorld W S_new) {T : LocalTable} {Δ : Ctx} {e w : Std.U32}
    (h : WhnfCert W T Δ e w) :
    WhnfCert (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ) e w := by
  obtain ⟨τe, ue, τw, uw, a, b, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨retagVal S_new τe, ue, retagVal S_new τw, uw, retagVal S_new a, retagVal S_new b,
    replays_infer_rekind_stage1 hAx h1,
    replays_whnf_rekind_stage1 hAx h2,
    replays_infer_rekind_stage1 hAx h3,
    replays_whnf_rekind_stage1 hAx h4,
    replays_eval_rekind_stage1 hAx h5,
    replays_eval_rekind_stage1 hAx h6,
    convReplays_rekind_stage1 hAx h7⟩


/-! ### 3. Stage-1 Soundness Bridge (`NewHeadsAreAxioms` & `derives_rekind_sound`) -/

/-- Binding-table predicate asserting that every newly declared former `cn ∈ S_new` resolved by `B`
maps to an actual `.const .axiom` coordinate in the logical environment. -/
abbrev NewHeadsAreAxioms (S_new : Std.U32 → Bool) : BindingPred :=
  fun B => ∀ cn occ rc, S_new cn = true → B.resolve cn = some occ → B.coord occ = some rc →
    ∃ (nl : Nat) (η : Head _ (.const .axiom nl)), rc = .const .axiom nl η

open CoherentShape CodeAssignment Presheaf in
private theorem rawApplication_bot {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {Γ₁ : CtxCat E ℓ}
    (Q : Set (Tm_ Γ₁)) (X : RawValue Γ₁) :
    CoherentShape.rawApplication (⊥ : RawValue Γ₁) Q X = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro Γ₂ σ y hy
  rcases (CoherentShape.mem_rawApplication (⊥ : RawValue Γ₁) Q X σ y).mp hy with
    hle | ⟨label, _, u, x, hu, _, hy'⟩
  · exact (ΩLower.mem_bot σ y).mpr hle
  · have huBot : u ≤ ⊥ := (ΩLower.mem_bot σ u).mp hu
    have hprBot : principalIdeal u = ⊥ :=
      le_bot_iff.mp (ΩLower.principal_le_iff.mpr ((ΩLower.mem_bot (𝟙 Γ₂) u).mpr huBot))
    rw [hprBot, CoherentShape.application_bot] at hy'
    exact (ΩLower.mem_bot σ y).mpr ((ΩIdeal.mem_bot (𝟙 Γ₂) y).mp hy')

open CoherentShape CodeAssignment Presheaf in
private theorem rawInterpret_applyArgs_const_axiom_bot {ζ : Sigs} {E : Env ζ} {ℓ nl : Nat}
    {Γ₁ : CtxCat E ℓ} {D : CodeAssignment E ℓ}
    (η : Head ζ (.const .axiom nl)) (ls : Fin nl → Level ℓ)
    (sp' : List (Expr ζ ℓ Γ₁.as.len)) :
    ∀ {Γ₂ : CtxCat E ℓ} (σ : Γ₂ ⟶ Γ₁) (ρ : RawValuation Γ₂),
      (rawInterpret D Γ₁ (applyArgs (.const η ls) sp')).app _ σ.op ρ = ⊥ := by
  induction sp' using List.reverseRecOn with
  | nil =>
    intro Γ₂ σ ρ
    simp only [applyArgs, List.foldl_nil, rawInterpret_const_axiom]
    rfl
  | append_singleton init a ih =>
    intro Γ₂ σ ρ
    rw [Layered.Nbe.Sound.applyArgs_append]
    change (rawInterpret D Γ₁ (.app (applyArgs (.const η ls) init) a)).app _ σ.op ρ = ⊥
    rw [rawInterpret_app, RawFamily.application_value, ih σ ρ]
    exact rawApplication_bot _ _

open CoherentShape CodeAssignment Presheaf in
/-- An axiom-headed application spine cannot be type-equal to a `Π`-type. -/
theorem typeEq_axiom_apps_ne_forallE {ζ : Sigs} {E : Env ζ} {ℓ n nl : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {η : Head ζ (.const .axiom nl)} {ls : Fin nl → Level ℓ}
    {sp' : List (Expr ζ ℓ n)} {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ applyArgs (.const η ls) sp' ≡ .forallE D B typ) : False := by
  have ⟨_, hr⟩ := h.right
  have ⟨⟨_, ht₁⟩, ⟨_, ht₁'⟩⟩ := hr.forallE_inv
  have hp : (piAtom (Ty.pairOfTyping (⟨Γ, hΓ⟩ : CtxCat E ℓ).as ht₁ ht₁') ∈
      ((rawInterpret (piLimit E ℓ) (⟨Γ, hΓ⟩ : CtxCat E ℓ) (.forallE D B)).app _ (𝟙 _).op
        fun _ ↦ ⊥).app (𝟙 _)) := by
    rw [rawInterpret_forallE _ ht₁ ht₁', RawFamily.mem_piAtom_pi_value_iff]
    simp
  have hbot := rawInterpret_applyArgs_const_axiom_bot
    (Γ₁ := (⟨Γ, hΓ⟩ : CtxCat E ℓ)) (D := piLimit E ℓ) η ls sp' (𝟙 _) (fun _ => ⊥)
  rw [← h.rawInterpret_eq hΓ hE, hbot] at hp
  have hle : (piAtom (Ty.pairOfTyping (⟨Γ, hΓ⟩ : CtxCat E ℓ).as ht₁ ht₁') :
      CoherentShape (⟨Γ, hΓ⟩ : CtxCat E ℓ)) ≤ ⊥ :=
    (ΩLower.mem_bot (𝟙 _) _).mp hp
  exact nomatch CoherentShape.le_bot_iff.mp hle

/-- Soundness of `Derives.unitFieldsEnd` when the target head `cn ∈ S_new` has been re-kinded to
`.Opaque` and `L.B` satisfies `NewHeadsAreAxioms S_new`. -/
theorem sound_unitFieldsEnd_axiom {W : World} {S_new : Std.U32 → Bool} {g : GenContextC} {Δ : Ctx}
    {T : CVal} {cn : Std.U32} {ls : List Lvl} {sp : List CVal}
    (hsn : S_new cn = true)
    (ihWhnf : SoundnessMotiveP (NewHeadsAreAxioms S_new) W g Δ
      (.whnf T (.neutral (.const cn ls .Opaque) sp))) :
    SoundnessMotiveP (NewHeadsAreAxioms S_new) W g Δ (.unitFields T) := by
  intro L hL d n Γ ρ f' T' args' D B hΓ hρ hloc hTB hTRep hf happ
  have ⟨uT, hTSort⟩ := hf.regular
  obtain ⟨_, neu', hneuRep, hTneu⟩ :=
    ihWhnf.2 L hL d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTSort⟩
  have hTneu' := hTneu (.sort uT) hTSort
  have hfPi : ∃ D₁ B₁, L.E[Γ] ⊢ f' : .forallE D₁ B₁ := by
    cases args' with
    | nil => exact ⟨D, B, happ⟩
    | cons a' rest' =>
      have happ' : L.E[Γ] ⊢ applyArgs (.app f' a') rest' : .forallE D B := happ
      obtain ⟨⟨_, hfa⟩, _⟩ := Layered.Nbe.Sound.applyArgs_typed_parts happ'
      obtain ⟨D₁, B₁, hf1, _, _⟩ := Defeq.app_inv hfa
      exact ⟨D₁, B₁, hf1⟩
  obtain ⟨D₁, B₁, hf1⟩ := hfPi
  have hTPi : L.E[Γ] ⊢ T' ≡ .forallE D₁ B₁ typ := Defeq.uniqTy L.hE hΓ hf hf1
  cases hneuRep with
  | @neutral _ _ hind' sp' hIndHead _ _ =>
    cases hIndHead with
    | @const _ _ _ occI rcI lvList tI hresI hcoI _ hdenI =>
      obtain ⟨nl, η, rfl⟩ := hL.pred cn occI rcI hsn hresI hcoI
      simp only [Leap.EndStatement.denoteCoord, Option.map_eq_some_iff] at hdenI
      obtain ⟨lsFun, _, rfl⟩ := hdenI
      have hAxPi : L.E[Γ] ⊢ applyArgs (.const η lsFun) sp' ≡ .forallE D₁ B₁ typ := by
        simpa [Expr.wkClosed_const] using (TypeEq.ofDefEq hTneu'.symm).trans hTPi
      exact False.elim (typeEq_axiom_apps_ne_forallE L.hE hΓ hAxPi)

private theorem motive_cast {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {f₁ f₂ : Form} (h : f₁ = f₂) (m : SoundnessMotiveP BInv W g Δ f₁) :
    SoundnessMotiveP BInv W g Δ f₂ := h ▸ m

private theorem retagEnv_push_rigid (S_new : Std.U32 → Bool) (σ : CEnv) (k : Nat) (d : CVal) :
    retagEnv S_new (σ.push (.rigidVar k d)) = (retagEnv S_new σ).push (.rigidVar k (retagVal S_new d)) :=
  retagEnv_push S_new σ (.rigidVar k d)

private theorem Stage1World.not_new_of_ctor {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {n : Std.U32} {d : DeclInfo} {p f : Std.Usize} {parent : Std.U32}
    (hd : W.decl n = some d) (hk : d.kind = .Constructor parent p f) : S_new n = false :=
  hS1.not_new_of_nonInd hd (by rw [hk]; intro h; cases h) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; rw [hk] at h; cases h)

private theorem Stage1World.not_new_of_def {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {n : Std.U32} {d : DeclInfo} {v : Std.U32} {h : env.Hints}
    (hd : W.decl n = some d) (hk : d.kind = .Definition v h) : S_new n = false :=
  hS1.not_new_of_nonInd hd (by rw [hk]; intro h; cases h) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; rw [hk] at h; cases h)

private theorem Stage1World.not_new_of_rec {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {n : Std.U32} {d : DeclInfo} {np ni nm nmin : Std.Usize}
    {rules : alloc.vec.Vec env.Rule} {k : Bool} {ind : Std.U32}
    (hd : W.decl n = some d) (hk : d.kind = .Recursor np ni nm nmin rules k ind) : S_new n = false :=
  hS1.not_new_of_nonInd hd (by rw [hk]; intro h; cases h) (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; rw [hk] at h; cases h)

private theorem retagClass_inductive_false {S_new : Std.U32 → Bool} {n : Std.U32}
    (h : S_new n = false) : retagClass S_new n .Inductive = .Inductive := by
  dsimp only [retagClass]; rw [h]; rfl

private theorem Stage1World.classIs_rekind {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {n : Std.U32} {c : nbe.Class}
    (hc : W.ClassIs n c) (hne : c ≠ .Inductive ∧ c ≠ .Opaque) :
    (rekindWorld S_new W).ClassIs n c :=
  ⟨by rw [rekindWorld_cls_false (hS1.not_new_of_cls_ne_ind hc hne)]; exact hc.1, hc.2⟩

private theorem derives_apply_neutral_const_eq {W : World} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {c : nbe.Class} {args : List CVal} {v r : CVal}
    (h : Derives W Δ (.apply (.neutral (.const n us c) args) v r)) :
    r = .neutral (.const n us c) (args ++ (v :: List.nil)) := by
  generalize hf : Form.apply (.neutral (.const n us c) args) v r = fm at h
  cases h with
  | neutralApp _ => cases hf; rfl
  | stuckApp hs => cases hf; cases hs
  | _ => cases hf

private theorem Stage1World.not_new_of_kCtor_head {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {Δ : Ctx} {i ctor : Std.U32} {ls : List Lvl}
    {id : DeclInfo} {inp ini : Std.Usize} {ctors : alloc.vec.Vec Std.U32}
    {rec : Bool} {nst : Std.Usize} {all : alloc.vec.Vec Std.U32} {res idx : Std.U32}
    {isImp isK hasProj hasEta hasLarge : Bool} {cc c ct : CVal} {args : List CVal}
    (h5 : W.decl i = some id)
    (h6 : id.kind = .Inductive inp ini ctors rec nst all res idx isImp isK hasProj hasEta hasLarge)
    (h7 : ctors.val.head? = some ctor)
    (h8 : W.Named ctor ls cc)
    (hsp : Derives W Δ (.applySpine cc args c))
    (hvt : Derives W Δ (.vtype .io c ct)) : S_new i = false := by
  have hmem : ctor ∈ ctors.val := List.mem_of_head? h7
  cases hsi : S_new i
  · rfl
  · exfalso
    obtain ⟨id', hd', hkind⟩ := hS1.isIndNoCtor i hsi
    rw [h5] at hd'; cases hd'
    rcases hkind with hax | ⟨_, _, ctors', _, _, _, _, _, _, _, _, _, _, hk', hnone⟩
    · rw [h6] at hax; cases hax
    · rw [h6] at hk'; cases hk'
      have hcNone : W.decl ctor = none := hnone ctor hmem
      obtain ⟨cls, hfit, rfl⟩ := h8
      have hcls : cls = .Opaque := by
        rcases hfit with rfl | rfl
        · simp only [World.cls, classOf, hcNone]
        · rfl
      subst hcls
      obtain ⟨args', rfl⟩ := derives_applySpine_neutral_opaque hsp
      have hisSome := derives_vtype_const_decl hvt
      rw [hcNone] at hisSome
      cases hisSome

private theorem Stage1World.unitLikeStructure_rekind_of_constType {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {Δ : Ctx} {induct ctor : Std.U32} {params : Nat}
    {ls : List Lvl} {cty : CVal}
    (h2 : UnitLikeStructure W induct params ctor)
    (hct : Derives W Δ (.constType ctor ls cty)) :
    UnitLikeStructure (rekindWorld S_new W) induct params ctor := by
  obtain ⟨_, d, np, ni, ctors, rec, nst, all, res, idx, isImp, isK, hasProj, hasLarge, hd, hk, _, hctors⟩ := id h2
  have hmem : ctor ∈ ctors.val := by rw [hctors]; exact List.mem_cons_self ..
  exact Stage1World.unitLikeStructure_rekind
    (hS1.not_new_of_ind_ctor_decl hd hk hmem (derives_constType_decl hct)) h2

/-- **Stage-1 Re-kinded Soundness Theorem (`generate_inner` and `generate_nested`):** under
`Stage1World W S_new` and `GenKnownMatch (rekindWorld S_new W) g`, every `Derives W Δ f` satisfies
`SoundnessMotiveP (NewHeadsAreAxioms S_new)` in `rekindWorld S_new W` under tag erasure
`retagForm S_new`. -/
theorem derives_rekind_sound {W : World} {S_new : Std.U32 → Bool} {g : GenContextC}
    (hS1 : Stage1World W S_new) (hkm : GenKnownMatch (rekindWorld S_new W) g)
    {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    SoundnessMotiveP (NewHeadsAreAxioms S_new) (rekindWorld S_new W) g
      (retagCtx S_new Δ) (retagForm S_new f) := by
  induction h with
  | bound h1 h2 => exact Layered.Nbe.Sound.sound_bound h1 (by rw [retagEnv_cell, h2]; rfl)
  | free h1 h2 h3 =>
    exact Layered.Nbe.Sound.sound_free (l := retagLocal S_new _) h1
      (by dsimp only [retagCtx, retagLocals]; rw [h2]; rfl) h3
  | sort h1 h2 h3 =>
    subst h3
    exact Layered.Nbe.Sound.sound_sort h1 h2 (by change CVal.sort _ = CVal.sort _; rw [lvl_under_retag])
  | @const _ σ _ n _ ls c _ h1 h2 _ h4 =>
    subst h4
    exact Layered.Nbe.Sound.sound_const (c := retagClass S_new n c) h1 h2
      (by change CVal.neutral (.const n (ls.map (·.under σ)) _) List.nil = CVal.neutral (.const n (ls.map (·.under (retagEnv S_new σ))) _) List.nil; rw [List.map_congr_left fun u _ => (lvl_under_retag S_new u σ).symm])
  | nat h1 => exact Layered.Nbe.Sound.sound_nat h1
  | str h1 => exact Layered.Nbe.Sound.sound_str h1
  | byteArray h1 => exact Layered.Nbe.Sound.sound_byteArray h1
  | lam h1 h2 h3 => exact Layered.Nbe.Sound.sound_lam h1 (agree_retag h2) (retagEnv_restricts h3)
  | pi h1 h2 h3 => exact Layered.Nbe.Sound.sound_pi h1 (agree_retag h2) (retagEnv_restricts h3)
  | app h1 _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_app h1 ih1 ih2 ih3
  | letE h1 _ _ ih1 ih2 =>
    exact Layered.Nbe.Sound.sound_letE h1 ih1 (motive_cast (congrArg (fun σ => Form.eval σ _ _) (retagEnv_push S_new _ _)) ih2)
  | proj h1 _ _ ih1 ih2 => exact Layered.Nbe.Sound.sound_proj h1 ih1 ih2
  | beta _ ih => exact Layered.Nbe.Sound.sound_beta (motive_cast (congrArg (fun σ => Form.eval σ _ _) (retagEnv_push S_new _ _)) ih)
  | stuckApp _ => exact Layered.Nbe.Sound.sound_stuckApp
  | neutralApp _ =>
    exact motive_cast (congrArg (fun s => Form.apply _ _ (.neutral _ s)) (retagSpine_append S_new _ _).symm)
      Layered.Nbe.Sound.sound_neutralApp
  | applySpineNil => exact Layered.Nbe.Sound.sound_applySpineNil
  | applySpineCons _ _ ih1 ih2 => exact Layered.Nbe.Sound.sound_applySpineCons ih1 ih2
  | ctorProjNever h1 h2 h3 h4 _ =>
    have hfc := hS1.not_new_of_ctor h1 h2
    exact Layered.Nbe.Sound.sound_ctorProj (by rw [rekindWorld_decl_false hfc]; exact h1) h2
      (by rw [retagSpine_length]; exact h3) (by rw [retagSpine_getElem?, h4]; rfl)
  | ctorProjChecked h1 h2 h3 h4 _ _ _ _ =>
    have hfc := hS1.not_new_of_ctor h1 h2
    exact Layered.Nbe.Sound.sound_ctorProj (by rw [rekindWorld_decl_false hfc]; exact h1) h2
      (by rw [retagSpine_length]; exact h3) (by rw [retagSpine_getElem?, h4]; rfl)
  | neutralProj _ => exact Layered.Nbe.Sound.sound_neutralProj
  | strProjBytes h1 h2 h3 h4 h5 =>
    exact Layered.Nbe.Sound.sound_strProjBytes h1 h2 (hS1.stringTypeSchema_rekind h3) h4 h5
  | byteArrayProj h1 d1 _ _ ih2 =>
    exact Layered.Nbe.Sound.sound_byteArrayProj h1 (hS1.retag_derives_byteArrayTypeIO d1) ih2
  | byteListNil h1 h2 h3 h4 d1 _ =>
    rcases h4 with ⟨clsNi, hfitNi, rfl⟩
    exact Layered.Nbe.Sound.sound_byteListNil hkm (rekindWorld_known_iff.mpr h1)
      (rekindWorld_known_iff.mpr h2) (hS1.named_retag h3)
      ⟨retagClass S_new _ clsNi, hS1.classFits_retag hfitNi, rfl⟩
      (hS1.retag_derives_apply_neutral d1)
  | @byteListCons _ _ _ _ co _ u8C _ _ _ C1 Bv P _ _ h2 h3 h4 h5 h6 h7 d2 d3 d4 d5 ih1 _ _ _ _ =>
    rcases h6 with ⟨clsCo, hfitCo, rfl⟩
    rcases h7 with ⟨clsOn, hfitOn, rfl⟩
    have hC1 := derives_apply_neutral_const_eq d2
    subst hC1
    have hP := derives_apply_neutral_const_eq d4
    subst hP
    exact Layered.Nbe.Sound.sound_byteListCons hkm ih1
      (rekindWorld_known_iff.mpr h2) (rekindWorld_known_iff.mpr h3) (rekindWorld_known_iff.mpr h4)
      (hS1.named_retag h5)
      ⟨retagClass S_new _ clsCo, hS1.classFits_retag hfitCo, rfl⟩
      ⟨retagClass S_new _ clsOn, hS1.classFits_retag hfitOn, rfl⟩
      (hS1.retag_derives_apply_neutral d2)
      (hS1.retag_derives_apply_neutral d3)
      (hS1.retag_derives_apply_neutral d4)
      (hS1.retag_derives_apply_neutral d5)
  | byteArrayData _ h2 h3 h4 h5 _ d2 ih1 _ =>
    rcases h5 with ⟨clsMk, hfitMk, rfl⟩
    exact Layered.Nbe.Sound.sound_byteArrayData hkm
      (rekindWorld_known_iff.mpr h2) (rekindWorld_known_iff.mpr h3)
      (hS1.named_retag h4)
      ⟨retagClass S_new _ clsMk, hS1.classFits_retag hfitMk, rfl⟩
      ih1 (hS1.retag_derives_applySpine_neutral d2)
  | @byteArrayTypeIO Δ bs _ _ h1 h2 h3 =>
    have hf := Layered.Nbe.Sound.sound_byteArrayTypeFull (BInv := NewHeadsAreAxioms S_new) (Δ := retagCtx S_new Δ) (bs := bs)
      hkm (rekindWorld_known_iff.mpr h1) (hS1.named_retag h2) (hS1.byteArrayTypeSchema_rekind h3)
    exact ⟨hf.1, hf.2.1, fun h => nomatch h⟩
  | byteArrayTypeFull h1 h2 h3 =>
    exact Layered.Nbe.Sound.sound_byteArrayTypeFull hkm (rekindWorld_known_iff.mpr h1)
      (hS1.named_retag h2) (hS1.byteArrayTypeSchema_rekind h3)
  | @stringIO Δ _ _ _ h1 h2 h3 =>
    have hf := Layered.Nbe.Sound.sound_stringFullSchema (BInv := NewHeadsAreAxioms S_new) (Δ := retagCtx S_new Δ)
      hkm (rekindWorld_known_iff.mpr h1) (hS1.named_retag h2) (hS1.stringTypeSchema_rekind h3)
    exact ⟨hf.1, hf.2.1, fun h => nomatch h⟩
  | stringFullSchema h1 h2 h3 =>
    exact Layered.Nbe.Sound.sound_stringFullSchema hkm (rekindWorld_known_iff.mpr h1)
      (hS1.named_retag h2) (hS1.stringTypeSchema_rekind h3)
  | asNatLit _ ih => exact Layered.Nbe.Sound.sound_asNatLit ih
  | asNatZero _ h2 ih => exact Layered.Nbe.Sound.sound_asNatZero ih (rekindWorld_reservedSafe_iff.mpr h2)
  | asNatSucc _ h2 _ ih1 ih2 =>
    exact Layered.Nbe.Sound.sound_asNatSucc ih1 (rekindWorld_reservedSafe_iff.mpr h2) ih2
  | whnfRefl => exact Layered.Nbe.Sound.sound_whnfRefl
  | whnfStep _ _ ih1 ih2 => exact Layered.Nbe.Sound.sound_whnfStep ih1 ih2
  | stepLocal _ _ h3 ih1 ih2 =>
    exact Layered.Nbe.Sound.sound_stepLocal ih1 ih2 (by dsimp only [retagCtx, retagLocals]; rw [h3]; rfl)
  | stepLet _ ih => exact Layered.Nbe.Sound.sound_stepLet ih
  | stepProj _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_stepProj ih1 ih2 ih3
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 =>
    exact Layered.Nbe.Sound.sound_stepNative hkm
      (hS1.classIs_rekind h1 (by constructor <;> intro h <;> cases h)) h2 h3 ih1 ih2 (hS1.nativeResult_retag h6)
  | stepByteSize h1 h2 h3 _ ih1 =>
    exact Layered.Nbe.Sound.sound_stepByteSize
      (hS1.classIs_rekind h1 (by constructor <;> intro h <;> cases h)) h2 h3 ih1
  | stepByteGet h1 h2 h3 _ _ ih1 ih2 =>
    exact Layered.Nbe.Sound.sound_stepByteGet
      (hS1.classIs_rekind h1 (by constructor <;> intro h <;> cases h)) h2 h3 ih1 ih2
  | stepSucc h1 _ _ _ _ _ ih1 => exact Layered.Nbe.Sound.sound_stepSucc h1 ih1
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    have hfn := hS1.not_new_of_def h1 h2
    exact Layered.Nbe.Sound.sound_stepDelta (by rw [rekindWorld_decl_false hfn]; exact h1) h2 h3 h4
      (retagEnv_isRoot h5) ih1 ih2
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _ ih1 ih2 ih3 ih4 _ ih6 ih7 =>
    have hfn := hS1.not_new_of_rec h1 h2
    have hfc := hS1.not_new_of_ctor h10 h11
    exact Layered.Nbe.Sound.sound_stepIota (by rw [rekindWorld_decl_false hfn]; exact h1) h2 h3
      (by rw [retagSpine_getElem?, h4]; rfl) ih1 ih2 ih3 ih4 h9
      (by rw [rekindWorld_decl_false hfc]; exact h10) h11 h12
      (by rw [retagSpine_length]; exact h13) (retagEnv_isRoot h15) ih6
      (motive_cast (by dsimp only [retagForm]; rw [retagSpine_append, retagSpine_append, retagSpine_take, retagSpine_drop, retagSpine_drop, ← retagSpine_length S_new]) ih7)
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 _ ih3 ih4 =>
    have hqmc := hS1.classIs_rekind h9 (by constructor <;> intro h <;> cases h)
    rcases h1 with rfl | rfl
    · exact Layered.Nbe.Sound.sound_stepQuot (.inl rfl)
        (hS1.classIs_rekind (c := .QuotLift) h2 (by constructor <;> intro h <;> cases h))
        (by change (retagSpine S_new _)[quotMajor .QuotLift]? = _; rw [retagSpine_getElem?, h3]; rfl) ih1
        (by rw [retagSpine_getElem?, h6]; rfl) ih3
        (motive_cast (congrArg (fun s => Form.applySpine _ s _) (retagSpine_drop S_new _ _)) ih4) hqmc
    · exact Layered.Nbe.Sound.sound_stepQuot (.inr rfl)
        (hS1.classIs_rekind (c := .QuotInd) h2 (by constructor <;> intro h <;> cases h))
        (by change (retagSpine S_new _)[quotMajor .QuotInd]? = _; rw [retagSpine_getElem?, h3]; rfl) ih1
        (by rw [retagSpine_getElem?, h6]; rfl) ih3
        (motive_cast (congrArg (fun s => Form.applySpine _ s _) (retagSpine_drop S_new _ _)) ih4) hqmc
  | iotaPlain => exact Layered.Nbe.Sound.sound_iotaPlain
  | iotaKLike _ ih => exact Layered.Nbe.Sound.sound_iotaKLike ih
  | etaSame => exact Layered.Nbe.Sound.sound_etaSame
  | etaExpand _ _ ih => exact Layered.Nbe.Sound.sound_etaExpand ih
  | litSame => exact Layered.Nbe.Sound.sound_litSame
  | litNat h1 => exact Layered.Nbe.Sound.sound_litNat hkm (hS1.natCtor_retag h1)
  | checkK => exact Layered.Nbe.Sound.sound_checkK
  | checkPositive _ _ _ _ _ _ _ _ _ _ => exact Layered.Nbe.Sound.sound_checkPositive
  | checkFamily _ _ _ _ _ => exact Layered.Nbe.Sound.sound_checkFamily
  | quotPositive _ _ _ _ _ => exact Layered.Nbe.Sound.sound_quotPositive
  | quotFamily _ _ _ _ _ _ => exact Layered.Nbe.Sound.sound_quotFamily
  | kCtor _ _ h3 h4 h5 h6 h7 h8 hsp hvt _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    have hfi := hS1.not_new_of_kCtor_head h5 h6 h7 h8 hsp hvt
    exact Layered.Nbe.Sound.sound_kCtor ih1 ih2 h3 (by rw [retagSpine_length]; exact h4)
      (by rw [rekindWorld_decl_false hfi]; exact h5) h6 h7 (hS1.named_retag h8)
      (motive_cast (congrArg (fun s => Form.applySpine _ s _) (retagSpine_take S_new _ _)) ih3) ih4 ih5 ih6
  | structEta h1 _ _ _ h5 h6 h7 h8 h9 h10 h11 _ _ ih1 ih2 ih3 ih4 =>
    have hmem : _ ∈ _ := List.mem_of_getElem? h7
    have hfi := hS1.not_new_of_ind_ctor_decl h5 h6 hmem (by rw [h8]; rfl)
    have hfc := hS1.not_new_of_ctor h8 h9
    exact Layered.Nbe.Sound.sound_structEta (Stage1World.nonrecStructure_rekind hfi h1) ih1 ih2
      (by rw [rekindWorld_decl_false hfi]; exact h5) h6 h7
      (by rw [rekindWorld_decl_false hfc]; exact h8) h9
      (by rw [retagSpine_length]; exact h10) (hS1.named_retag h11)
      (motive_cast (congrArg (fun s => Form.applySpine _ s _) (retagSpine_take S_new _ _)) ih3) ih4
  | etaFieldsDone => exact Layered.Nbe.Sound.sound_etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_etaFieldsNext h1 ih1 ih2 ih3
  | instManyNil => exact Layered.Nbe.Sound.sound_instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 =>
    exact Layered.Nbe.Sound.sound_instManyCons ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
  | majorPremise _ _ _ _ _ ih1 ih2 ih3 ih4 => exact Layered.Nbe.Sound.sound_majorPremise ih1 ih2 ih3 ih4
  | sameFamily _ _ _ _ _ _ _ => exact Layered.Nbe.Sound.sound_sameFamily
  | convArgsNil => exact Layered.Nbe.Sound.sound_convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_convArgsCons ih1 ih2 ih3
  | convRefl => exact Layered.Nbe.Sound.sound_convRefl
  | convCong _ ih => exact Layered.Nbe.Sound.sound_convCong ih
  | convStepL _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_convStepL ih1 ih2 ih3
  | convStepR _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_convStepR ih1 ih2 ih3
  | convWhnfL _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_convWhnfL ih1 ih2 ih3
  | convWhnfR _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_convWhnfR ih1 ih2 ih3
  | convLam _ _ _ _ h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact Layered.Nbe.Sound.sound_convLam ih1 ih2 ih3 ih4
      (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) ih5 ih6 ih7 ih8
  | convPi h1 h2 _ _ _ _ h7 h8 h9 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact Layered.Nbe.Sound.sound_convPi ((isPi_retag_iff S_new _).mpr h1)
      ((isPi_retag_iff S_new _).mpr h2) ih1 ih2 ih3 ih4
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8)
      (retagVal_below S_new _ _ h9) ih5 ih6 ih7 ih8
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact Layered.Nbe.Sound.sound_convPiUnused ((isPi_retag_iff S_new _).mpr h1)
      ((isPi_retag_iff S_new _).mpr h2) (piAvoids_retag h3) (piAvoids_retag h4)
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | convNeutral h1 _ ih => exact Layered.Nbe.Sound.sound_convNeutral (hS1.sameHead_retag h1) ih
  | convProj _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_convProj ih1 ih2 ih3
  | convStuck _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_convStuck ih1 ih2 ih3
  | convStrEq h1 h2 => exact Layered.Nbe.Sound.sound_convStrEq h1 h2
  | convNatZero h1 h2 =>
    exact Layered.Nbe.Sound.sound_convNatZero (Stage1World.natZeroV_retag h1) (Stage1World.natZeroV_retag h2)
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    exact Layered.Nbe.Sound.sound_convNatPred (Stage1World.natPredV_retag h1) (Stage1World.natPredV_retag h2) ih1 ih2
  | convProof _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact Layered.Nbe.Sound.sound_convProof ih1 ih2 ih3 ih4 ih5
  | convEta _ _ h3 _ _ _ _ h8 h9 _ h11 _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 =>
    exact Layered.Nbe.Sound.sound_convEta ih1 ih2 ((isPi_retag_iff S_new _).mpr h3) ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h8) (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h11)
      ih7 ih8 ih9 ih10
  | convEtaR _ _ h3 _ _ _ _ h8 h9 _ h11 _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 =>
    exact Layered.Nbe.Sound.sound_convEtaR ih1 ih2 ((isPi_retag_iff S_new _).mpr h3) ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h8) (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h11)
      ih7 ih8 ih9 ih10
  | convNatL h1 _ ih => exact Layered.Nbe.Sound.sound_convNatL (hS1.natCtor_retag h1) ih
  | convNatR h1 _ ih => exact Layered.Nbe.Sound.sound_convNatR (hS1.natCtor_retag h1) ih
  | convStructEta _ ih => exact Layered.Nbe.Sound.sound_convStructEta ih
  | convStructEtaR _ ih => exact Layered.Nbe.Sound.sound_convStructEtaR ih
  | convUnit _ _ _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfi := hS1.not_new_of_ind_ctor_decl h6 h7 (List.mem_of_getElem? h9) (by rw [h10]; rfl)
    have hfc := hS1.not_new_of_ctor h10 h11
    have hclsInd := retagClass_inductive_false hfi
    exact Layered.Nbe.Sound.sound_convUnit ih1
      (motive_cast (congrArg (fun c => Form.whnf _ (.neutral (.const _ _ c) _)) hclsInd) ih2)
      (Stage1World.nonrecStructure_rekind hfi h5)
      (by rw [rekindWorld_decl_false hfi]; exact h6) h7 (by rw [retagSpine_length]; exact h8) h9
      (by rw [rekindWorld_decl_false hfc]; exact h10) h11 ih3
      (fun hd => motive_cast (congrArg (fun c => Form.conv (.neutral (.const _ _ c) _) _) hclsInd) (ih4 hd))
      (fun hd => motive_cast (congrArg (fun c => Form.conv _ (.neutral (.const _ _ c) _)) hclsInd) (ih5 hd))
  | etaConv _ h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfc := hS1.not_new_of_ctor h2 h3
    have hfi := hS1.noCtorParent _ _ _ _ _ h2 h3
    exact Layered.Nbe.Sound.sound_etaConv (by rw [rekindWorld_decl_false hfc]; exact h2) h3
      (Stage1World.nonrecStructure_rekind hfi h4) (by rw [retagSpine_length]; exact h5)
      ih1 ih2 ih3 ih4 (motive_cast (congrArg (fun s => Form.etaConvFields _ _ _ s) (retagSpine_drop S_new _ _)) ih5)
  | etaConvFieldsNil => exact Layered.Nbe.Sound.sound_etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact Layered.Nbe.Sound.sound_etaConvFieldsCons ih1 ih2 ih3 ih4
  | etaConvPartial _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact Layered.Nbe.Sound.sound_etaConvPartial ih1 ih2 ih3 ih4 ih5
  | etaConvUnderStep _ h2 _ h4 h5 _ h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact Layered.Nbe.Sound.sound_etaConvUnderStep ih1 ((isPi_retag_iff S_new _).mpr h2) ih2
      (retagVal_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih3 ih4 ih5 ih6
  | etaConvUnderDone h1 h2 h3 h4 _ ih1 =>
    have hfc := hS1.not_new_of_ctor h1 h2
    have hfi := hS1.noCtorParent _ _ _ _ _ h1 h2
    exact Layered.Nbe.Sound.sound_etaConvUnderDone (by rw [rekindWorld_decl_false hfc]; exact h1) h2
      (Stage1World.nonrecStructure_rekind hfi h3) (by rw [retagSpine_length]; exact h4)
      (motive_cast (congrArg (fun s => Form.etaConvFields _ _ _ s) (retagSpine_drop S_new _ _)) ih1)
  | spinesNil => exact Layered.Nbe.Sound.sound_spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 =>
    dsimp only [retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact Layered.Nbe.Sound.sound_spinesApp ih1 ih2 ih3
  | spinesProof _ _ _ ih1 ih2 =>
    dsimp only [retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact Layered.Nbe.Sound.sound_spinesProof ih1
      (motive_cast (congrArg (fun k => Form.sigArg _ k) (retagSpine_length S_new _).symm) ih2)
  | spinesAbsent _ _ h3 ih =>
    dsimp only [retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact Layered.Nbe.Sound.sound_spinesAbsent ih (by rw [retagSpine_length]; exact hS1.absentArg_retag h3)
  | @sigArg Δ n k d T h1 _ _ ih1 ih2 =>
    exact Layered.Nbe.Sound.sound_sigArg (d := rekindDecl S_new n d) (by dsimp only [rekindWorld]; rw [h1]; rfl)
      (motive_cast (congrArg (fun ps => Form.constType n (paramLevels ps) _) (rekindDecl_params S_new n d).symm) ih1) ih2
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 =>
    exact Layered.Nbe.Sound.sound_teleHere ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3 h5
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    exact Layered.Nbe.Sound.sound_teleNext h1 ih1 ((isPi_retag_iff S_new _).mpr h3) ih2
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih3 ih4
  | congRefl => exact Layered.Nbe.Sound.sound_congRefl
  | congClosure h1 => exact Layered.Nbe.Sound.sound_congClosure (sameClosure_retag h1)
  | congConv _ _ ih1 ih2 => exact Layered.Nbe.Sound.sound_congConv ih1 ih2
  | congOfBody _ ih => exact Layered.Nbe.Sound.sound_congOfBody ih
  | congNeutral h1 _ ih => exact Layered.Nbe.Sound.sound_congNeutral (hS1.sameHead_retag h1) ih
  | congPi _ _ _ _ h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact Layered.Nbe.Sound.sound_congPi ih1 ih2 ih3 ih4
      (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) ih5 ih6 ih7 ih8
  | congArgsNil => exact Layered.Nbe.Sound.sound_congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_congArgsCons ih1 ih2 ih3
  | congBodyRefl => exact Layered.Nbe.Sound.sound_congBodyRefl
  | congBodyClosure h1 => exact Layered.Nbe.Sound.sound_congBodyClosure (sameClosure_retag h1)
  | congBodyNeutral h1 _ ih => exact Layered.Nbe.Sound.sound_congBodyNeutral (hS1.sameHead_retag h1) ih
  | congBodyProj _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_congBodyProj ih1 ih2 ih3
  | congBodyLam _ _ _ _ h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact Layered.Nbe.Sound.sound_congBodyLam ih1 ih2 ih3 ih4
      (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) ih5 ih6 ih7 ih8
  | congBodyPi _ ih => exact Layered.Nbe.Sound.sound_congBodyPi ih
  | domLam _ ih => exact Layered.Nbe.Sound.sound_domLam ih
  | domPi _ ih => exact Layered.Nbe.Sound.sound_domPi ih
  | domLamType => exact Layered.Nbe.Sound.sound_domLamType
  | @constType Δ n us d σ₀ T h1 h2 h3 _ ih =>
    exact Layered.Nbe.Sound.sound_constType (d := rekindDecl S_new n d) (by dsimp only [rekindWorld]; rw [h1]; rfl)
      (by rw [rekindDecl_params]; exact h2) (by rw [rekindDecl_params]; exact retagEnv_isRoot (S_new := S_new) h3)
      (motive_cast (congrArg (fun ty => Form.eval _ ty _) (rekindDecl_ty S_new n d).symm) ih)
  | headRigid => exact Layered.Nbe.Sound.sound_headRigid
  | headLet => exact Layered.Nbe.Sound.sound_headLet
  | headLoc => exact Layered.Nbe.Sound.sound_headLoc
  | @headConst Δ g n us c d T h1 h2 h3 _ ih =>
    exact Layered.Nbe.Sound.sound_headConst (d := rekindDecl S_new n d) (by dsimp only [rekindWorld]; rw [h1]; rfl)
      (by rw [rekindDecl_params]; exact h2)
      (fun hg => ⟨fun hu => (rekindDecl_safe S_new n d).mpr ((h3 hg).1 hu), (h3 hg).2⟩) ih
  | headProj _ _ ih1 ih2 => exact Layered.Nbe.Sound.sound_headProj ih1 ih2
  | headStuck _ ih1 => exact Layered.Nbe.Sound.sound_headStuck ih1
  | inferBound h1 h2 _ ih => exact Layered.Nbe.Sound.sound_inferBound h1 (by rw [retagEnv_cell, h2]; rfl) ih
  | @inferFree Δ g σ e i lid l h1 h2 h3 =>
    exact Layered.Nbe.Sound.sound_inferFree (lid := lid) (l := retagLocal S_new l) h1
      (by dsimp only [retagCtx, retagLocals]; rw [h2]; rfl) h3
  | @inferSort _ gr σ _ _ u h1 h2 h3 =>
    have hu : u.under (retagEnv S_new σ) = u.under σ := lvl_under_retag S_new u σ
    cases gr with
    | io =>
      exact motive_cast (congrArg (fun l => Form.infer .io _ _ (.sort (.succ l))) hu)
        (Layered.Nbe.Sound.sound_inferSort_io h1 h2)
    | full =>
      exact motive_cast (congrArg (fun l => Form.infer .full _ _ (.sort (.succ l))) hu)
        (Layered.Nbe.Sound.sound_inferSort_full h1 h2
          ⟨by rw [retagCtx_allows, hu]; exact (h3 rfl).1,
           fun hns => rekindWorld_levelUsesOnly_iff.mpr ((h3 rfl).2 (by rw [← retagEnv_noSubst S_new]; exact hns))⟩)
  | @inferConst _ gr σ _ n _ ls d _ h1 h2 h3 h4 h5 _ ih =>
    have hmap : ls.map (·.under (retagEnv S_new σ)) = ls.map (·.under σ) :=
      List.map_congr_left fun u _ => lvl_under_retag S_new u σ
    cases gr with
    | io =>
      exact Layered.Nbe.Sound.sound_inferConst_io h1 h2
        (motive_cast (congrArg (fun xs => Form.constType n xs _) hmap.symm) ih)
    | full =>
      exact Layered.Nbe.Sound.sound_inferConst_full (d := rekindDecl S_new n d) h1 h2
        (by dsimp only [rekindWorld]; rw [h3]; rfl) (by rw [rekindDecl_params]; exact h4)
        ⟨fun hu => (rekindDecl_safe S_new n d).mpr ((h5 rfl).1 hu),
         by rw [hmap]; exact (h5 rfl).2.1,
         fun hns j hj => rekindWorld_levelUsesOnly_iff.mpr ((h5 rfl).2.2 (by rw [← retagEnv_noSubst S_new]; exact hns) j hj)⟩
        (motive_cast (congrArg (fun xs => Form.constType n xs _) hmap.symm) ih)
  | inferNat h1 h2 h3 =>
    exact Layered.Nbe.Sound.sound_inferNat hkm h1 (rekindWorld_reservedSafe_iff.mpr h2) (hS1.named_retag h3)
  | inferStr h1 _ ih => exact Layered.Nbe.Sound.sound_inferStr h1 ih
  | inferByteArray h1 _ ih => exact Layered.Nbe.Sound.sound_inferByteArray h1 ih
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 =>
    exact Layered.Nbe.Sound.sound_appIOUses h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) ih3 ih4
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 =>
    exact Layered.Nbe.Sound.sound_appIOAvoids h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4)
      (piAvoids_retag h5) ih3
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact Layered.Nbe.Sound.sound_appFullUses h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4)
      ih3 ih4 ih5 ih6 ih7 ih8
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact Layered.Nbe.Sound.sound_appFullAvoids h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4)
      ih3 ih4 ih5 ih6 (piAvoids_retag h9) ih7
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact Layered.Nbe.Sound.sound_appFullLamClosed h1 h2 ih1 ih2 ih3
      (retagEnv_below S_new _ _ h6) (retagVal_below S_new _ _ h7)
      (motive_cast (congrArg (fun σ => Form.infer .full σ _ _) (retagEnv_push_rigid S_new _ _ _)) ih4) ih5 ih6 ih7 (retagVal_below S_new _ _ h12)
  | inferAgree h1 h2 _ ih =>
    exact Layered.Nbe.Sound.sound_inferAgree (agree_retag h1) (retagEnv_restricts h2) ih
  | lamIO h1 _ h3 h4 ih =>
    exact Layered.Nbe.Sound.sound_lamIO h1 ih (agree_retag h3) (retagEnv_restricts h4)
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    exact Layered.Nbe.Sound.sound_lamFull h1 ih1 ih2 ih3
      (retagEnv_below S_new _ _ h5) (retagVal_below S_new _ _ h6)
      (motive_cast (congrArg (fun σ => Form.infer .full σ _ _) (retagEnv_push_rigid S_new _ _ _)) ih4) (agree_retag h8) (retagEnv_restricts h9)
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact Layered.Nbe.Sound.sound_inferPi h1 ih1 ih2 ih3
      (retagEnv_below S_new _ _ h5) (retagVal_below S_new _ _ h6)
      (motive_cast (congrArg (fun σ => Form.infer _ σ _ _) (retagEnv_push_rigid S_new _ _ _)) ih4) ih5
  | letIO h1 _ _ ih1 ih2 =>
    exact Layered.Nbe.Sound.sound_letIO h1 ih1 (motive_cast (congrArg (fun σ => Form.infer .io σ _ _) (retagEnv_push S_new _ _)) ih2)
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact Layered.Nbe.Sound.sound_letFull h1 ih1 ih2 ih3 ih4 ih5 ih6 ih7
      (motive_cast (congrArg (fun σ => Form.infer .full σ _ _)
        ((retagEnv_push S_new _ _).trans (congrArg _ (apply_ite (retagVal S_new) _ _ _)))) ih8)
  | inferProj h1 _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_inferProj h1 ih1 ih2 ih3
  | ioOfFull _ ih => exact Layered.Nbe.Sound.sound_ioOfFull ih
  | vSortIO => exact Layered.Nbe.Sound.sound_vSortIO
  | vSortFull _ => exact Layered.Nbe.Sound.sound_vSortFull
  | vNat h1 h2 =>
    exact Layered.Nbe.Sound.sound_vNat hkm (rekindWorld_reservedSafe_iff.mpr h1) (hS1.named_retag h2)
  | vStr _ ih => exact Layered.Nbe.Sound.sound_vStr ih
  | vByteArray _ ih => exact Layered.Nbe.Sound.sound_vByteArray ih
  | vLamIO _ ih => exact Layered.Nbe.Sound.sound_vLamIO ih
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 =>
    exact Layered.Nbe.Sound.sound_vLamFull ih1 ih2 ih3
      (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (motive_cast (congrArg (fun σ => Form.infer .full σ _ _) (retagEnv_push_rigid S_new _ _ _)) ih4)
  | vPiIO h1 _ ih => exact Layered.Nbe.Sound.sound_vPiIO ((isPi_retag_iff S_new _).mpr h1) ih
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact Layered.Nbe.Sound.sound_vPiFull ih1 ih2 ih3
      (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (motive_cast (congrArg (fun σ => Form.infer .full σ _ _) (retagEnv_push_rigid S_new _ _ _)) ih4) ih5
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact Layered.Nbe.Sound.sound_vLamTypeFull ih1 ih2
      (retagVal_below S_new _ _ h3) (retagEnv_below S_new _ _ h4) ih3 ih4 ih5
  | vNeutral _ _ ih1 ih2 => exact Layered.Nbe.Sound.sound_vNeutral ih1 ih2
  | vtypeVariant h1 _ ih => exact Layered.Nbe.Sound.sound_vtypeVariant (hS1.tagRel_retag h1) ih
  | vtypeIOOfFull _ ih => exact Layered.Nbe.Sound.sound_vtypeIOOfFull ih
  | spineNil => exact Layered.Nbe.Sound.sound_spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 =>
    exact Layered.Nbe.Sound.sound_spineAppIO ih1 ((isPi_retag_iff S_new _).mpr h2) ih2
      (motive_cast (congrArg (fun v => Form.spine .io v _ _ _) (retagVal_snocApp S_new _ _)) ih3)
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact Layered.Nbe.Sound.sound_spineAppFull ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3 ih4 ih5 ih6
      (motive_cast (congrArg (fun v => Form.spine .full v _ _ _) (retagVal_snocApp S_new _ _)) ih7)
  | instPi _ ih => exact Layered.Nbe.Sound.sound_instPi (motive_cast (congrArg (fun σ => Form.eval σ _ _) (retagEnv_push S_new _ _)) ih)
  | instLamType _ ih => exact Layered.Nbe.Sound.sound_instLamType (motive_cast (congrArg (fun σ => Form.infer .io σ _ _) (retagEnv_push S_new _ _)) ih)
  | levelSort _ ih => exact Layered.Nbe.Sound.sound_levelSort ih
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact Layered.Nbe.Sound.sound_levelPi ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih4 ih5
  | levelNeutral _ _ _ ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_levelNeutral ih1 ih2 ih3
  | propSort _ ih => exact Layered.Nbe.Sound.sound_propSort ih
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    exact Layered.Nbe.Sound.sound_propPi ih1 ((isPi_retag_iff S_new _).mpr h2) ih2
      (retagVal_below S_new _ _ h4) (retagVal_below S_new _ _ h5) ih3 ih4
  | propYes _ _ _ h4 ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_propYes ih1 ih2 ih3 h4
  | propNo _ _ _ h4 ih1 ih2 ih3 => exact Layered.Nbe.Sound.sound_propNo ih1 ih2 ih3 h4
  | @projType Δ g s st n i τ ls cs sargs d params indices ctors rec nst all res idx
      isImp isK hasEta hasLarge ctor T0 T1 T2 P _ h2 _ h3 h4 h5 hct _ _ _ h10 _
      ih1 ih2 ih3 ih4 ih5 ih6 =>
    have hmem : ctor ∈ ctors.val := by rw [h4]; exact List.mem_cons_self ..
    have hfn := hS1.not_new_of_ind_ctor_decl h2 h3 hmem (derives_constType_decl hct)
    exact Layered.Nbe.Sound.sound_projType ih1 (by rw [rekindWorld_decl_false hfn]; exact h2) h3 h4
      ⟨h5.1, by rw [retagSpine_length]; exact h5.2⟩ ih2
      (motive_cast (congrArg (fun s => Form.instMany _ s _) (retagSpine_take S_new _ _)) ih3)
      ih4 ih5 ((isPi_retag_iff S_new _).mpr h10) ih6
  | projFieldsDone => exact Layered.Nbe.Sound.sound_projFieldsDone
  | projFieldsUses h1 _ h3 _ _ _ ih1 ih2 ih3 ih4 =>
    exact Layered.Nbe.Sound.sound_projFieldsUses h1 ih1 ((isPi_retag_iff S_new _).mpr h3) ih2 ih3 ih4
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    exact Layered.Nbe.Sound.sound_projFieldsAvoids h1 ih1 ((isPi_retag_iff S_new _).mpr h3)
      (piAvoids_retag h4) ih2 ih3
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact Layered.Nbe.Sound.sound_checkValueBase ih1 ih2 ih3 ih4
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 =>
    exact Layered.Nbe.Sound.sound_checkValueLamSame h1 h2 ih1
      (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (motive_cast (congrArg (fun σ => Form.checkValue true σ _ _) (retagEnv_push_rigid S_new _ _ _)) ih2)
  | checkValueLamDiff h1 h2 _ _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact Layered.Nbe.Sound.sound_checkValueLamDiff h1 h2 ih1 ih2 ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h10) (retagVal_below S_new _ _ h11)
      (motive_cast (congrArg (fun σ => Form.checkValue false σ _ _) (retagEnv_push_rigid S_new _ _ _)) ih7)
  | unitLikePi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    exact Layered.Nbe.Sound.sound_unitLikePi ih1 ((isPi_retag_iff S_new _).mpr h2) ih2
      (retagVal_below S_new _ _ h4) (retagVal_below S_new _ _ h5) ih3 ih4
  | unitLikeStruct _ h2 h3 hct _ _ ih1 ih2 ih3 ih4 =>
    exact Layered.Nbe.Sound.sound_unitLikeStruct ih1
      (hS1.unitLikeStructure_rekind_of_constType h2 hct) (by rw [retagSpine_length]; exact h3) ih2 ih3 ih4
  | @unitFieldsEnd Δ T cn ls sp _ hcls ih1 =>
    cases hsn : S_new cn with
    | false =>
      have hcls' : (rekindWorld S_new W).ClassIs cn .Inductive :=
        ⟨by rw [rekindWorld_cls_false hsn]; exact hcls.1, hcls.2⟩
      exact Layered.Nbe.Sound.sound_unitFieldsEnd
        (motive_cast (congrArg (fun c => Form.whnf _ (.neutral (.const cn ls c) _))
          (show retagClass S_new cn .Inductive = .Inductive by dsimp only [retagClass]; rw [hsn]; rfl)) ih1) hcls'
    | true =>
      exact sound_unitFieldsEnd_axiom hsn
        (motive_cast (congrArg (fun c => Form.whnf _ (.neutral (.const cn ls c) _))
          (show retagClass S_new cn .Inductive = .Opaque by dsimp only [retagClass]; rw [hsn]; rfl)) ih1)
  | unitFieldsProp _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact Layered.Nbe.Sound.sound_unitFieldsProp ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih4 ih5
  | unitFieldsUnit _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact Layered.Nbe.Sound.sound_unitFieldsUnit ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih4 ih5
  | convUnitLike _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact Layered.Nbe.Sound.sound_convUnitLike ih1 ih2 ih3 ih4 ih5
  | partialRecBase _ _ _ _ ih1 ih2 ih3 =>
    exact Layered.Nbe.Sound.sound_partialRecBase ih1 ih2 ih3
  | partialRecStep _ h2 _ h4 _ _ _ _ h9 h10 h11 h12 h13 h14 h15 h16 _ _ _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 =>
    exact Layered.Nbe.Sound.sound_partialRecStep ih1 ((isPi_retag_iff S_new _).mpr h2)
      ih2 ((isPi_retag_iff S_new _).mpr h4) ih3 ih4 ih5 ih6
      (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h10)
      (retagVal_below S_new _ _ h11) (retagVal_below S_new _ _ h12)
      (retagVal_below S_new _ _ h13) (retagVal_below S_new _ _ h14)
      (retagVal_below S_new _ _ h15) (retagVal_below S_new _ _ h16)
      ih7 ih8 ih9 ih10 ih11 ih12 ih13
  | convPartialRec _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact Layered.Nbe.Sound.sound_convPartialRec ih1 ih2 ih3 ih4


/-! ### 4. Sub-Derivation Extractors (`inferPi`, `appFull`, `letFull`, `const`) -/

/-- Inversion of `.infer .full σ e τ` on a `Pi` node (`W.node e = some (.Pi dom body)`),
handling arbitrary `inferAgree` wrappers. Used to pull `hrecTele` domain derivations from
`minor_premise`'s `ck.checked_local(it, None)`. -/
theorem derives_inferFull_pi_inv {W : World} {Δ : Ctx} {σ : CEnv} {e dom body : Std.U32} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Pi dom body)) :
    ∃ σ' dt u₁ d k bt u₂,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      Derives W Δ (.infer .full σ' dom dt) ∧ Derives W Δ (.whnf dt (.sort u₁)) ∧
      Derives W Δ (.eval σ' dom d) ∧ σ'.Below k ∧ d.Below k ∧
      Derives W Δ (.infer .full (σ'.push (.rigidVar k d)) body bt) ∧
      Derives W Δ (.whnf bt (.sort u₂)) ∧ τ = .sort (u₁.imax u₂) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', dt, u₁, d, k, bt, u₂, ha', hr', h1, h2, h3, h4, h5, h6, h7, hτ⟩ := ih rfl
    refine ⟨σ', dt, u₁, d, k, bt, u₂,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7, hτ⟩
  | inferPi h1 h2 h3 h4 h5 h6 h7 h8 =>
    cases hf
    rw [hnd] at h1; cases h1
    exact ⟨_, _, _, _, _, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, h6, h7, h8, rfl⟩
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _ | inferConst h1 _ _ _ _ _
  | inferNat h1 _ _ | inferStr h1 _ | inferByteArray h1 _ | appFullUses h1 _ _ _ _ _ _ _ _ _
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ | appFullLamClosed h1 _ _ _ _ _ _ _ _ _ _ _
  | lamFull h1 _ _ _ _ _ _ _ _ | letFull h1 _ _ _ _ _ _ _ _ | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf

/-- Inversion of `.infer .full σ e τ` on an `App` node (`W.node e = some (.App f a)`) whose
function head is not a raw `.Lam` (covering constructor/motive application spines in `check_ctor`
and `minor_premise` for `htgt` and `SetRegular` indices). -/
theorem derives_inferFull_app_inv {W : World} {Δ : Ctx} {σ : CEnv} {e f a : Std.U32} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.App f a))
    (hnoLam : ∀ d b, W.node f ≠ some (.Lam d b)) :
    ∃ σ' T P D ta,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      Derives W Δ (.infer .full σ' f T) ∧ Derives W Δ (.whnf T P) ∧ IsPi P ∧
      Derives W Δ (.dom P D) ∧ Derives W Δ (.infer .full σ' a ta) ∧
      (Derives W Δ (.conv D ta) ∨ Derives W Δ (.conv ta D)) ∧
      ((∃ A, Derives W Δ (.eval σ' a A) ∧ Derives W Δ (.inst P A τ)) ∨
        (PiAvoids W P ∧ Derives W Δ (.inst P .unused τ))) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', T, P, D, ta, ha', hr', h1, h2, h3, h4, h5, h6, h7⟩ := ih rfl
    exact ⟨σ', T, P, D, ta,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7⟩
  | @appFullUses _ _ _ _ _ _ _ _ _ dir _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    cases hf; rw [hnd] at h1; cases h1
    refine ⟨_, _, _, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, h6, ?_, .inl ⟨_, h9, h10⟩⟩
    cases dir
    · exact .inr (h8 rfl)
    · exact .inl (h7 rfl)
  | @appFullAvoids _ _ _ _ _ _ _ _ _ dir _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    cases hf; rw [hnd] at h1; cases h1
    refine ⟨_, _, _, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, h6, ?_, .inr ⟨h9, h10⟩⟩
    cases dir
    · exact .inr (h8 rfl)
    · exact .inl (h7 rfl)
  | appFullLamClosed h1 h2 _ _ _ _ _ _ _ _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
    exact (hnoLam _ _ h2).elim
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _ | inferConst h1 _ _ _ _ _
  | inferNat h1 _ _ | inferStr h1 _ | inferByteArray h1 _ | lamFull h1 _ _ _ _ _ _ _ _
  | inferPi h1 _ _ _ _ _ _ _ | letFull h1 _ _ _ _ _ _ _ _ | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf

/-- Inversion of `.infer .full σ e τ` on a `Let` node (`W.node e = some (.Let t v b)`). -/
theorem derives_inferFull_let_inv {W : World} {Δ : Ctx} {σ : CEnv} {e t v b : Std.U32} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Let t v b)) :
    ∃ σ' tt u vt tv, ∃ wrapped : Bool, ∃ x,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      Derives W Δ (.infer .full σ' t tt) ∧ Derives W Δ (.whnf tt (.sort u)) ∧
      Derives W Δ (.infer .full σ' v vt) ∧ Derives W Δ (.eval σ' t tv) ∧
      (Derives W Δ (.conv tv vt) ∨ Derives W Δ (.conv vt tv)) ∧
      Derives W Δ (.eval σ' v x) ∧
      Derives W Δ (.infer .full (σ'.push (if wrapped then .neutral (.letVal x tv) List.nil else x)) b τ) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', tt, u, vt, tv, wrapped, x, ha', hr', h1, h2, h3, h4, h5, h6, h7⟩ := ih rfl
    exact ⟨σ', tt, u, vt, tv, wrapped, x,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7⟩
  | @letFull _ _ _ _ _ _ _ _ _ _ dir wrapped _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    cases hf; rw [hnd] at h1; cases h1
    refine ⟨_, _, _, _, _, wrapped, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, ?_, h8, h9⟩
    cases dir
    · exact .inr (h7 rfl)
    · exact .inl (h6 rfl)
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _ | inferConst h1 _ _ _ _ _
  | inferNat h1 _ _ | inferStr h1 _ | inferByteArray h1 _ | appFullUses h1 _ _ _ _ _ _ _ _ _
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ | appFullLamClosed h1 _ _ _ _ _ _ _ _ _ _ _
  | lamFull h1 _ _ _ _ _ _ _ _ | inferPi h1 _ _ _ _ _ _ _ | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf

/-- Pushing an arbitrary (possibly dirty) value `x` at index `0` preserves `CleanEnvFor` on any
term `t` that avoids `0` (`Avoids W₀ t 0`) when the outer environment satisfies `CleanEnvForBody`. -/
theorem cleanEnvFor_push_avoid {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {t : Std.U32} {σ : CEnv} {x : CVal}
    (hσ : CleanEnvForBody W₀ S_new F_ok t σ) (hav0 : Avoids W₀ t 0) :
    CleanEnvFor W₀ S_new F_ok t (σ.push x) :=
  cleanEnvFor_iff.mpr fun i v hc hna => by
    cases i with
    | zero => exact (hna hav0).elim
    | succ i =>
      cases σ
      simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
      exact (cleanEnvForBody_iff.mp hσ) i v (by simpa [CEnv.cell, CEnv.cells] using hc) hna

/-- `Restricts` preserves `CleanEnvFor` and `CleanEnvForBody`. -/
theorem cleanEnvFor_restricts {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {t : Std.U32} {σ' σ : CEnv} (hr : σ'.Restricts σ) (hσ : CleanEnvFor W₀ S_new F_ok t σ) :
    CleanEnvFor W₀ S_new F_ok t σ' :=
  cleanEnvFor_iff.mpr fun i v hc hna => (cleanEnvFor_iff.mp hσ) i v (hr.2 i v hc) hna

theorem cleanEnvForBody_restricts {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {t : Std.U32} {σ' σ : CEnv} (hr : σ'.Restricts σ) (hσ : CleanEnvForBody W₀ S_new F_ok t σ) :
    CleanEnvForBody W₀ S_new F_ok t σ' :=
  cleanEnvForBody_iff.mpr fun i v hc hna => (cleanEnvForBody_iff.mp hσ) i v (hr.2 i v hc) hna

/-- Inversion of `.constType n us T`: exposes the declaration `d` and root evaluation of `d.ty`. -/
theorem derives_constType_inv {W : World} {Δ : Ctx} {n : Std.U32} {us : List Lvl} {T : CVal}
    (h : Derives W Δ (.constType n us T)) :
    ∃ d σ₀, W.decl n = some d ∧ d.params.length = us.length ∧ σ₀.IsRoot d.params us ∧
      Derives W Δ (.eval σ₀ d.ty T) := by
  cases h with
  | constType h1 h2 h3 h4 => exact ⟨_, _, h1, h2, h3, h4⟩

/-- Inversion of `.infer .full σ e τ` on a `Const` node (`W.node e = some (.Const n us)`),
handling arbitrary `inferAgree` wrappers. Together with `derives_constType_inv`, this allows peeling
`I_s params tgt_0 ... tgt_{k-1}`'s head `I_s ∈ S_new` down to its Stage-0 `CleanTerm` type `d.ty`. -/
theorem derives_inferFull_const_inv {W : World} {Δ : Ctx} {σ : CEnv} {e n : Std.U32}
    {us : expr_ast.universe_args.UniverseArgs} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Const n us)) :
    ∃ σ' ls d,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      W.args us = some ls ∧ W.decl n = some d ∧ d.params.length = ls.length ∧
      (Δ.unsafe_ = false → d.Safe) ∧
      (∀ u ∈ ls.map (·.under σ'), Δ.Allows u) ∧
      (σ'.noSubst = true → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j Δ.params) ∧
      Derives W Δ (.constType n (ls.map (·.under σ')) τ) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', ls, d, ha', hr', h1, h2, h3, h4, h5, h6, h7⟩ := ih rfl
    exact ⟨σ', ls, d,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7⟩
  | inferConst h1 h2 h3 h4 h5 h6 =>
    cases hf; rw [hnd] at h1; cases h1
    exact ⟨_, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, (h5 rfl).1, (h5 rfl).2.1, (h5 rfl).2.2, h6⟩
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _
  | inferNat h1 _ _ | inferStr h1 _ | inferByteArray h1 _ | appFullUses h1 _ _ _ _ _ _ _ _ _
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ | appFullLamClosed h1 _ _ _ _ _ _ _ _ _ _ _
  | lamFull h1 _ _ _ _ _ _ _ _ | inferPi h1 _ _ _ _ _ _ _ | letFull h1 _ _ _ _ _ _ _ _
  | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf


/-! ### 5. Direct `Nat` and `Bool` Self-Declaration Witnesses (`builtins::validate` Fast Path) -/

/-- Direct `InductiveBlockWF` witness for `Nat` self-declaration (discharged from `builtins::validate`
without invoking Stage-1 `derives_sound`, avoiding Stage-1 `WorldAgreesC.reservedBuiltins` circularity). -/
theorem nat_inductiveBlockWF {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    InductiveBlockWF E₀ (Metalean.Nat.block (ζ := ζ₀)) :=
  Metalean.Nat.wf E₀

/-- Direct `SetSmall` witness for `Nat` self-declaration. -/
theorem nat_setSmall {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    (Metalean.Nat.block (ζ := ζ₀)).SetSmall E₀ :=
  ⟨rfl,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Nat.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, f => exact Fin.elim0 f,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Nat.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, ⟨0, _⟩ => exact ⟨.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

/-- Direct `InductiveBlockWF` witness for `Bool` self-declaration (discharged from `builtins::validate`). -/
theorem bool_inductiveBlockWF {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    InductiveBlockWF E₀ (Metalean.Bool.block (ζ := ζ₀)) :=
  Metalean.Bool.wf E₀

/-- Direct `SetSmall` witness for `Bool` self-declaration. -/
theorem bool_setSmall {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    (Metalean.Bool.block (ζ := ζ₀)).SetSmall E₀ :=
  ⟨rfl,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Bool.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, f => exact Fin.elim0 f,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Bool.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, f => exact Fin.elim0 f⟩


end Layered.Check
