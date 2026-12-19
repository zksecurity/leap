module

public import SessionTheory.Inductive.FamAx
public import SessionTheory.Rows

@[expose] public section

/-!
# Typed Evidence of an Inductive Block

The typed part of the evidence a successful block check supplies, as Metalean data and judgments
over the predecessor environment `E₀` and its family-axiom extensions.
-/

namespace Leap.SessionTheory

open Metalean

set_option autoImplicit false

variable {ζ₀ : Sigs}

/-- The formers of the expanded block, primary members first: a shared parameter telescope, an index
telescope per member, one result level, and each former's type converted to its telescope form. -/
structure FormerEv (E₀ : Env ζ₀) (ℓ₀ k : Nat) where
  np : Nat
  params : Ctx ζ₀ ℓ₀ 0 np
  nidx : Fin k → Nat
  indices : (j : Fin k) → Ctx ζ₀ ℓ₀ np (np + nidx j)
  level : Level ℓ₀
  A : Fin k → Expr ζ₀ ℓ₀ 0
  uA : Fin k → Level ℓ₀
  params_wf : TeleWF E₀ (fun _ => True) .nil params
  indices_wf : ∀ j, TeleWF E₀ (fun _ => True) params (indices j)
  A_typed : ∀ j, E₀[.nil] ⊢ A j : .sort (uA j)
  A_conv : ∀ j, E₀[.nil] ⊢ A j ≡ (params ++ indices j).pi (.sort level) : .sort (uA j)

/-- The first `g` entries of a relative telescope. -/
def teleTake {ζ : Sigs} {ℓ a n : Nat} (Φ : Ctx ζ ℓ a (a + n)) (g : Nat) (hg : g ≤ n) : Ctx ζ ℓ a (a + g) :=
  (Tele.split (Nat.le_add_right a g) (n - g) (Φ.castEnd (by omega))).1

/-- The entry at position `g` of a relative telescope, in the context of its first `g` entries. -/
def teleAt {ζ : Sigs} {ℓ a n : Nat} (Φ : Ctx ζ ℓ a (a + n)) (g : Fin n) : Expr ζ ℓ (a + g) :=
  match teleTake Φ (g + 1) g.isLt with
  | .snoc _ t => t

/-- A closed context as a telescope relative to the empty one. -/
abbrev closedTele {ζ : Sigs} {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) : Ctx ζ ℓ 0 (0 + n) :=
  Γ.castEnd (Nat.zero_add n).symm

/-- The first `np` variables of a context of length `m`. -/
def paramVars {ζ : Sigs} {ℓ : Nat} (np : Nat) {m : Nat} (h : np ≤ m) : Fin np → Expr ζ ℓ m :=
  fun q => .var (q.castLE h)

/-- The family axiom `j` of `famAxSigs ζ₀ ℓ₀ k` at its own universe parameters. -/
def famAxConst (ζ₀ : Sigs) (ℓ₀ k : Nat) (j : Fin k) {n : Nat} : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₀ n :=
  .const (famAxHeadOf ζ₀ ℓ₀ k j) Level.param

variable {E₀ : Env ζ₀} {ℓ₀ p r : Nat}

/-- Restrict former evidence on `p + r` formers to the `p` primary formers. -/
abbrev FormerEv.pub (fe : FormerEv E₀ ℓ₀ (p + r)) : FormerEv E₀ ℓ₀ p where
  np := fe.np
  params := fe.params
  nidx s := fe.nidx (Fin.castAdd r s)
  indices s := fe.indices (Fin.castAdd r s)
  level := fe.level
  A s := fe.A (Fin.castAdd r s)
  uA s := fe.uA (Fin.castAdd r s)
  params_wf := fe.params_wf
  indices_wf s := fe.indices_wf (Fin.castAdd r s)
  A_typed s := fe.A_typed (Fin.castAdd r s)
  A_conv s := fe.A_conv (Fin.castAdd r s)

/-- The public family-axiom world: the predecessor with the `p` primary formers. -/
abbrev FormerEv.pubEnv (fe : FormerEv E₀ ℓ₀ (p + r)) : Env (famAxSigs ζ₀ ℓ₀ p) :=
  axEnv E₀ (fun s : Fin p => fe.A (Fin.castAdd r s))

/-- The expanded family-axiom world: the predecessor with all `p + r` formers. -/
abbrev FormerEv.expEnv (fe : FormerEv E₀ ℓ₀ (p + r)) : Env (famAxSigs ζ₀ ℓ₀ (p + r)) :=
  axEnv E₀ fe.A

/-- The parameter telescope mapped into a family-axiom world with `i` axioms. -/
abbrev FormerEv.paramsUp {k : Nat} (fe : FormerEv E₀ ℓ₀ k) (i : Nat) : Ctx (famAxSigs ζ₀ ℓ₀ i) ℓ₀ 0 fe.np :=
  fe.params.map (famAxPrefix ζ₀ ℓ₀ i)

open Metalean.Checker.Value in
/-- One registry entry: the container's signature `J`, its head `η` in `E₀`, and the typed saved
application of the container to the parameter readings `d`. -/
structure EntryEv (fe : FormerEv E₀ ℓ₀ (p + r)) (a : Fin r) where
  J : IndSig
  η : Head ζ₀ (.inductive J)
  sort : Fin J.nsorts
  us : Fin J.nlevels → Level ℓ₀
  d : Fin J.nparams → Expr (famAxSigs ζ₀ ℓ₀ p) ℓ₀ fe.np
  T : Expr (famAxSigs ζ₀ ℓ₀ p) ℓ₀ fe.np
  occ_typed : fe.pubEnv[fe.paramsUp p] ⊢
    ((indHeadSpec fe.pubEnv (η.map (famAxPrefix ζ₀ ℓ₀ p)) sort us).term.wkClosed.apps d) : T
  nidx_eq : J.nindices sort = fe.nidx (Fin.natAdd p a)
  level_eq : (E₀.get η).block.level{us} = fe.level

/-- The exit of one written field `g` in its prefix context `Γ`: an ordinary presentation, or a
recursive one ending in a family of the expanded block at the parameters and the indices `κ`. -/
inductive ExitEv (fe : FormerEv E₀ ℓ₀ (p + r)) {g : Nat} (Γ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ 0 (fe.np + g))
    (dom : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g)) (u : Level ℓ₀) : Type
  | ordinary (O : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g))
      (conv : fe.expEnv[Γ] ⊢ dom ≡ O : .sort u)
  | recursive (arity : Nat) (Δ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g) (fe.np + g + arity))
      (t : Fin (p + r)) (κ : Fin (fe.nidx t) → Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g + arity))
      (tele_wf : TeleWF fe.expEnv (fun _ => True) Γ Δ)
      (conv : fe.expEnv[Γ] ⊢ dom ≡ Δ.pi ((famAxConst ζ₀ ℓ₀ (p + r) t).apps
        (Fin.append (paramVars fe.np (by omega)) κ)) : .sort u)

/-- One constructor of an expanded member `j`: its field telescope `Φ` of local types, the written
domains `Φw`, the return indices, and the whole type's conversion to its telescope form. -/
structure CtorEv (fe : FormerEv E₀ ℓ₀ (p + r)) (j : Fin (p + r)) where
  nf : Nat
  Φ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ fe.np (fe.np + nf)
  u : Fin nf → Level ℓ₀
  is : Fin (fe.nidx j) → Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + nf)
  ty : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ 0
  uTy : Level ℓ₀
  ty_typed : fe.expEnv[.nil] ⊢ ty : .sort uTy
  ty_conv : fe.expEnv[.nil] ⊢ ty ≡ (fe.paramsUp (p + r) ++ Φ).pi ((famAxConst ζ₀ ℓ₀ (p + r) j).apps
    (Fin.append (paramVars fe.np (Nat.le_add_right _ _)) is)) : .sort uTy
  Φw : (g : Fin nf) → Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g)
  dom_typed : ∀ g : Fin nf, fe.expEnv[fe.paramsUp (p + r) ++ teleTake Φ g g.isLt.le] ⊢ Φw g : .sort (u g)
  ann_conv : ∀ g : Fin nf, fe.expEnv[fe.paramsUp (p + r) ++ teleTake Φ g g.isLt.le] ⊢ Φw g ≡ teleAt Φ g : .sort (u g)
  bound : ∀ g : Fin nf, fe.level = .zero ∨ u g ≤ fe.level
  exit : ∀ g : Fin nf, ExitEv fe (fe.paramsUp (p + r) ++ teleTake Φ g g.isLt.le) (Φw g) (u g)

/-- One original constructor of a primary member `s` in the public world, with the written field
domains `W` and the local types `Wu`. -/
structure PubCtorEv (fe : FormerEv E₀ ℓ₀ (p + r)) (s : Fin p) where
  nf : Nat
  cparams : Ctx (famAxSigs ζ₀ ℓ₀ p) ℓ₀ 0 fe.np
  W : Ctx (famAxSigs ζ₀ ℓ₀ p) ℓ₀ fe.np (fe.np + nf)
  isW : Fin (fe.nidx (Fin.castAdd r s)) → Expr (famAxSigs ζ₀ ℓ₀ p) ℓ₀ (fe.np + nf)
  ty : Expr (famAxSigs ζ₀ ℓ₀ p) ℓ₀ 0
  uTy : Level ℓ₀
  ty_typed : fe.pubEnv[.nil] ⊢ ty : .sort uTy
  ty_shape : ty = (cparams ++ W).pi ((famAxConst ζ₀ ℓ₀ p s).apps
    (Fin.append (paramVars fe.np (Nat.le_add_right _ _)) isW))
  uP : Fin fe.np → Level ℓ₀
  cparams_conv : ∀ q : Fin fe.np, fe.pubEnv[teleTake (closedTele (fe.paramsUp p)) q q.isLt.le] ⊢
    teleAt (closedTele cparams) q ≡ teleAt (closedTele (fe.paramsUp p)) q : .sort (uP q)
  Wu : Ctx (famAxSigs ζ₀ ℓ₀ p) ℓ₀ fe.np (fe.np + nf)
  uW : Fin nf → Level ℓ₀
  W_typed : ∀ g : Fin nf, fe.pubEnv[fe.paramsUp p ++ teleTake Wu g g.isLt.le] ⊢ teleAt W g : .sort (uW g)
  ann_conv : ∀ g : Fin nf, fe.pubEnv[fe.paramsUp p ++ teleTake Wu g g.isLt.le] ⊢ teleAt W g ≡ teleAt Wu g : .sort (uW g)


/-- The thinning of a field's support: parameters stay, the `i`-th support variable goes to its field. -/
def supportThin {np g : Nat} (L : List (Fin g)) (a : Nat) (ha : a ≤ L.length) : Fin (np + a) → Fin (np + g) :=
  fun v => if h : v.val < np then ⟨v.val, by omega⟩ else
    ⟨np + (L[v.val - np]'(by have := v.isLt; omega)).val, by
      have := (L[v.val - np]'(by have := v.isLt; omega)).isLt; omega⟩

/-- A constructor of a qualifying primary member: result level zero, one constructor, no indices. -/
def Qualifies (fe : FormerEv E₀ ℓ₀ (p + r)) (nctors : Fin p → Nat) (s : Fin p) : Prop :=
  fe.level = .zero ∧ nctors s = 1 ∧ fe.nidx (Fin.castAdd r s) = 0

/-- Per written field `g` of a qualifying constructor: its expanded and public written domains in
their own support `L g`, renaming to the full entries. -/
structure SupportEv (fe : FormerEv E₀ ℓ₀ (p + r)) {s : Fin p} (c : CtorEv fe (Fin.castAdd r s))
    (pc : PubCtorEv fe s) (hnf : pc.nf = c.nf) (L : (g : Fin c.nf) → List (Fin g.val)) (g : Fin c.nf) where
  dom : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + (L g).length)
  domW : Expr (famAxSigs ζ₀ ℓ₀ p) ℓ₀ (fe.np + (L g).length)
  uW : Level ℓ₀
  dom_ren : dom.subst (Ren.toSubst (supportThin (L g) (L g).length (Nat.le_refl _))) = c.Φw g
  domW_ren : domW.subst (Ren.toSubst (supportThin (L g) (L g).length (Nat.le_refl _))) =
    teleAt pc.W ⟨g.val, by rw [hnf]; exact g.isLt⟩


/-- The relative telescope with entry `f i` at position `i`. -/
def teleOfFn {ζ : Sigs} {ℓ a : Nat} : (n : Nat) → ((i : Fin n) → Expr ζ ℓ (a + i)) → Ctx ζ ℓ a (a + n)
  | 0, _ => .nil
  | n + 1, f => .snoc (teleOfFn n fun i => f i.castSucc) (f (Fin.last n))

/-- An exit renamed along a variable map `ρ`, componentwise: the ordinary presentation, or the
argument telescope, target and indices with `ρ` extended by the identity on the arguments. -/
def ExitRenames (fe : FormerEv E₀ ℓ₀ (p + r)) {g g' : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ 0 (fe.np + g)}
    {Γ' : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ 0 (fe.np + g')} {dom : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g)}
    {dom' : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g')} {u : Level ℓ₀}
    (ρ : Fin (fe.np + g) → Fin (fe.np + g')) :
    ExitEv fe Γ dom u → ExitEv fe Γ' dom' u → Prop
  | .ordinary O _, .ordinary O' _ => O.subst (Ren.toSubst ρ) = O'
  | .recursive arity Δ t κ _ _, .recursive arity' Δ' t' κ' _ _ =>
    arity = arity' ∧ ∃ ht : t = t', HEq (Ctx.substN (Ren.toSubst ρ) arity Δ) Δ' ∧
      ∀ i, HEq ((κ i).subst ((Ren.toSubst ρ).liftN arity)) (κ' (ht ▸ i))
  | _, _ => False


section Supported

variable (fe : FormerEv E₀ ℓ₀ (p + r)) {s : Fin p} {c : CtorEv fe (Fin.castAdd r s)} {pc : PubCtorEv fe s}
  {hnf : pc.nf = c.nf} {L : (g : Fin c.nf) → List (Fin g.val)}

/-- A support member as a field of the constructor. -/
def supportField (g : Fin c.nf) (x : Fin g.val) : Fin c.nf := ⟨x.val, Nat.lt_trans x.isLt g.isLt⟩

variable (sv : ∀ g, SupportEv fe c pc hnf L g)
  (inc : (g : Fin c.nf) → (i : Fin (L g).length) →
    Fin (fe.np + (L (supportField fe g ((L g).get i))).length) → Fin (fe.np + i))

/-- The expanded support telescope of `g`: each support member's own domain included into the
members before it. -/
def supportTele (g : Fin c.nf) : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ fe.np (fe.np + (L g).length) :=
  teleOfFn (L g).length fun i => (sv (supportField fe g ((L g).get i))).dom.subst (Ren.toSubst (inc g i))

/-- The public support telescope of `g`. -/
def supportTeleW (g : Fin c.nf) : Ctx (famAxSigs ζ₀ ℓ₀ p) ℓ₀ fe.np (fe.np + (L g).length) :=
  teleOfFn (L g).length fun i => (sv (supportField fe g ((L g).get i))).domW.subst (Ren.toSubst (inc g i))

/-- The typings of a field's support items over the support telescopes, and its exit there renaming to
the full exit. -/
structure SupportTyped (g : Fin c.nf) where
  dom_typed : fe.expEnv[fe.paramsUp (p + r) ++ supportTele fe sv inc g] ⊢ (sv g).dom : .sort (c.u g)
  domW_typed : fe.pubEnv[fe.paramsUp p ++ supportTeleW fe sv inc g] ⊢ (sv g).domW : .sort (sv g).uW
  exit : ExitEv fe (fe.paramsUp (p + r) ++ supportTele fe sv inc g) (sv g).dom (c.u g)
  exit_ren : ExitRenames fe (supportThin (L g) (L g).length (Nat.le_refl _)) exit (c.exit g)

end Supported

end Leap.SessionTheory
