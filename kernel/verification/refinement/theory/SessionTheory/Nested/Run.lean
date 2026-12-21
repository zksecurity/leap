module

public import SessionTheory.Nested.Registry

/-!
# Discovery with annotated keys

The occurrence guard scans constants in the represented argument trees. Hits use
the entire level instance and exactly the container's parameter prefix. The queue
carries the annotated specializations at the same positions as the registry.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type}

namespace Tree

def spine : Tree Hd → Tree Hd × List (Tree Hd)
  | .app f a => let (h, xs) := f.spine; (h, xs ++ [a])
  | e => (e, List.nil)

def Occurs (p : Hd → Prop) : Tree Hd → Prop
  | .const h _ => p h
  | .app f a | .lam _ _ f a | .pi _ _ f a => Occurs p f ∨ Occurs p a
  | .letE _ _ t v b => Occurs p t ∨ Occurs p v ∨ Occurs p b
  | .proj _ _ s | .mdata _ s => Occurs p s
  | _ => False

theorem Occurs.mentions {p : Hd → Prop} {e : Tree Hd} (h : e.Occurs p)
    (lit : LiteralKind → Hd → Prop) : e.erase.Mentions p lit := by
  induction e <;> simp only [Occurs, erase, DExpr.Mentions] at * <;> tauto

theorem spine_const {e : Tree Hd} {hd : Hd} {ls : List RawUniv} {args : List (Tree Hd)}
    (h : e.spine = (.const hd ls, args)) :
    e.erase.spine = (.const hd ls, args.map erase) ∧ e.Occurs (· = hd) := by
  induction e generalizing args <;> simp only [spine, Prod.mk.injEq, reduceCtorEq, false_and] at h
  case const =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  case app f a ih _ =>
    obtain ⟨xs, hx⟩ : ∃ xs, f.spine = (.const hd ls, xs) := ⟨f.spine.2, Prod.ext h.1 rfl⟩
    obtain ⟨hs, ho⟩ := ih hx
    refine ⟨?_, Or.inl ho⟩
    simp [erase, DExpr.spine, hs, ← h.2, hx]

end Tree

abbrev State (Hd Pl : Type) := List (Entry Hd Pl) × List (List (Tree Hd))

variable (cat : Catalogue Hd Pl) (primary : List Hd) (privAt : Nat → Hd)
    (np : Nat) (lsB : List RawUniv)

def Hit (reg : List (Entry Hd Pl)) (e : Tree Hd) (hd : Hd) (ls : List RawUniv)
    (args : List (Tree Hd)) (ci : Container Hd Pl) : Prop :=
  e.spine = (.const hd ls, args) ∧ cat hd = some ci ∧ ls.length = ci.nlevels ∧
  ci.nparams ≤ args.length ∧ ∃ d ∈ args.take ci.nparams,
    d.Occurs (fun x => x ∈ primary ∨ ∃ a, a < reg.length ∧ privAt a = x)

def privateApp (cb a : Nat) (tail : List (Tree Hd)) : Tree Hd :=
  (List.ofFn (fun j : Fin np => Tree.bound (cb + (np - 1 - j.val))) ++ tail).foldl .app
    (.const (privAt a) lsB)

/-- Either select an existing position or append a complete sibling group. -/
inductive Select (ls : List RawUniv) (ci : Container Hd Pl) (ds : List (Tree Hd)) :
    State Hd Pl → Nat → State Hd Pl → Prop where
  | existing {σ : State Hd Pl} (a : Fin σ.1.length) :
      σ.1[a].key = ⟨ci.occ, ci.sortIdx, ls, ds⟩ → Select ls ci ds σ a.val σ
  | allocate {σ : State Hd Pl} {es} :
      (∀ e ∈ σ.1, e.key ≠ ⟨ci.occ, ci.sortIdx, ls, ds⟩) →
      Siblings ls ci ds es → ci.sortIdx < es.length →
      Select ls ci ds σ (σ.1.length + ci.sortIdx) (σ.1 ++ es, σ.2 ++ es.map Entry.bodies)

inductive Body : Nat → Tree Hd → State Hd Pl → Tree Hd → State Hd Pl → Prop where
  | hit {cb f a hd ls args ci ds σ i τ} :
      Hit cat primary privAt σ.1 (.app f a) hd ls args ci →
      (args.take ci.nparams).mapM (Tree.abstractParam np cb 0) = some ds →
      Select ls ci ds σ i τ →
      Body cb (.app f a) σ (privateApp privAt np lsB cb i (args.drop ci.nparams)) τ
  | app {cb f a f' a' σ τ υ} :
      (¬ ∃ hd ls args ci, Hit cat primary privAt σ.1 (.app f a) hd ls args ci) →
      Body cb f σ f' τ → Body cb a τ a' υ → Body cb (.app f a) σ (.app f' a') υ
  | pi {cb n bi t b t' b' σ τ υ} :
      Body cb t σ t' τ → Body (cb + 1) b τ b' υ →
      Body cb (.pi n bi t b) σ (.pi n bi t' b') υ
  | lam {cb n bi t b t' b' σ τ υ} :
      Body cb t σ t' τ → Body (cb + 1) b τ b' υ →
      Body cb (.lam n bi t b) σ (.lam n bi t' b') υ
  | letE {cb n nd t v b t' v' b' σ τ υ ω} :
      Body cb t σ t' τ → Body cb v τ v' υ → Body (cb + 1) b υ b' ω →
      Body cb (.letE n nd t v b) σ (.letE n nd t' v' b') ω
  | proj {cb n i x x' σ τ} : Body cb x σ x' τ → Body cb (.proj n i x) σ (.proj n i x') τ
  | mdata {cb md x x' σ τ} : Body cb x σ x' τ → Body cb (.mdata md x) σ (.mdata md x') τ
  | leaf {cb e σ} :
      (match e with
       | .bound _ | .sort _ | .natLit _ | .strLit _ | .byteArrayLit _ | .const _ _ => True
       | _ => False) →
      Body cb e σ e σ

inductive Ctors : List (Tree Hd) → State Hd Pl → List (Tree Hd) → State Hd Pl → Prop where
  | nil {σ} : Ctors List.nil σ List.nil σ
  | cons {c cs c' cs' σ τ υ} : Body cat primary privAt np lsB 0 c σ c' τ →
      Ctors cs τ cs' υ → Ctors (c :: cs) σ (c' :: cs') υ

inductive Queue : List (Entry Hd Pl) → List (List (Tree Hd)) → List (List (Tree Hd)) →
    List (Entry Hd Pl) → Prop where
  | done {reg} : Queue reg List.nil List.nil reg
  | step {item rest outs outss reg₀ reg₁ q₁ regF} :
      Ctors cat primary privAt np lsB item (reg₀, rest) outs (reg₁, q₁) →
      Queue reg₁ q₁ outss regF → Queue reg₀ (item :: rest) (outs :: outss) regF

variable {cat primary privAt np lsB}

theorem Body.valid {cb e σ out τ} (h : Body cat primary privAt np lsB cb e σ out τ)
    (coh : Coherent cat) (v : Valid cat σ.1) : Valid cat τ.1 := by
  induction h with
  | hit hh _ sel =>
    cases sel with
    | existing => exact v
    | allocate miss hs _ => exact v.append coh hh.2.1 hs miss
  | app _ _ _ ih ih' | pi _ _ ih ih' | lam _ _ ih ih' => exact ih' (ih v)
  | letE _ _ _ ih ih' ih'' => exact ih'' (ih' (ih v))
  | proj _ ih | mdata _ ih => exact ih v
  | leaf => exact v

theorem Ctors.valid {cs σ outs τ} (h : Ctors cat primary privAt np lsB cs σ outs τ)
    (coh : Coherent cat) (v : Valid cat σ.1) : Valid cat τ.1 := by
  induction h with
  | nil => exact v
  | cons hb _ ih => exact ih (hb.valid coh v)

theorem Queue.valid {reg q outs reg'} (h : Queue cat primary privAt np lsB reg q outs reg')
    (coh : Coherent cat) (v : Valid cat reg) : Valid cat reg' := by
  induction h with
  | done => exact v
  | step hc _ ih => exact ih (hc.valid coh v)

end Leap.SessionTheory.Nested
