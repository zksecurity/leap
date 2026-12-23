module

public import SessionTheory.Nested.Run

/-!
# Positionwise projection of discovery

The semantic derivation remembers the actual position of a hit. It has neither
a freshness check on projected keys nor a negative test on an erased spine.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type}

def eraseCatalogue (cat : Catalogue Hd Pl) (hd : Hd) : Option (ContainerAt Hd Pl) :=
  (cat hd).map Container.erase

def eraseState (s : State Hd Pl) : RunState Hd Pl :=
  (s.1.map Entry.erase, s.2.map (List.map Tree.erase))

variable {cat : Catalogue Hd Pl} {primary : List Hd} {privAt : Nat → Hd}
    {np : Nat} {lsB : List RawUniv}

theorem Hit.erase {reg e hd ls args ci} (h : Hit cat primary privAt reg e hd ls args ci)
    (lit : LiteralKind → Hd → Prop) :
    ContainerHit (eraseCatalogue cat) primary privAt lit (reg.map Entry.erase)
      e.erase hd ls (args.map Tree.erase) ci.erase := by
  obtain ⟨hs, hc, hl, hn, d, hm, ho⟩ := h
  refine ⟨(Tree.spine_const hs).1, by simp [eraseCatalogue, hc], hl,
    by simpa [Container.erase] using hn, d.erase, ?_, ?_⟩
  · rw [← List.map_take]; exact List.mem_map_of_mem hm
  · simpa only [List.length_map] using ho.mentions lit

private theorem erase_apps (args : List (Tree Hd)) (e : Tree Hd) :
    (args.foldl .app e).erase = (args.map Tree.erase).foldl .app e.erase := by
  induction args generalizing e with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem erase_privateApp (cb i : Nat) (tail : List (Tree Hd)) :
    (privateApp privAt np lsB cb i tail).erase =
      privApp privAt np lsB cb i (tail.map Tree.erase) := by
  simp [privateApp, privApp, erase_apps, List.map_ofFn, Function.comp_def, Tree.erase]

/-- At the chosen position the projected key matches even if another key erases to it. -/
theorem Select.position {ls} {ci : Container Hd Pl} {ds σ i τ} (h : Select ls ci ds σ i τ)
    (self : ci.siblingOccs[ci.sortIdx]? = some ci.occ) :
    ∃ hi : i < τ.1.length, τ.1[i].key = ⟨ci.occ, ci.sortIdx, ls, ds⟩ := by
  cases h with
  | existing a ha => exact ⟨a.isLt, ha⟩
  | @allocate es _ hs hi =>
    obtain ⟨o, ho, hk⟩ := hs.keyAt hi
    have := Option.some.inj (ho.symm.trans self)
    subst o
    refine ⟨by simp [hi], ?_⟩
    simpa [List.getElem_append_right] using hk

/-- An allocation appends exactly the specialized bodies of one contiguous group. -/
def Delta (ci : ContainerAt Hd Pl) (ls : List RawUniv) (ds : List (DExpr Hd))
    (σ : RunState Hd Pl) (i : Nat) (τ : RunState Hd Pl) : Prop :=
  (τ = σ ∧ i < σ.1.length) ∨
    ∃ es, SiblingsAt ls ci ds es ∧ i = σ.1.length + ci.sortIdx ∧
      τ = (σ.1 ++ es, σ.2 ++ es.map AuxEntryAt.specializedCtorBodies)

theorem Select.delta {ls} {ci : Container Hd Pl} {ds σ i τ} (h : Select ls ci ds σ i τ) :
    Delta ci.erase ls (ds.map Tree.erase) (eraseState σ) i (eraseState τ) := by
  cases h with
  | existing _ _ => exact .inl ⟨rfl, by simp [eraseState]⟩
  | @allocate es _ hs _ =>
    refine .inr ⟨es.map Entry.erase, hs.erase, by simp [eraseState, Container.erase], ?_⟩
    simp [eraseState, List.map_map, Function.comp_def, Entry.erase]

section
variable (catalogue : Hd → Option (ContainerAt Hd Pl)) (heads : List Hd) (priv : Nat → Hd)
    (lit : LiteralKind → Hd → Prop) (n : Nat) (levels : List RawUniv)

inductive Positive : Nat → DExpr Hd → RunState Hd Pl → DExpr Hd → RunState Hd Pl → Prop where
  | hit {cb e hd ls args ci ds σ i τ} :
      ContainerHit catalogue heads priv lit σ.1 e hd ls args ci →
      (args.take ci.nparams).mapM (DExpr.abstractParam n cb 0) = some ds →
      Delta ci ls ds σ i τ →
      (∃ hi : i < τ.1.length, τ.1[i].key = ⟨ci.occ, ci.sortIdx, ls, ds⟩) →
      Positive cb e σ (privApp priv n levels cb i (args.drop ci.nparams)) τ
  | app {cb f a f' a' σ τ υ} :
      Positive cb f σ f' τ → Positive cb a τ a' υ → Positive cb (.app f a) σ (.app f' a') υ
  | pi {cb t b t' b' σ τ υ} :
      Positive cb t σ t' τ → Positive (cb + 1) b τ b' υ → Positive cb (.pi t b) σ (.pi t' b') υ
  | lam {cb t b t' b' σ τ υ} :
      Positive cb t σ t' τ → Positive (cb + 1) b τ b' υ → Positive cb (.lam t b) σ (.lam t' b') υ
  | letE {cb t v b t' v' b' σ τ υ ω} :
      Positive cb t σ t' τ → Positive cb v τ v' υ → Positive (cb + 1) b υ b' ω →
      Positive cb (.letE t v b) σ (.letE t' v' b') ω
  | proj {cb o i x x' σ τ} : Positive cb x σ x' τ → Positive cb (.proj o i x) σ (.proj o i x') τ
  | leaf {cb e σ} :
      (match e with
       | .bound _ | .sort _ | .natLit _ | .strLit _ | .byteArrayLit _ | .const _ _ => True
       | _ => False) →
      Positive cb e σ e σ

inductive PositiveCtors : List (DExpr Hd) → RunState Hd Pl → List (DExpr Hd) → RunState Hd Pl → Prop where
  | nil {σ} : PositiveCtors List.nil σ List.nil σ
  | cons {c cs c' cs' σ τ υ} : Positive catalogue heads priv lit n levels 0 c σ c' τ →
      PositiveCtors cs τ cs' υ → PositiveCtors (c :: cs) σ (c' :: cs') υ

inductive PositiveQueue : List (AuxEntryAt Hd Pl) → List (List (DExpr Hd)) → List (List (DExpr Hd)) →
    List (AuxEntryAt Hd Pl) → Prop where
  | done {reg} : PositiveQueue reg List.nil List.nil reg
  | step {item rest outs outss reg₀ reg₁ q₁ regF} :
      PositiveCtors catalogue heads priv lit n levels item (reg₀, rest) outs (reg₁, q₁) →
      PositiveQueue reg₁ q₁ outss regF → PositiveQueue reg₀ (item :: rest) (outs :: outss) regF
end

variable (lit : LiteralKind → Hd → Prop)

theorem Body.project {cb e σ out τ} (h : Body cat primary privAt np lsB cb e σ out τ)
    (coh : Coherent cat) :
    Positive (eraseCatalogue cat) primary privAt lit np lsB cb e.erase (eraseState σ)
      out.erase (eraseState τ) := by
  induction h with
  | hit hh ha hs =>
    obtain ⟨hi, hk⟩ := hs.position (coh.1 _ _ hh.2.1)
    rw [erase_privateApp, List.map_drop]
    refine .hit (hh.erase lit) (erase_params ha) hs.delta ⟨by simpa [eraseState] using hi, ?_⟩
    simp only [eraseState, List.getElem_map, Entry.erase, hk]
    rfl
  | app _ _ _ ih ih' => exact .app ih ih'
  | pi _ _ ih ih' => exact .pi ih ih'
  | lam _ _ ih ih' => exact .lam ih ih'
  | letE _ _ _ ih ih' ih'' => exact .letE ih ih' ih''
  | proj _ ih => exact .proj ih
  | mdata _ ih => exact ih
  | @leaf _ e _ hl => cases e <;> first | exact .leaf trivial | contradiction

theorem Ctors.project {cs σ outs τ} (h : Ctors cat primary privAt np lsB cs σ outs τ)
    (coh : Coherent cat) :
    PositiveCtors (eraseCatalogue cat) primary privAt lit np lsB (cs.map Tree.erase)
      (eraseState σ) (outs.map Tree.erase) (eraseState τ) := by
  induction h with
  | nil => exact .nil
  | cons hb _ ih => exact .cons (hb.project lit coh) ih

theorem Queue.project {reg q outs reg'} (h : Queue cat primary privAt np lsB reg q outs reg')
    (coh : Coherent cat) :
    PositiveQueue (eraseCatalogue cat) primary privAt lit np lsB (reg.map Entry.erase)
      (q.map (List.map Tree.erase)) (outs.map (List.map Tree.erase)) (reg'.map Entry.erase) := by
  induction h with
  | done => exact .done
  | step hc _ ih => exact .step (hc.project lit coh) ih

end Leap.SessionTheory.Nested
