module

public import Model.Inductive.BlockSupport

/-!
# Inductive block arm interface (milestone 1c)

Public façade for inductive blocks: re-exports `BlockDecl`, `BlockDecl.rename`, `BlockFresh`,
`BlockRows`, `BlockCheckEv`, `Pred.Provenance`, `provenance_seed`, `provenance_ext`,
`Provenance.{former_extra, recursor_rules_oriented, recursor_head_typed}`, the `BlockRows.*`
lemmas, `blockPred`, `block_wf`, and `block_supported`, and instantiates `extendBlock`,
`extendBlock_rows`, `provenance_block`, `extendBlock_unsafe`, and `extendBlock_safe_shape`
against `block_supported`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

/-- Predecessor extension for an inductive block. -/
noncomputable def extendBlock (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance) : Pred :=
  extendBlock_of_supported block_supported P hrows ev hprov

/-- Row list of `extendBlock`. -/
theorem extendBlock_rows (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance) :
    (extendBlock P hrows ev hprov).rows =
      P.rows ++ rs.filter (fun r => !r.unsafeFlag && !r.partialFlag) :=
  extendBlock_rows_of_supported block_supported P hrows ev hprov

/-- `extendBlock` preserves `Pred.Provenance`. -/
theorem provenance_block (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance) :
    (extendBlock P hrows ev hprov).Provenance :=
  provenance_block_of_supported block_supported P hrows ev hprov

/-- Unsafe inductive block: `extendBlock` leaves `P` unchanged. -/
theorem extendBlock_unsafe (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance)
    (hflag : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false) :
    extendBlock P hrows ev hprov = P :=
  extendBlock_unsafe_of_supported block_supported P hrows ev hprov hflag

/-- Safe inductive block: `extendBlock` snocs one `.inductive I` entry onto `P.E`, extends `P.ρ`
monotonically, binds every submitted former/constructor and generated recursor at `Head.here` with
matching metadata and submitted row signatures, and binds no other new names. -/
theorem extendBlock_safe_shape (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true) :
    let P' := extendBlock P hrows ev hprov
    ∃ (ι : IndSig) (I : Metalean.Inductive P.ζ ι)
      (ρ' : Roles (P.E.snoc (.inductive I)) P.pre.step),
      (⟨P'.ζ, P'.E, P'.pre, P'.ρ⟩ :
        Σ ζ : Sigs, Σ E : Env ζ, Σ pre : punitEnv.as ⟶ E.as, Roles E pre) =
      ⟨P.ζ.snoc (.inductive ι), P.E.snoc (.inductive I), P.pre.step, ρ'⟩ ∧
      Roles.Extends P.ρ ρ' (Env.Prefix.step .refl) ∧
      ι.nparams = b.params ∧
      (∃ d, ρ'.indDecor Head.here = some d ∧
        ∃ hs : b.types.length = ι.nsorts,
          ∀ i : Fin b.types.length,
            let t := b.types[i]
            let s : Fin ι.nsorts := i.cast hs
            ρ'.coord t.sig.name = some (.ind Head.here s) ∧
            ι.nindices s = t.indices ∧
            ρ'.coord (.str t.sig.name "rec") = some (.recr Head.here (.inl s)) ∧
            t.isImpredicative = d.isImpredicative ∧
            t.isK = d.isK ∧
            t.hasProjections = d.hasProjections s ∧
            t.hasEta = d.hasEta s ∧
            t.hasLargeElim = !d.onlyProp ∧
            (∃ r ∈ rs, r.name = t.sig.name ∧ r.params = t.sig.params ∧ r.type = t.sig.type ∧
              r.unsafeFlag = false ∧ r.partialFlag = false) ∧
            ∃ hc : t.ctors.length = ι.nctors s,
              ∀ j : Fin t.ctors.length,
                let c := t.ctors[j]
                ρ'.coord c.sig.name = some (.ctor Head.here s (j.cast hc)) ∧
                ι.allCtorArity (.inl s) (j.cast hc) = c.fields ∧
                ∃ r ∈ rs, r.name = c.sig.name ∧ r.params = c.sig.params ∧ r.type = c.sig.type ∧
                  r.unsafeFlag = false ∧ r.partialFlag = false) ∧
      (∀ t₀, b.types.head? = some t₀ → ∀ a : Fin ι.nnested,
        ρ'.coord (.str t₀.sig.name s!"rec_{a.val + 1}") = some (.recr Head.here (.inr a))) ∧
      (∀ n rc, ρ'.coord n = some rc →
        (∃ rc₀, P.ρ.coord n = some rc₀ ∧ rc = rc₀.map (Sigs.Prefix.step .refl)) ∨
        (n ∈ rs.map (·.name) ∧
          ((∃ t ∈ b.types, n = t.sig.name ∨ ∃ c ∈ t.ctors, n = c.sig.name) ∨
           ∃ s : ι.SortIdx, rc = .recr Head.here s))) :=
  extendBlock_safe_shape_of_supported block_supported P hrows ev hprov hsafe

end Model
