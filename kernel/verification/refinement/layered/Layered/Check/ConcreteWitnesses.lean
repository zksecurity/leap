/-
Concrete witnesses on the post-re-pin extraction (`aeneas-pp @ 03c159c3`):
1. `vec_insert_empty_ok`: `alloc.vec.Vec.insert (alloc.vec.Vec.new U32) 0#usize u` succeeds with
   `v'.val = [u]` (the `i.val ≤ v.length` fix that unblocks zero-param non-`Prop` inductives).
2. Concrete `InductiveBlockWF` + `EnvWF` + `Entry.SetSupported` witnesses for real inductive
   blocks: `Nat`, `Bool`, `Eq`, `List`, `Vec`, and nested `Tree` (`List Tree → Tree`), plus
   set-theoretic consistency (`Env.Con ∧ ¬ ∃ e, E[.nil] ⊢ e : Expr.falseTy`) of `treeEnv` and
   of the combined `punitEnv ⟶ Nat ⟶ Bool ⟶ Eq ⟶ List ⟶ Vec` chain.
-/

import Layered.Check.EntryPointsSoundness
import Metalean.Metatheory.NestedExamples

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel
open Metalean Layered.Check

namespace Layered.Check.ConcreteWitnesses

/-! ### 1. `Vec.insert` at index `0` on an empty `Vec` -/

/-- Direct witness on `aeneas-pp @ 03c159c3`: inserting into an empty `Vec` at index `0`
succeeds and yields the singleton `[u]`. -/
theorem vec_insert_empty_ok (u : U32) :
    ∃ v' : alloc.vec.Vec U32,
      alloc.vec.Vec.insert (alloc.vec.Vec.new U32) 0#usize u = Result.ok v' ∧
      v'.val = [u] := by
  have hpos : 0 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h]
    · rw [U32.max_eq]; decide
    · rw [U64.max_eq]; decide
  have h1 : ([u] : List U32).length ≤ Usize.max := by
    change 1 ≤ Usize.max; omega
  refine ⟨alloc.vec.Vec.from [u] h1, ?_, rfl⟩
  unfold alloc.vec.Vec.insert
  simp [alloc.vec.Vec.new, alloc.vec.Vec.from, alloc.vec.Vec.length, alloc.vec.Vec.val, hpos]

/-! ### 2. Concrete `InductiveBlockWF`, `EnvWF`, and `Entry.SetSupported` for `Nat`, `Bool`, `Eq`, `List`, `Vec`, `Tree` -/

theorem nat_concrete_admit_setSupported {ζ₀ : Sigs} (E₀ : Env ζ₀) (hE₀ : EnvWF E₀) :
    InductiveBlockWF E₀ (Metalean.Nat.block (ζ := ζ₀)) ∧
    EnvWF (E₀.snoc (.inductive (Metalean.Nat.block (ζ := ζ₀)))) ∧
    Entry.SetSupported E₀ (.inductive (Metalean.Nat.block (ζ := ζ₀))) :=
  nat_block_admit_and_setSupported E₀ hE₀

theorem bool_concrete_admit_setSupported {ζ₀ : Sigs} (E₀ : Env ζ₀) (hE₀ : EnvWF E₀) :
    InductiveBlockWF E₀ (Metalean.Bool.block (ζ := ζ₀)) ∧
    EnvWF (E₀.snoc (.inductive (Metalean.Bool.block (ζ := ζ₀)))) ∧
    Entry.SetSupported E₀ (.inductive (Metalean.Bool.block (ζ := ζ₀))) :=
  bool_block_admit_and_setSupported E₀ hE₀

/-- Concrete `Eq.{u} (α : Sort u) (a : α) : α → Prop` admission and `SetSupported` witness. -/
theorem eq_concrete_admit_setSupported {ζ₀ : Sigs} (E₀ : Env ζ₀) (hE₀ : EnvWF E₀) :
    InductiveBlockWF E₀ (Metalean.Eq.block (ζ := ζ₀)) ∧
    EnvWF (E₀.snoc (.inductive (Metalean.Eq.block (ζ := ζ₀)))) ∧
    Entry.SetSupported E₀ (.inductive (Metalean.Eq.block (ζ := ζ₀))) := by
  have hwf : InductiveBlockWF E₀ (Metalean.Eq.block (ζ := ζ₀)) := by
    refine ⟨?_, ?_, ?_, fun a => Fin.elim0 a⟩
    · refine .snoc (.snoc .nil ⟨.succ (.param 0), trivial, .sortDF⟩)
        ⟨.param 0, trivial, .var (v := (0 : Var 1)) .sortDF⟩
    · intro ⟨s, hs⟩
      match s, hs with
      | 0, _ =>
        exact .snoc .nil ⟨.param 0, trivial, .var (v := (0 : Var 2)) .sortDF⟩
    · intro ⟨s, hs⟩ ⟨c, hc⟩
      match s, hs, c, hc with
      | 0, _, 0, _ =>
        refine ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun ⟨i, hi⟩ => ?_⟩
        match i, hi with
        | 0, _ =>
          exact .var (v := ⟨1, by dsimp [Eq.sig, Eq.ctorSig]; omega⟩)
            (.var (v := (0 : Var 2)) .sortDF)
  have hsmall : (Metalean.Eq.block (ζ := ζ₀)).SetSmall E₀ :=
    ⟨rfl, fun _ _ f => Fin.elim0 f, fun _ _ f => Fin.elim0 f⟩
  exact ⟨hwf, .snoc hE₀ (.inductive hwf), Or.inl hsmall⟩

/-- Concrete `List.{u} (α : Type u) : Type u` admission and `SetSupported` witness. -/
theorem list_concrete_admit_setSupported {ζ₀ : Sigs} (E₀ : Env ζ₀) (hE₀ : EnvWF E₀) :
    InductiveBlockWF E₀ (Metalean.List.block (ζ := ζ₀)) ∧
    EnvWF (E₀.snoc (.inductive (Metalean.List.block (ζ := ζ₀)))) ∧
    Entry.SetSupported E₀ (.inductive (Metalean.List.block (ζ := ζ₀))) := by
  have hwf : InductiveBlockWF E₀ (Metalean.List.block (ζ := ζ₀)) := by
    refine ⟨?_, ?_, ?_, fun a => Fin.elim0 a⟩
    · exact .snoc .nil ⟨.succ (.succ (.param 0)), trivial, .sortDF⟩
    · intro _; exact .nil
    · intro ⟨s, hs⟩ ⟨c, hc⟩
      match s, hs, c, hc with
      | 0, _, 0, _ =>
        exact ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩
      | 0, _, 1, _ =>
        exact ⟨fun ⟨f, hf⟩ => match f, hf with
          | 0, _ => ⟨.var (v := (0 : Var 1)) .sortDF⟩,
          fun ⟨r, hr⟩ => match r, hr with
          | 0, _ => ⟨.nil, fun i => Fin.elim0 i⟩,
          fun i => Fin.elim0 i⟩
  have hsmall : (Metalean.List.block (ζ := ζ₀)).SetSmall E₀ := by
    refine ⟨rfl, fun ⟨s, hs⟩ ⟨c, hc⟩ f => ?_, fun ⟨s, hs⟩ ⟨c, hc⟩ ⟨r, hr⟩ => ?_⟩
    · match s, hs, c, hc with
      | 0, _, 0, _ => exact Fin.elim0 f
      | 0, _, 1, _ =>
        intro ν
        change Nat.imax ((Level.succ (.param 0)).eval ν) ((Level.succ (.param 0)).eval ν) ≤
          (Level.succ (.param 0)).eval ν
        simp [Nat.imax]
    · match s, hs, c, hc, r, hr with
      | 0, _, 1, _, 0, _ =>
        exact ⟨.nil, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  exact ⟨hwf, .snoc hE₀ (.inductive hwf), Or.inl hsmall⟩

/-- Signature of `Vec.{u} (α : Type u) : Nat → Type u` (`nil`, `cons`). -/
abbrev vecSig : IndSig where
  nlevels := 1
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := Metalean.NestedExamples.fin1 1
  nctors := Metalean.NestedExamples.fin1 2
  ctors := Metalean.NestedExamples.fin1 (Metalean.NestedExamples.fin2
    ⟨0, 0, Fin.elim0, Fin.elim0⟩
    ⟨2, 1, Metalean.NestedExamples.fin1 0, Metalean.NestedExamples.fin1 (.inl 0)⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

/-- Block for `Vec.{u} (α : Type u) : Nat → Type u` over an environment holding `Nat` at `ηNat`. -/
abbrev vecBlock {ζ : Sigs} (ηNat : Head ζ (.inductive Metalean.Nat.sig)) : Inductive ζ vecSig where
  level := .succ (.param 0)
  params := #t[.sort (.succ (.param 0))]
  indices _ := #t[Expr.ind ηNat 0 ![] ![] ![]]
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
      ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun _ => Expr.ctor ηNat 0 0 ![] ![] ![] ![]⟩
    | ⟨0, _⟩, ⟨1, _⟩ =>
      ⟨fun | ⟨0, _⟩ => ⟨Expr.ind ηNat 0 ![] ![] ![], .one⟩
           | ⟨1, _⟩ => ⟨Expr.var ⟨0, by dsimp [vecSig]; omega⟩, .succ (.param 0)⟩,
       fun | ⟨0, _⟩ => ⟨.nil, fun _ => Expr.var ⟨1, by dsimp [vecSig]; omega⟩, fun _ => by simp [Expr.NoSelfCtorRecr]⟩,
       fun _ => Expr.ctor ηNat 0 1 ![] ![] ![] ![Expr.var ⟨1, by dsimp [vecSig]; omega⟩]⟩
  auxSorts := fun a => Fin.elim0 a

/-- Concrete `Vec.{u} (α : Type u) : Nat → Type u` admission and `SetSupported` witness. -/
theorem vec_concrete_admit_setSupported {ζ₀ : Sigs} (E₀ : Env ζ₀) (hE₀ : EnvWF E₀)
    (ηNat : Head ζ₀ (.inductive Metalean.Nat.sig))
    (hNat : (E₀.get ηNat).block = Metalean.Nat.block) :
    InductiveBlockWF E₀ (vecBlock ηNat) ∧
    EnvWF (E₀.snoc (.inductive (vecBlock ηNat))) ∧
    Entry.SetSupported E₀ (.inductive (vecBlock ηNat)) := by
  have hNatTy : ∀ {ℓ n : Nat} {Γ : Metalean.Ctx ζ₀ ℓ 0 n},
      E₀[Γ] ⊢ (Expr.ind ηNat 0 ![] ![] ![] : Expr ζ₀ ℓ n) : .sort .one := by
    intro ℓ n Γ
    have h := @Defeq.indDF ζ₀ E₀ ℓ n Γ Metalean.Nat.sig ηNat 0 ![] ![] ![] ![] ![] nofun nofun
    simpa [hNat, Metalean.Nat.block, Level.one] using h
  have hZeroTy : ∀ {ℓ n : Nat} {Γ : Metalean.Ctx ζ₀ ℓ 0 n},
      E₀[Γ] ⊢ (Expr.ctor ηNat 0 0 ![] ![] ![] ![] : Expr ζ₀ ℓ n) : Expr.ind ηNat 0 ![] ![] ![] := by
    intro ℓ n Γ
    simpa [Expr.zero, Expr.nat] using Expr.zero_typed (E := E₀) (Γ := Γ) (η := ηNat)
  have hSuccTy : ∀ {ℓ n : Nat} {Γ : Metalean.Ctx ζ₀ ℓ 0 n} {e : Expr ζ₀ ℓ n},
      E₀[Γ] ⊢ e : Expr.ind ηNat 0 ![] ![] ![] →
      E₀[Γ] ⊢ (Expr.ctor ηNat 0 1 ![] ![] ![] ![e] : Expr ζ₀ ℓ n) : Expr.ind ηNat 0 ![] ![] ![] := by
    intro ℓ n Γ e he
    simpa [Expr.succ, Expr.nat] using Expr.succ_congr (E := E₀) (Γ := Γ) (η := ηNat) he
  have hwf : InductiveBlockWF E₀ (vecBlock ηNat) := by
    refine ⟨?_, ?_, ?_, fun a => Fin.elim0 a⟩
    · exact .snoc .nil ⟨.succ (.succ (.param 0)), trivial, .sortDF⟩
    · intro ⟨s, hs⟩
      match s, hs with
      | 0, _ => exact .snoc .nil ⟨.one, trivial, hNatTy⟩
    · intro ⟨s, hs⟩ ⟨c, hc⟩
      match s, hs, c, hc with
      | 0, _, 0, _ =>
        refine ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun ⟨i, hi⟩ => ?_⟩
        match i, hi with
        | 0, _ =>
          simpa [Inductive.indexType, vecBlock, Ctx.proj, Ctx.get, Expr.rename,
            Expr.inst_ind, Expr.subst, Matrix.empty_eq] using hZeroTy
      | 0, _, 1, _ =>
        have hget1 : ((vecBlock ηNat).params ++ ((vecBlock ηNat).ctors 0 1).ordinaryTele).get (1 : Var 3) =
            Expr.ind ηNat 0 ![] ![] ![] := by
          simp [Ctx.get, Ctor.ordinaryTele, Ctor.ordinaryTeleAux,
            Expr.wk, Expr.wkFrom, Expr.rename, Matrix.empty_eq]
        have hv1 : E₀[(vecBlock ηNat).params ++ ((vecBlock ηNat).ctors 0 1).ordinaryTele] ⊢
            (Expr.var (1 : Var 3) : Expr ζ₀ 1 3) : Expr.ind ηNat 0 ![] ![] ![] :=
          hget1 ▸ Defeq.var (v := (1 : Var 3)) (hget1.symm ▸ hNatTy)
        refine ⟨fun ⟨f, hf⟩ => ?_, fun ⟨r, hr⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
        · match f, hf with
          | 0, _ => exact ⟨hNatTy⟩
          | 1, _ => exact ⟨.var (v := (0 : Var 2)) .sortDF⟩
        · match r, hr with
          | 0, _ =>
            refine ⟨.nil, fun ⟨i, hi⟩ => ?_⟩
            match i, hi with
            | 0, _ =>
              have hmap := DefeqR.map
                (Env.Prefix.step .refl : E₀.as ⟶ (E₀.snoc (.inductive (vecBlock ηNat))).as)
                (K₁ := .all) (K₂ := .noRec) (fun _ _ _ => trivial) hv1
              have htyEq : (E₀.snoc (.inductive (vecBlock ηNat))).allIndexType .here Level.param
                  ((vecSig.ctors ⟨0, by decide⟩ ⟨1, by decide⟩).recursiveTarget ⟨0, by decide⟩)
                  (fun p => Expr.var ⟨p.val, by dsimp [vecSig]; omega⟩)
                  (((vecBlock ηNat).ctors ⟨0, by decide⟩ ⟨1, by decide⟩).recursive ⟨0, by decide⟩).indices ⟨0, by decide⟩ =
                  (Expr.ind ηNat 0 ![] ![] ![] : Expr ζ₀ 1 3).map (.step .refl) := by
                simp [Env.allIndexType, Env.get, Entry.map, Entry.block, Inductive.indexType, Inductive.map, vecBlock,
                  Ctx.proj, Expr.inst_ind, Expr.map, Head.map, Matrix.empty_eq]
              rw [htyEq]
              exact hmap
        · match i, hi with
          | 0, _ =>
            simpa [Inductive.indexType, vecBlock, Ctx.proj, Ctx.get, Expr.rename,
              Expr.inst_ind, Expr.subst, Matrix.empty_eq] using hSuccTy hv1
  have hsmall : (vecBlock ηNat).SetSmall E₀ := by
    refine ⟨rfl, fun ⟨s, hs⟩ ⟨c, hc⟩ ⟨f, hf⟩ => ?_, fun ⟨s, hs⟩ ⟨c, hc⟩ ⟨r, hr⟩ => ?_⟩
    · match s, hs, c, hc, f, hf with
      | 0, _, 1, _, 0, _ =>
        intro ν
        change Nat.imax 1 (ν 0 + 1) ≤ ν 0 + 1
        simp [Nat.imax]
      | 0, _, 1, _, 1, _ =>
        intro ν
        change Nat.imax (ν 0 + 1) (ν 0 + 1) ≤ ν 0 + 1
        simp [Nat.imax]
    · match s, hs, c, hc, r, hr with
      | 0, _, 1, _, 0, _ =>
        have hget1 : ((vecBlock ηNat).params ++ ((vecBlock ηNat).ctors 0 1).ordinaryTele).get (1 : Var 3) =
            Expr.ind ηNat 0 ![] ![] ![] := by
          simp [Ctx.get, Ctor.ordinaryTele, Ctor.ordinaryTeleAux,
            Expr.wk, Expr.wkFrom, Expr.rename, Matrix.empty_eq]
        refine ⟨.nil, fun _ => Expr.var (1 : Var 3), fun _ => rfl, fun ⟨i, hi⟩ => ?_⟩
        match i, hi with
        | 0, _ =>
          simpa [Inductive.indexType, vecBlock, Ctx.proj, Ctx.get, Expr.rename,
            Expr.inst_ind, Expr.subst, Matrix.empty_eq] using
            (hget1 ▸ Defeq.var (v := (1 : Var 3)) (hget1.symm ▸ hNatTy))
  exact ⟨hwf, .snoc hE₀ (.inductive hwf), Or.inl hsmall⟩

/-- Positive-level nested admission certificate for `Tree : Type | node : List Tree → Tree`
over `Metalean.NestedExamples.listEnv`. -/
theorem treeBlock_nestedSupported :
    Metalean.NestedExamples.treeBlock.NestedSupported Metalean.NestedExamples.listEnv := by
  let E₀ := Metalean.NestedExamples.listEnv
  let I := Metalean.NestedExamples.treeBlock
  refine ⟨le_rfl, fun _ _ f => Fin.elim0 f, ?_, fun _ _ _ i => Fin.elim0 i, ?_, ?_⟩
  · intro ⟨s, hs⟩ ⟨c, hc⟩ ⟨r, hr⟩
    match s, hs, c, hc, r, hr with
    | 0, _, 0, _, 0, _ => exact .nil
  · intro ⟨s, hs⟩ ⟨c, hc⟩ ⟨r, hr⟩ ⟨a, ha⟩ _ ⟨q, hq⟩
    match s, hs, c, hc, r, hr, a, ha, q, hq with
    | 0, _, 0, _, 0, _, 0, _, 0, _ =>
      exact ⟨⟨funext fun x => Fin.elim0 x, fun p => Fin.elim0 p⟩, fun i => Fin.elim0 i⟩
  · let st0 : NestedState E₀ I := NestedState.ofAux I ⟨0, by decide⟩
    let S : Fin 1 → NestedState E₀ I := fun _ => st0
    refine ⟨1, S, fun _ => ⟨0, by decide⟩, fun ⟨k, hk⟩ => ?_, fun ⟨a, ha⟩ => ?_⟩
    · match k, hk with
      | 0, _ =>
        refine
          { paramsTyping := fun ⟨q, hq⟩ => match q, hq with
              | 0, _ => by
                dsimp [st0, NestedState.ofAux, Inductive.paramType, Env.get, Entry.map, Entry.block,
                  Inductive.map, E₀, I, Metalean.NestedExamples.treeBlock, Metalean.NestedExamples.listBlock]
                exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
            levelPos := fun _ => le_rfl
            levelLe := fun _ => le_rfl
            ctors := fun ⟨c, hc⟩ => match c, hc with
              | 0, _ =>
                { isChild := fun f => Fin.elim0 f
                  ordNonChild := fun f => Fin.elim0 f
                  ordChild := fun f => Fin.elim0 f
                  targetNoHere := fun i => Fin.elim0 i
                  recTeleNoHere := fun r => Fin.elim0 r
                  recIdxNoHere := fun r => Fin.elim0 r
                  recTarget := fun r => Fin.elim0 r }
              | 1, _ =>
                { isChild := fun _ => true
                  ordNonChild := fun ⟨f, hf⟩ h => by cases h
                  ordChild := fun ⟨f, hf⟩ _ => match f, hf with
                    | 0, _ =>
                      { arity := 0
                        tele := .nil
                        teleAvoids := fun j => Fin.elim0 j
                        target := .inl ⟨0, by decide⟩
                        indices := fun i => Fin.elim0 i
                        conv := by
                          have h1 : st0.substParams (((E₀.get st0.head).block.ctors st0.sort ⟨1, by decide⟩).ordinary ⟨0, by decide⟩).type =
                              Expr.ind .here 0 Level.param (fun p => Expr.var p) (fun i => Fin.elim0 i) := by
                            change Expr.ind (ι := Metalean.NestedExamples.treeSig) .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) = _
                            congr 1 <;> (funext x; exact Fin.elim0 x)
                          have h2 : Ctx.pi (NestedTarget.sortExpr S 0 0 (.inl ⟨0, by decide⟩)
                              (fun i => Fin.elim0 i)) (Ctx.map (Sigs.Prefix.step .refl) Ctx.nil) =
                              Expr.ind (ι := Metalean.NestedExamples.treeSig) .here 0 Level.param
                                (fun p => Expr.var p) (fun i => Fin.elim0 i) := by
                            change Expr.ind (ι := Metalean.NestedExamples.treeSig) .here 0 Level.param
                              (fun p => Expr.var p)
                              (fun i => Expr.map (Sigs.Prefix.step .refl) (Fin.elim0 i)) = _
                            congr 1; funext x; exact Fin.elim0 x
                          change TypeEqNoRec E₀ I .nil _ _
                          dsimp only []
                          rw [h1, h2]
                          exact .single ⟨.one, Metalean.NestedExamples.indHere (E₀ := E₀) (I := I)
                            (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)⟩
                        teleSmall := fun _ => .nil }
                  targetNoHere := fun i => Fin.elim0 i
                  recTeleNoHere := fun ⟨r, hr⟩ j => match r, hr with | 0, _ => Fin.elim0 j
                  recIdxNoHere := fun ⟨r, hr⟩ i => match r, hr with | 0, _ => Fin.elim0 i
                  recTarget := fun ⟨r, hr⟩ => match r, hr with
                    | 0, _ => ⟨⟨0, by decide⟩, rfl⟩ } }
    · match a, ha with | 0, _ => rfl

/-- Concrete nested `Tree : Type | node : List Tree → Tree` admission, `SetSupported`,
and set-theoretic consistency (`treeEnv.Con ∧ ¬ ∃ e, treeEnv[.nil] ⊢ e : Expr.falseTy`). -/
theorem tree_concrete_admit_setSupported_and_consistent :
    InductiveBlockWF Metalean.NestedExamples.listEnv Metalean.NestedExamples.treeBlock ∧
    EnvWF Metalean.NestedExamples.treeEnv ∧
    Entry.SetSupported Metalean.NestedExamples.listEnv (.inductive Metalean.NestedExamples.treeBlock) ∧
    Metalean.NestedExamples.treeEnv.Con ∧
    (¬ ∃ e : Expr _ 0 0, Metalean.NestedExamples.treeEnv[.nil] ⊢ e : Expr.falseTy) := by
  have hwf := Metalean.NestedExamples.treeBlock_wf
  have hE := Metalean.NestedExamples.treeEnv_wf
  have hsupp : Entry.SetSupported Metalean.NestedExamples.listEnv (.inductive Metalean.NestedExamples.treeBlock) :=
    Or.inr ⟨by decide, treeBlock_nestedSupported.toNestedSupported₀⟩
  have hListSupp : Entry.SetSupported .nil (.inductive (Metalean.NestedExamples.listBlock (ζ := .nil))) :=
    Or.inl ⟨rfl, fun ⟨s, hs⟩ ⟨c, hc⟩ ⟨f, hf⟩ => by
        match s, hs, c, hc, f, hf with
        | 0, _, 1, _, 0, _ =>
          intro ν; change Nat.imax 1 1 ≤ 1; simp [Nat.imax],
      fun ⟨s, hs⟩ ⟨c, hc⟩ ⟨r, hr⟩ => by
        match s, hs, c, hc, r, hr with
        | 0, _, 1, _, 0, _ =>
          exact ⟨.nil, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  have hpre : Env.Prefix.ForallEnv (StepOK Entry.SetSupported)
      (Env.Prefix.refl.step.step : Env.Prefix .nil Metalean.NestedExamples.treeEnv) :=
    .step (.step .refl hListSupp) hsupp
  obtain ⟨⟨m, _⟩⟩ := classical_model_exists_setSupported Env.Model.nil _ hE hpre
  obtain ⟨hcon, hnf, _⟩ := model_sound hE m
  exact ⟨hwf, hE, hsupp, hcon, hnf⟩

/-! ### 3. Chained `punitEnv ⟶ Nat ⟶ Bool ⟶ Eq ⟶ List ⟶ Vec` Set-Theoretic Consistency -/

abbrev preludeChainSigs₄ : Sigs :=
  (((Metalean.Checker.Value.punitSigs.snoc (.inductive Metalean.Nat.sig)).snoc
    (.inductive Metalean.Bool.sig)).snoc
    (.inductive Metalean.Eq.sig)).snoc
    (.inductive Metalean.List.sig)

abbrev preludeChainNatHead : Head preludeChainSigs₄ (.inductive Metalean.Nat.sig) :=
  .there (.there (.there .here))

abbrev preludeChainEnv₅ : Env (preludeChainSigs₄.snoc (.inductive vecSig)) :=
  ((((Metalean.Checker.Value.punitEnv.snoc (.inductive Metalean.Nat.block)).snoc
    (.inductive Metalean.Bool.block)).snoc
    (.inductive Metalean.Eq.block)).snoc
    (.inductive Metalean.List.block)).snoc
    (.inductive (vecBlock preludeChainNatHead))

/-- Full concrete chain extending `punitEnv` with `Nat`, `Bool`, `Eq`, `List`, and `Vec`:
well-formed, `SetSupported` at every step, modeled in `SetSemantics`, and consistent. -/
theorem concrete_prelude_blocks_consistent :
    EnvWF preludeChainEnv₅ ∧ preludeChainEnv₅.Con ∧
    (¬ ∃ e : Expr _ 0 0, preludeChainEnv₅[.nil] ⊢ e : Expr.falseTy) := by
  have hE₀ : EnvWF Metalean.Checker.Value.punitEnv := Metalean.Checker.Value.punitEnv_wf
  have ⟨_, hE₁, hS₁⟩ := nat_concrete_admit_setSupported _ hE₀
  have ⟨_, hE₂, hS₂⟩ := bool_concrete_admit_setSupported _ hE₁
  have ⟨_, hE₃, hS₃⟩ := eq_concrete_admit_setSupported _ hE₂
  have ⟨_, hE₄, hS₄⟩ := list_concrete_admit_setSupported _ hE₃
  have hNatBlk : ((((Metalean.Checker.Value.punitEnv.snoc (.inductive Metalean.Nat.block)).snoc
      (.inductive Metalean.Bool.block)).snoc
      (.inductive Metalean.Eq.block)).snoc
      (.inductive Metalean.List.block) |>.get preludeChainNatHead).block = Metalean.Nat.block := by
    simp [preludeChainNatHead, Env.get, Entry.block, Entry.map, Metalean.Nat.block_map]
  have ⟨_, hE₅, hS₅⟩ := vec_concrete_admit_setSupported _ hE₄ preludeChainNatHead hNatBlk
  have hpre : Env.Prefix.ForallEnv (StepOK Entry.SetSupported)
      (Env.Prefix.refl.step.step.step.step.step :
        Env.Prefix Metalean.Checker.Value.punitEnv preludeChainEnv₅) :=
    .step (.step (.step (.step (.step .refl hS₁) hS₂) hS₃) hS₄) hS₅
  have .snoc _ hpwf := hE₀
  have m₀ : Env.Model.{0} Metalean.Checker.Value.punitEnv :=
    Env.Model.nil.addInductive .nil hpwf
      ⟨rfl, fun _ _ f => Fin.elim0 f, fun _ _ f => Fin.elim0 f⟩
  obtain ⟨⟨m₅, _⟩⟩ := classical_model_exists_setSupported m₀ _ hE₅ hpre
  obtain ⟨hcon, hnf, _⟩ := model_sound hE₅ m₅
  exact ⟨hE₅, hcon, hnf⟩

#print axioms vec_insert_empty_ok
#print axioms nat_concrete_admit_setSupported
#print axioms bool_concrete_admit_setSupported
#print axioms eq_concrete_admit_setSupported
#print axioms list_concrete_admit_setSupported
#print axioms vec_concrete_admit_setSupported
#print axioms treeBlock_nestedSupported
#print axioms tree_concrete_admit_setSupported_and_consistent
#print axioms concrete_prelude_blocks_consistent

end Layered.Check.ConcreteWitnesses
