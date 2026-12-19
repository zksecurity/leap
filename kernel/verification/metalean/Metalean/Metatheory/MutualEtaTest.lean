/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Decide
public import Metalean.Checker.Fast.Inductive
public import Metalean.Metatheory.NestedExamples
public import Metalean.SetSemantics.Consistency.Extension
public import Metalean.SetSemantics.Soundness
public import Metalean.Typing.Structure

@[expose] public section

/-!
# Positive Test: Non-Recursive 2-Sort Mutual Block with Structure η

Exercises the generalized `IsStructure` / `Defeq.etaStruct` (block-wide `no_recursive` without
`sort_unique`) on a concrete universe-polymorphic, non-recursive 2-sort mutual inductive block:

```lean
mutual
  inductive Wrap.{u} (A : Sort u) : Sort u
    | mk (x : A) : Wrap A
  inductive Tag.{u} (A : Sort u) : A → Sort u
    | c0 (a : A) : Tag A a
    | c1 (a : A) : Tag A a
end
```

Sort 0 (`Wrap`) is structural (unique constructor, zero indices, projectable field `x : A`), while
sort 1 (`Tag`) is a non-structural sibling with 1 index and 2 constructors, and neither sort has
recursive fields.

We certify:
1. `mutualEtaEnv_wf`: well-formed environment containing the 2-sort mutual block;
2. `mutualEta_isStructure` and `mutualEta_decide`: `IsStructure 0 0` witness and `Decide.lean`
   decidability;
3. `mutualEta_proj_typed` and `mutualEta_etaStruct`: concrete `IsStructure.projTerm` typing
   (exercising sibling `T → T` motives and constant identity minors on both constructors of indexed
   sort 1) and `Defeq.etaStruct` derivation at universe variable `u`;
4. `mutualEtaFInd_isStructure` and `mutualEtaFInd_denotes_isStructure`: `Checker/Fast`
   `FInductive.isStructure = true` and `FInductive.Denotes.isStructure`;
5. `mutualEtaEnv_model` and `mutualEta_etaStruct_setSound`: set-model construction and
   `SetSemantics.soundness` instantiation at positive universe level `1` (exercising
   `ctorResult_of_mem_sortValue` via `sortKey_injective` and `projTerm_denotes_field` on the
   2-sort mutual block).
-/

namespace Metalean.MutualEtaTest

open NestedExamples Checker.Fast

/-! ### Fast-checker representation (computable) -/

def mutualEtaFInd : FInductive where
  params := #[.sort (.param 0)]
  indices := #[#[], #[.fvar 0]]
  level := .param 0
  ctors := #[
    #[⟨#[⟨.fvar 0, .param 0⟩], #[], #[]⟩],
    #[⟨#[⟨.fvar 0, .param 0⟩], #[], #[.fvar 1]⟩,
      ⟨#[⟨.fvar 0, .param 0⟩], #[], #[.fvar 1]⟩]
  ]

theorem mutualEtaFInd_isStructure :
    mutualEtaFInd.isStructure 1 0 0 = true := by
  simp [FInductive.isStructure, mutualEtaFInd, FLevel.projectable, FLevel.toRaw, Level.le_imax_iff]

noncomputable section

abbrev mutualEtaSig : IndSig where
  nlevels := 1
  nparams := 1
  nsorts := 2
  nnested := 0
  nindices := fin2 0 1
  nctors := fin2 1 2
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, 0, Fin.elim0, Fin.elim0⟩
    | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, 0, Fin.elim0, Fin.elim0⟩
    | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, 0, Fin.elim0, Fin.elim0⟩
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev mutualEtaBlock {ζ : Sigs} : Inductive ζ mutualEtaSig where
  level := Level.param 0
  params := Tele.snoc Tele.nil (.sort (Level.param 0))
  indices
    | ⟨0, _⟩ => Tele.nil
    | ⟨1, _⟩ => Tele.snoc Tele.nil (.var ⟨0, by dsimp [mutualEtaSig]; omega⟩)
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.var ⟨0, by dsimp [mutualEtaSig]; omega⟩, Level.param 0⟩,
         fun f => Fin.elim0 f,
         fun i => Fin.elim0 i⟩
    | ⟨1, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.var ⟨0, by dsimp [mutualEtaSig]; omega⟩, Level.param 0⟩,
         fun f => Fin.elim0 f,
         fin1 (.var ⟨1, by dsimp [mutualEtaSig]; omega⟩)⟩
    | ⟨1, _⟩, ⟨1, _⟩ =>
        ⟨fun _ => ⟨.var ⟨0, by dsimp [mutualEtaSig]; omega⟩, Level.param 0⟩,
         fun f => Fin.elim0 f,
         fin1 (.var ⟨1, by dsimp [mutualEtaSig]; omega⟩)⟩
  auxSorts := fun a => Fin.elim0 a

private theorem mutualEta_tagIdx {ζ : Sigs} (E : Env ζ) :
    (mutualEtaBlock (ζ := ζ)).IdxWF E
      (Tele.snoc (Tele.snoc Tele.nil (.sort (Level.param 0)))
        (.var ⟨0, by dsimp [mutualEtaSig]; omega⟩))
      ⟨1, by decide⟩ (fun j => Level.param j)
      (fun p => .var ⟨p.val, by dsimp [mutualEtaSig]; omega⟩)
      (fin1 (.var ⟨1, by dsimp [mutualEtaSig]; omega⟩)) := by
  intro i
  match i with
  | ⟨0, _⟩ =>
    have hwf1 : E[Tele.snoc Tele.nil (.sort (Level.param (0 : Param 1)))] ⊢ ok :=
      Tele.Forall.snoc .nil ⟨_, .sortDF⟩
    have hwf : E[Tele.snoc (Tele.snoc Tele.nil (.sort (Level.param 0)))
        (.var ⟨0, by dsimp [mutualEtaSig]; omega⟩)] ⊢ ok :=
      Tele.Forall.snoc hwf1
        ⟨Level.param 0, by simpa [Ctx.get, Expr.wk, Expr.wkFrom] using hwf1.var (v := ⟨0, Nat.zero_lt_succ _⟩)⟩
    have hvar := hwf.var (v := ⟨1, by decide⟩)
    simpa [Inductive.indexType, Ctx.get, Ctx.proj, Expr.wk, Expr.wkFrom, Expr.subst_var,
      Subst.lift, Fin.append, Fin.addCases, fin1] using hvar

theorem mutualEtaBlock_wf {ζ : Sigs} (E : Env ζ) :
    InductiveBlockWF E (mutualEtaBlock (ζ := ζ)) where
  params := teleSnoc teleNil (.succ (Level.param 0)) trivial .sortDF
  indices
    | ⟨0, _⟩ => teleNil
    | ⟨1, _⟩ => teleSnoc teleNil (Level.param 0) trivial (.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF)
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun | ⟨0, _⟩ => ⟨.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF⟩,
         fun f => Fin.elim0 f,
         idxZero rfl⟩
    | ⟨1, _⟩, ⟨0, _⟩ =>
        ⟨fun | ⟨0, _⟩ => ⟨.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF⟩,
         fun f => Fin.elim0 f,
         mutualEta_tagIdx E⟩
    | ⟨1, _⟩, ⟨1, _⟩ =>
        ⟨fun | ⟨0, _⟩ => ⟨.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF⟩,
         fun f => Fin.elim0 f,
         mutualEta_tagIdx E⟩
  auxSorts := fun a => Fin.elim0 a

abbrev mutualEtaEnv : Env (Sigs.nil.snoc (.inductive mutualEtaSig)) :=
  Env.nil.snoc (.inductive mutualEtaBlock)

theorem mutualEtaEnv_wf : EnvWF mutualEtaEnv :=
  .snoc .nil (.inductive (mutualEtaBlock_wf .nil))

/-- Sort 0 (`Wrap`) of the 2-sort non-recursive mutual block is structural. -/
theorem mutualEta_isStructure :
    (mutualEtaEnv.get (.here : Head _ (.inductive mutualEtaSig))).block.IsStructure
      ⟨0, by decide⟩ ⟨0, by decide⟩ where
  ctor_unique := fun ⟨0, _⟩ => rfl
  no_nested := rfl
  no_indices := inferInstanceAs (IsEmpty (Fin 0))
  no_recursive
    | ⟨0, _⟩, ⟨0, _⟩ => inferInstanceAs (IsEmpty (Fin 0))
    | ⟨1, _⟩, ⟨0, _⟩ => inferInstanceAs (IsEmpty (Fin 0))
    | ⟨1, _⟩, ⟨1, _⟩ => inferInstanceAs (IsEmpty (Fin 0))
  projectable
    | ⟨0, _⟩ => Level.le_imax_iff.mpr fun _ h => h

/-- `Decide.lean`'s `Decidable (IsStructure ...)` accepts sort 0 of the 2-sort mutual block. -/
theorem mutualEta_decide :
    decide ((mutualEtaEnv.get (.here : Head _ (.inductive mutualEtaSig))).block.IsStructure
      ⟨0, by decide⟩ ⟨0, by decide⟩) = true :=
  decide_eq_true mutualEta_isStructure

/-! ### Typing: projection and `Defeq.etaStruct` on the 2-sort mutual block -/

abbrev mutualEtaCtx (ℓ : Nat) (u : Level ℓ) :
    Ctx (Sigs.nil.snoc (.inductive mutualEtaSig)) ℓ 0 2 :=
  Tele.snoc
    (Tele.snoc Tele.nil (.sort u))
    (.ind (.here : Head _ (.inductive mutualEtaSig)) ⟨0, by decide⟩
      (fin1 u) (fin1 (.var ⟨0, by decide⟩)) mutualEta_isStructure.indices)

private theorem mutualEta_ctx_ok {ℓ : Nat} (u : Level ℓ) :
    mutualEtaEnv[mutualEtaCtx ℓ u] ⊢ ok := by
  have hctx1 : mutualEtaEnv[Tele.snoc Tele.nil (.sort u)] ⊢ ok :=
    Tele.Forall.snoc .nil ⟨_, .sortDF⟩
  have hA1 : mutualEtaEnv[Tele.snoc Tele.nil (.sort u)] ⊢
      (.var ⟨0, by decide⟩ : Expr _ ℓ 1) : .sort u :=
    hctx1.var ⟨0, by decide⟩
  have hInd1 : mutualEtaEnv[Tele.snoc Tele.nil (.sort u)] ⊢
      .ind (.here : Head _ (.inductive mutualEtaSig)) ⟨0, by decide⟩
        (fin1 u) (fin1 (.var ⟨0, by decide⟩)) mutualEta_isStructure.indices : .sort u :=
    Defeq.indDF (fun ⟨0, _⟩ => hA1) (fun i => Fin.elim0 i)
  exact Tele.Forall.snoc hctx1 ⟨_, hInd1⟩

private theorem mutualEta_param {ℓ : Nat} (u : Level ℓ) :
    ∀ p : Fin 1,
      mutualEtaEnv[mutualEtaCtx ℓ u] ⊢
        (fin1 (.var ⟨0, by decide⟩) : Fin 1 → Expr _ ℓ 2) p :
        (mutualEtaEnv.get (.here : Head _ (.inductive mutualEtaSig))).block.paramType
          (fin1 u) (fin1 (.var ⟨0, by decide⟩)) p := by
  intro ⟨0, _⟩
  have hA2 := (mutualEta_ctx_ok u).var ⟨0, by decide⟩
  simpa [env_get_here, Entry.map, Entry.block, Inductive.map, Inductive.paramType,
    Ctx.get, Ctx.entry, Ctx.instL, Ctx.mapHead, Expr.wk, Expr.wkFrom, Expr.subst_sort,
    Expr.map.sort, Expr.mapHead, fin1] using hA2

private theorem mutualEta_major {ℓ : Nat} (u : Level ℓ) :
    mutualEtaEnv[mutualEtaCtx ℓ u] ⊢ (.var ⟨1, by decide⟩ : Expr _ ℓ 2) :
      .ind (.here : Head _ (.inductive mutualEtaSig)) ⟨0, by decide⟩
        (fin1 u) (fin1 (.var ⟨0, by decide⟩)) mutualEta_isStructure.indices := by
  have hvar := (mutualEta_ctx_ok u).var ⟨1, by decide⟩
  simpa [Ctx.get, Expr.wk, Expr.wkFrom, fin1,
    mutualEta_isStructure.indices_eq] using hvar

/-- Projection typing for `Wrap.val x : A` at any level `u` (exercising sibling `T → T` motives
    and identity minors for indexed 2-ctor sibling sort `Tag`). -/
theorem mutualEta_proj_typed {ℓ : Nat} (u : Level ℓ) :
    mutualEtaEnv[mutualEtaCtx ℓ u] ⊢
      mutualEta_isStructure.projTerm (.here : Head _ (.inductive mutualEtaSig))
        (fin1 u) (fin1 (.var ⟨0, by decide⟩)) ⟨0, by decide⟩ (.var ⟨1, by decide⟩) :
      .var ⟨0, by decide⟩ := by
  have h := mutualEta_isStructure.projTerm_hasType
    (mutualEtaEnv_wf.inductiveWF (.here : Head _ (.inductive mutualEtaSig)))
    ⟨0, by decide⟩ (mutualEta_ctx_ok u) (mutualEta_param u) (mutualEta_major u)
  simpa [Inductive.IsStructure.projType_eq, Ctor.ordinaryFieldExpr, env_get_here,
    Entry.map, Entry.block, Inductive.map, Ctor.map, Field.map,
    Expr.map.var, Expr.mapHead, Expr.subst_var, Fin.append, Fin.addCases, fin1] using h

/-- Concrete `Defeq.etaStruct` derivation on sort 0 of the 2-sort non-recursive mutual block
    at any level `u`. -/
theorem mutualEta_etaStruct {ℓ : Nat} (u : Level ℓ) :
    mutualEtaEnv[mutualEtaCtx ℓ u] ⊢
      mutualEta_isStructure.rebuildTerm (.here : Head _ (.inductive mutualEtaSig))
        (fin1 u) (fin1 (.var ⟨0, by decide⟩)) (.var ⟨1, by decide⟩) ≡
      .var ⟨1, by decide⟩ :
      .ind (.here : Head _ (.inductive mutualEtaSig)) ⟨0, by decide⟩
        (fin1 u) (fin1 (.var ⟨0, by decide⟩)) mutualEta_isStructure.indices :=
  Defeq.etaStruct mutualEta_isStructure (mutualEta_param u) (mutualEta_major u)
    (mutualEta_isStructure.rebuildTerm_hasType
      (mutualEtaEnv_wf.inductiveWF (.here : Head _ (.inductive mutualEtaSig)))
      mutualEta_isStructure.indices (mutualEta_ctx_ok u)
      (mutualEta_param u) (mutualEta_major u))

/-- Instantiation at an open universe parameter `Level.param 0`. -/
theorem mutualEta_etaStruct_poly :
    mutualEtaEnv[mutualEtaCtx 1 (Level.param 0)] ⊢
      mutualEta_isStructure.rebuildTerm (.here : Head _ (.inductive mutualEtaSig))
        (fin1 (Level.param 0)) (fin1 (.var ⟨0, by decide⟩)) (.var ⟨1, by decide⟩) ≡
      .var ⟨1, by decide⟩ :
      .ind (.here : Head _ (.inductive mutualEtaSig)) ⟨0, by decide⟩
        (fin1 (Level.param 0)) (fin1 (.var ⟨0, by decide⟩)) mutualEta_isStructure.indices :=
  mutualEta_etaStruct (Level.param 0)

/-! ### Fast checker denotation (`FInductive.Denotes.isStructure`) -/

theorem mutualEtaFInd_denotes :
    FInductive.Denotes ⟨Sigs.nil, Env.nil⟩ mutualEtaFInd (mutualEtaBlock (ζ := .nil)) where
  noNested := rfl
  params := .snoc .nil (.sort (.param (by decide)))
  indicesSize := rfl
  indices
    | ⟨0, _⟩ => .nil
    | ⟨1, _⟩ => .snoc .nil (.fvar (by decide))
  level := ⟨.param ⟨0, by decide⟩, .param (by decide), rfl⟩
  ctorsSize := rfl
  ctorsRow
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨rfl, fun ⟨0, _⟩ => ⟨.fvar (by dsimp [mutualEtaSig]; omega),
          ⟨.param ⟨0, by decide⟩, .param (by decide), rfl⟩⟩,
         rfl, fun f => Fin.elim0 f, rfl, fun i => Fin.elim0 i⟩
    | ⟨1, _⟩, ⟨0, _⟩ =>
        ⟨rfl, fun ⟨0, _⟩ => ⟨.fvar (by dsimp [mutualEtaSig]; omega),
          ⟨.param ⟨0, by decide⟩, .param (by decide), rfl⟩⟩,
         rfl, fun f => Fin.elim0 f, rfl, fun ⟨0, _⟩ => .fvar (by dsimp [mutualEtaSig]; omega)⟩
    | ⟨1, _⟩, ⟨1, _⟩ =>
        ⟨rfl, fun ⟨0, _⟩ => ⟨.fvar (by dsimp [mutualEtaSig]; omega),
          ⟨.param ⟨0, by decide⟩, .param (by decide), rfl⟩⟩,
         rfl, fun f => Fin.elim0 f, rfl, fun ⟨0, _⟩ => .fvar (by dsimp [mutualEtaSig]; omega)⟩

theorem mutualEtaFInd_denotes_isStructure :
    (mutualEtaBlock (ζ := .nil)).IsStructure ⟨0, by decide⟩ ⟨0, by decide⟩ :=
  mutualEtaFInd_denotes.isStructure ⟨0, by decide⟩ ⟨0, by decide⟩ mutualEtaFInd_isStructure

/-! ### Set-model soundness (`SetSemantics`) at positive level `1` -/

theorem mutualEtaBlock_setSupported :
    (Entry.inductive (mutualEtaBlock (ζ := .nil))).SetSupported Env.nil :=
  Or.inl ⟨rfl,
    fun s c f => by
      match s, c, f with
      | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact fun _ => by simp [Level.eval_imax]
      | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact fun _ => by simp [Level.eval_imax]
      | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact fun _ => by simp [Level.eval_imax],
    fun s c f => by
      match s, c with
      | ⟨0, _⟩, ⟨0, _⟩ => exact Fin.elim0 f
      | ⟨1, _⟩, ⟨0, _⟩ => exact Fin.elim0 f
      | ⟨1, _⟩, ⟨1, _⟩ => exact Fin.elim0 f⟩

universe u

def mutualEtaEnv_model : Env.Model.{u} mutualEtaEnv :=
  Env.Model.nil.extend (.step .refl)
    (.step .refl ⟨nofun, mutualEtaBlock_setSupported⟩)
    mutualEtaEnv_wf

/-- Set-model soundness of `Defeq.etaStruct` on the 2-sort mutual block at positive universe
    level `1` (exercising the non-squashed reconstruction branch and `sortKey_injective`). -/
theorem mutualEta_etaStruct_setSound (γ : Slots 2)
    (hγ : mutualEtaEnv_model.{u}.atoms[![]] ⊨ γ : mutualEtaCtx 0 .one) :
    mutualEtaEnv_model.{u}.atoms[γ] ⊨
      mutualEta_isStructure.rebuildTerm (.here : Head _ (.inductive mutualEtaSig))
        (fin1 .one) (fin1 (.var ⟨0, by decide⟩)) (.var ⟨1, by decide⟩) ≡
      .var ⟨1, by decide⟩ :
      .ind (.here : Head _ (.inductive mutualEtaSig)) ⟨0, by decide⟩
        (fin1 .one) (fin1 (.var ⟨0, by decide⟩)) mutualEta_isStructure.indices :=
  soundness mutualEtaEnv_model.{u}.semDecls mutualEtaEnv_model.{u}.semDeclRules
    mutualEtaEnv_wf (mutualEta_etaStruct .one) γ hγ

end

end Metalean.MutualEtaTest
