/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Telescope
public import Metalean.SetSemantics.Inductive.Universe
import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel
import Metalean.Syntax.Substitution

/-! # Semantic models for constructors -/

@[expose] public section

universe u

namespace Metalean

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

/-- When an inductive signature has no nested views (`ι.nnested = 0`), every `SortIdx` is primary. -/
@[reducible] def IndSig.primarySort {ι : IndSig} (h0 : ι.nnested = 0) : ι.SortIdx → Fin ι.nsorts
  | .inl s => s
  | .inr a => Fin.elim0 (a.cast h0)

@[simp] theorem IndSig.primarySort_inl {ι : IndSig} (h0 : ι.nnested = 0) (s : Fin ι.nsorts) :
    ι.primarySort h0 (.inl s) = s := rfl

theorem IndSig.sortIdx_eq_inl {ι : IndSig} (h0 : ι.nnested = 0) (t : ι.SortIdx) :
    t = .inl (ι.primarySort h0 t) := by
  cases t with
  | inl _ => rfl
  | inr a => exact Fin.elim0 (a.cast h0)

theorem IndSig.allNindices_eq_nindices {ι : IndSig} (h0 : ι.nnested = 0) (t : ι.SortIdx) :
    ι.allNindices t = ι.nindices (ι.primarySort h0 t) := by
  cases t with
  | inl _ => rfl
  | inr a => exact Fin.elim0 (a.cast h0)

/-- Smallness and predecessor-scoping condition on a recursive field for the non-nested set model. -/
def RecField.SetRegular {ζ : Sigs} {ι : IndSig} {nfields arity : Nat} {target : ι.SortIdx}
    (E : Env ζ) (I : Inductive ζ ι) (h0 : ι.nnested = 0)
    (Γ : Ctx ζ ι.nlevels 0 (ι.nparams + nfields))
    (fd : RecField ζ ι nfields arity target) : Prop :=
  TeleWF E I.LevelOK Γ fd.tele ∧
  ∃ idx₀ : Fin (ι.nindices (ι.primarySort h0 target)) →
      Expr ζ ι.nlevels (ι.nparams + nfields + arity),
    (∀ i : Fin (ι.allNindices target),
      fd.indices i = (idx₀ (i.cast (ι.allNindices_eq_nindices h0 target))).map (.step .refl)) ∧
    I.IdxWF E (Γ ++ fd.tele) (ι.primarySort h0 target) Level.param
      (fun p => .var ⟨p.val, by omega⟩) idx₀

/-- Explicit restriction of the set model to non-nested, small, predecessor-scoped inductive blocks. -/
def Inductive.SetSmall {ζ : Sigs} {ι : IndSig} (E : Env ζ) (I : Inductive ζ ι) : Prop :=
  ∃ h0 : ι.nnested = 0,
    (∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level) ∧
    (∀ s c f, ((I.ctors s c).recursive f).SetRegular E I h0
      (I.params ++ (I.ctors s c).ordinaryTele))

theorem instSelf_map_step_lift {ζ₁ ζ₂ : Sigs} {sig₀ : Sig} {ℓ n : Nat}
    (pre : ζ₁ ⟶ ζ₂) (η : Head ζ₂ sig₀) (e : Expr ζ₁ ℓ n) :
    ((e.map (.step .refl)).mapHead (pre.toHeadRen.liftSelf sig₀)).instSelf η = e.map pre := by
  rw [Expr.map_eq_mapHead, Expr.instSelf, Expr.mapHead_comp, Expr.mapHead_comp, Expr.map_eq_mapHead]
  congr 1

variable {nfields arity bound bound₁ level : Nat}
  {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0}
  {s : Fin ι.nsorts} {target : ι.SortIdx}
  {csig : CtorSig ι.nsorts ι.nnested} {ctor : Ctor ζ₁ ι s csig}
  {recFd : RecField ζ₁ ι nfields arity target}
  {Γ : Ctx ζ₁ 0 0 (ι.nparams + nfields)} {base : StrongTeleModel E₁ ε₁ ![] Γ}
  {params : StrongTeleModel E₁ ε₁ ![] I.params{ls}}

theorem CtorWF.ordinaryTeleAux_get (hctor : CtorWF E₁ I ctor)
    (count : Nat) (hcount : count ≤ csig.nfields) (f : Fin count) :
    E₁[I.params ++ ctor.ordinaryTeleAux count hcount] ⊢
      Ctx.get (Fin.natAdd ι.nparams f) (I.params ++ ctor.ordinaryTeleAux count hcount) :
      .sort (ctor.ordinary (f.castLE hcount)).level := by
  induction count with
  | zero => exact Fin.elim0 f
  | succ count ih =>
    by_cases hlast : f.val = count
    · have hlast' : Fin.natAdd ι.nparams f = Fin.last (ι.nparams + count) := Fin.ext (by simp [hlast])
      rw [Ctor.ordinaryTeleAux, Tele.append_snoc, hlast', Ctx.get_last]
      have hfd := (hctor.ordinary ⟨count, hcount⟩).typeExact
      have hfeq : f.castLE hcount = ⟨count, hcount⟩ := Fin.ext hlast
      rw [hfeq]
      exact hfd.wk _
    · rw [Ctor.ordinaryTeleAux, Tele.append_snoc, Ctx.get_snoc _ _ _ (by simp [hlast])]
      have hlt : f.val < count := by omega
      exact (ih (by omega) ⟨f.val, hlt⟩).wk _

theorem CtorWF.ordinaryTele_get (hctor : CtorWF E₁ I ctor) (f : Fin csig.nfields) :
    E₁[I.params ++ ctor.ordinaryTele] ⊢
      Ctx.get (Fin.natAdd ι.nparams f) (I.params ++ ctor.ordinaryTele) :
      .sort (ctor.ordinary f).level :=
  hctor.ordinaryTeleAux_get csig.nfields le_rfl f

theorem CtorWF.ordinaryTeleAux_levelOK (hctor : CtorWF E₁ I ctor)
    (hsmall : ∀ f, I.LevelOK (ctor.ordinary f).level)
    (count : Nat) (hcount : count ≤ csig.nfields) :
    TeleWF E₁ I.LevelOK I.params (ctor.ordinaryTeleAux count hcount) := by
  induction count with
  | zero => exact .nil
  | succ count ih =>
    exact .snoc (ih (by omega)) ⟨_, hsmall ⟨count, hcount⟩, (hctor.ordinary ⟨count, hcount⟩).typeExact⟩

structure StrongRecursiveFieldSource (E : Env ζ₁) (ε : Atom ζ₁ 0 → ZFSet.{u})
    (I : Inductive ζ₁ ι) (h0 : ι.nnested = 0) (ls : Fin ι.nlevels → Level 0)
    (base : StrongTeleModel E ε ![] Γ)
    (bound : Nat) (recFd : RecField ζ₁ ι nfields arity target) : Type (u + 1) where
  extension : StrongTeleExtension E ε ![] base recFd.tele{ls} bound
  idx₀ : Fin (ι.nindices (ι.primarySort h0 target)) →
    Expr ζ₁ ι.nlevels (ι.nparams + nfields + arity)
  hidx : ∀ i : Fin (ι.allNindices target),
    recFd.indices i = (idx₀ (i.cast (ι.allNindices_eq_nindices h0 target))).map (.step .refl)
  mem (γ : Slots (ι.nparams + nfields + arity))
    (hγ : Reachable (Reachable ⊤ base.sem) extension.sem γ)
    (index : Fin (ι.nindices (ι.primarySort h0 target))) :
    ε[γ]⟦(idx₀ index){ls}⟧ ∈
      ε[γ]⟦I.indexType ls (ι.primarySort h0 target) (fun param => .var ⟨param.val, by omega⟩)
        idx₀{ls} index⟧

namespace StrongRecursiveFieldSource

noncomputable abbrev code {h0 : ι.nnested = 0} (recFd : RecField ζ₁ ι nfields arity target)
    (source : StrongRecursiveFieldSource E₁ ε₁ I h0 ls base bound recFd) :
    CtorRecCode (ι.nparams + nfields) where
  arity := arity
  tele := source.extension.sem
  index γ := sortKey (ι.primarySort h0 target).val (encode (ε₁[γ]⟦source.idx₀{ls} ·⟧))

@[simp] theorem code_index {h0 : ι.nnested = 0} (recFd : RecField ζ₁ ι nfields arity target)
    (source : StrongRecursiveFieldSource E₁ ε₁ I h0 ls base bound recFd)
    (γ : Slots (ι.nparams + nfields + arity)) :
    (code recFd source).index γ =
      sortKey (ι.primarySort h0 target).val (encode (ε₁[γ]⟦source.idx₀{ls} ·⟧)) :=
  rfl

theorem type_denotes {h0 : ι.nnested = 0}
    (recFd : RecField ζ₁ ι nfields arity target)
    (source : StrongRecursiveFieldSource E₁ ε₁ I h0 ls base bound recFd)
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs ε₁ ε₂)
    {n : Nat} {σ : Subst ζ₂ 0 (ι.nparams + nfields) n}
    {block : Dom (ι.nparams + nfields)}
    {sortValue : Slots ι.nparams → Slots (ι.nindices (ι.primarySort h0 target)) → ZFSet}
    (γ : Slots n) (δ : Slots (ι.nparams + nfields))
    (hδ : Reachable ⊤ base.sem δ)
    (hσ : (ε₂[γ]⟦σ ·⟧) = δ)
    (hsort : ∀ vps vis, ε₂ (.ind η (ι.primarySort h0 target) ls vps vis) = sortValue vps vis)
    (happly : ∀ final, Reachable (· = δ) (code recFd source).tele final →
      sortValue (fun param : Fin ι.nparams => final (param.castLE (by omega)))
        (ε₁[final]⟦source.idx₀{ls} ·⟧) =
        propSet level (fibreOp
          (block fun current => final (current.castLE (code recFd source).tele.le))
          ((code recFd source).index final))) :
    ε₂[γ]⟦(recFd.map pre.sigs).instantiatedType (I.map pre.sigs) η ls
        (fun param => σ (param.castAdd nfields)) σ⟧ =
      typedRecFieldSet (code recFd source).tele (code recFd source).index (block δ) level δ := by
  have htype := RecField.instantiatedType_subst (recFd.map pre.sigs) (I.map pre.sigs) η ls
    (fun param => .var (param.castAdd nfields)) Subst.id σ
  simp only [Expr.subst_var, Subst.id_comp] at htype
  rw [← htype, Expr.denote_subst, hσ]
  unfold typedRecFieldSet
  rw [← (code recFd source).tele.pi_base
    (fun current final => propSet level (fibreOp (block current) ((code recFd source).index final))) δ]
  simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id]
  apply Realizes.denotes_pi (reach := (· = δ)) rfl
  · intro final hfinal
    cases target with
    | inr a => exact Fin.elim0 (a.cast h0)
    | inl s₁ =>
      have his (index : Fin (ι.nindices s₁)) :
          ε₂[final]⟦((RecField.map pre.sigs recFd).instantiatedIndices η ls Subst.id index)⟧ =
            ε₁[final]⟦source.idx₀{ls} index⟧ := by
        rw [RecField.instantiatedIndices_id]
        dsimp only [RecField.map]
        rw [source.hidx index, instSelf_map_step_lift pre.sigs η, ← Expr.map_instL]
        exact Expr.denote_map pre.sigs hatoms final (source.idx₀ index){ls}
      simp only [Inductive.sortType, Expr.denote, Expr.denote_wkN]
      rw [funext his, hsort]
      exact happly final hfinal
  · simpa only [RecField.map] using Realizes.mapInst
      (source.extension.realizes.monoReach (reach₂ := (· = δ)) fun _ h => h ▸ hδ) pre hatoms

theorem ihType_denotes {h0 : ι.nnested = 0}
    (recFd : RecField ζ₁ ι nfields arity target)
    (source : StrongRecursiveFieldSource E₁ ε₁ I h0 ls base bound recFd)
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs ε₁ ε₂)
    {n : Nat} {σ : Subst ζ₂ 0 (ι.nparams + nfields) n}
    {ms : ι.SortIdx → Expr ζ₂ 0 n}
    {motive : ZFSet} {e : Expr ζ₂ 0 n}
    {domain : Dom (ι.nparams + nfields + arity)}
    (γ : Slots n) (δ : Slots (ι.nparams + nfields))
    (hδ : Reachable ⊤ base.sem δ)
    (hσ : (ε₂[γ]⟦σ ·⟧) = δ)
    (hvalue : ε₂[γ]⟦e⟧ ∈ (code recFd source).tele.pi domain δ)
    (hleaf : ∀ final,
      (∀ v : Fin (ι.nparams + nfields), final (v.castAdd arity) = δ v) →
      ∀ value, value ∈ domain final →
      [zf|$(ε₂[γ]⟦ms (.inl (ι.primarySort h0 target))⟧) $((ε₁[final]⟦source.idx₀{ls} ·⟧))... value] =
        fibreOp motive (pair (code recFd source |>.index final) value)) :
    ε₂[γ]⟦(recFd.map pre.sigs).ihType η ls ms σ e⟧ =
      ihType (code recFd source).tele (code recFd source).index motive δ ε₂[γ]⟦e⟧ := by
  cases target with
  | inr a => exact Fin.elim0 (a.cast h0)
  | inl s₁ =>
    have hden := (Realizes.mapInst source.extension.realizes pre hatoms).denotes_fold_subst
      Expr.forallE Aczel.pi (fun _ _ _ => rfl) (fun _ _ _ h => Aczel.pi_congr h)
      σ γ δ hδ hσ
      (e := Inductive.motiveResult ((ms (.inl s₁)).wkN arity)
        ((recFd.map pre.sigs).instantiatedIndices η ls σ) (e.applyBound arity))
      (leaf := fun final => fibreOp motive (pair ((code recFd source).index final)
        [zf|$(ε₂[γ]⟦e⟧) $(fun f => final (Fin.natAdd (ι.nparams + nfields) f))...]))
      (fun values hvalues => by
        have his (index : Fin (ι.nindices s₁)) :
            ε₂[Fin.append γ values]⟦(recFd.map pre.sigs).instantiatedIndices η ls σ index⟧ =
              ε₁[Fin.append δ values]⟦source.idx₀{ls} index⟧ := by
          rw [RecField.instantiatedIndices, Expr.denote_substLiftN_append, hσ]
          dsimp only [RecField.map]
          rw [source.hidx index, instSelf_map_step_lift pre.sigs η, ← Expr.map_instL]
          exact Expr.denote_map pre.sigs hatoms _ _
        simpa [Inductive.motiveResult, Expr.denote, his, -Expr.denote_instL] using
          hleaf (Fin.append δ values) (fun _ => by simp) _
            (Reachable.apps_mem_of_base hvalues (fun _ => by simp) hvalue))
    simp only [ihType, SemTele.piAt, SemTele.foldAt, SemTele.app_eq_apps]
    exact hden

end StrongRecursiveFieldSource

theorem RecField.recursiveSourceOf
    (hdecl : SemDecls E₁ ε₁ ![])
    (hrule : SemDeclRules E₁ ε₁ ![]) (hE : EnvWF E₁)
    {h0 : ι.nnested = 0}
    {Δ : Ctx ζ₁ ι.nlevels ι.nparams (ι.nparams + nfields)}
    (hreg : recFd.SetRegular E₁ I h0 (I.params ++ Δ))
    (params : StrongTeleModel E₁ ε₁ ![] I.params{ls})
    (extension : StrongTeleExtension E₁ ε₁ ![] params Δ{ls} bound₁)
    (fieldExtension : StrongTeleExtension E₁ ε₁ ![] (params.append extension)
      recFd.tele{ls} bound) :
    Nonempty (StrongRecursiveFieldSource E₁ ε₁ I h0 ls (params.append extension) bound recFd) := by
  rcases hreg with ⟨_, idx₀, hidx, hwf⟩
  have his (index : Fin (ι.nindices (ι.primarySort h0 target))) := (hwf index).instLevel ls
  rw [Ctx.instL_append, Ctx.instL_append] at his
  refine ⟨fieldExtension, idx₀, hidx, fun γ hγ index => ?_⟩
  have hm := (soundness hdecl hrule hE (his index) γ (fieldExtension.semCtx γ hγ)).mem
  simpa [Inductive.indexType_instL] using hm

structure StrongCtorSource (E : Env ζ₁) (ε : Atom ζ₁ 0 → ZFSet.{u})
    (I : Inductive ζ₁ ι) (h0 : ι.nnested = 0) (ls : Fin ι.nlevels → Level 0)
    (ctor : Ctor ζ₁ ι s csig)
    (params : StrongTeleModel E ε ![] I.params{ls})
    (bound : Nat) : Type (u + 1) where
  ordinary : StrongTeleExtension E ε ![] params ctor.ordinaryTele{ls} bound
  recursive (f : Fin csig.nrecFields) :
    StrongRecursiveFieldSource E ε I h0 ls (params.append ordinary) bound (ctor.recursive f)

theorem CtorWF.sourceAt (hdecl : SemDecls E₁ ε₁ ![])
    (hrule : SemDeclRules E₁ ε₁ ![]) (hE : EnvWF E₁) (hctor : CtorWF E₁ I ctor)
    {h0 : ι.nnested = 0}
    (hordSmall : ∀ f, I.LevelOK (ctor.ordinary f).level)
    (hrecReg : ∀ f, (ctor.recursive f).SetRegular E₁ I h0 (I.params ++ ctor.ordinaryTele))
    (params : StrongTeleModel E₁ ε₁ ![] I.params{ls})
    (hblock : I.level{ls}.eval ![] = bound + 1) :
    Nonempty (StrongCtorSource E₁ ε₁ I h0 ls ctor params bound) := by
  have hnz : I.level.eval (Level.eval ![] ∘ ls) ≠ 0 := by
    rw [← Level.eval_inst]
    omega
  have ⟨fields⟩ := ((hctor.ordinaryTeleAux_levelOK hordSmall _ le_rfl).instLevel
    (Q := fun l => l.eval ![] ≤ bound + 1) ls fun hl => by
      rw [Level.eval_inst, ← hblock, Level.eval_inst]
      exact Level.eval_le_of_imax_le hl hnz).modelExtensionAt hdecl hrule hE (fun hl => hl) params
  refine ⟨⟨fields, fun f => Classical.choice ?_⟩⟩
  have htele := (hrecReg f).1.instLevel
    (Q := fun l => l.eval ![] ≤ bound + 1) ls fun hl => by
      rw [Level.eval_inst, ← hblock, Level.eval_inst]
      exact Level.eval_le_of_imax_le hl hnz
  rw [Ctx.instL_append] at htele
  have ⟨fieldExtension⟩ :=
    htele.modelExtensionAt hdecl hrule hE (fun hl => hl) (params.append fields)
  exact RecField.recursiveSourceOf hdecl hrule hE (hrecReg f) params fields fieldExtension

theorem CtorWF.source (hdecl : SemDecls E₁ ε₁ ![])
    (hrule : SemDeclRules E₁ ε₁ ![]) (hE : EnvWF E₁) (hctor : CtorWF E₁ I ctor)
    {h0 : ι.nnested = 0}
    (hrecReg : ∀ f, (ctor.recursive f).SetRegular E₁ I h0 (I.params ++ ctor.ordinaryTele))
    (params : StrongTeleModel E₁ ε₁ ![] I.params{ls}) :
    Nonempty (Σ bound, StrongCtorSource E₁ ε₁ I h0 ls ctor params bound) := by
  have ⟨fieldBound, fields⟩ := ((hctor.ordinaryTeleAux _ le_rfl).instLevel
    (Q := fun _ => True) ls fun _ => trivial).modelExtension hdecl hrule hE params
  have hsources (f : Fin csig.nrecFields) :
      Nonempty (Σ bound₂, StrongTeleExtension E₁ ε₁ ![] (params.append fields)
        (ctor.recursive f).tele{ls} bound₂) := by
    have htele := (hctor.recursive f).tele.instLevel (Q := fun _ => True) ls fun _ => trivial
    rw [Ctx.instL_append] at htele
    exact htele.modelExtension hdecl hrule hE (params.append fields)
  let recFieldBound (f : Fin csig.nrecFields) : Nat := (Classical.choice (hsources f)).1
  let bound := max fieldBound (Finset.univ.sup recFieldBound)
  have hrecField (f : Fin csig.nrecFields) : recFieldBound f ≤ bound :=
    (Finset.le_sup (f := recFieldBound) (Finset.mem_univ f)).trans (Nat.le_max_right _ _)
  exact ⟨bound, fields.mono (Nat.le_max_left _ _), fun f => Classical.choice <|
    RecField.recursiveSourceOf hdecl hrule hE (hrecReg f) params _
      ((Classical.choice (hsources f)).2.mono (hrecField f))⟩

theorem Inductive.indexValuesReachable {m : Nat}
    {paramsSem : SemTele 0 ι.nparams}
    {indicesSem : SemTele ι.nparams (ι.nparams + ι.nindices s)}
    (his : Realizes ε₁ ![] (Reachable ⊤ paramsSem) (I.indices s){ls} indicesSem)
    (ps : Fin ι.nparams → Expr ζ₁ 0 m) (is : Fin (ι.nindices s) → Expr ζ₁ 0 m) (γ : Slots m)
    (hps : Reachable ⊤ paramsSem (ε₁[γ]⟦ps ·⟧))
    (interp : ∀ index, ε₁[γ] ⊨ is index ≡ is index : I.indexType ls s ps is index) :
    Reachable (Reachable ⊤ paramsSem) indicesSem
      (Fin.append (ε₁[γ]⟦ps ·⟧) (ε₁[γ]⟦is ·⟧)) := by
  apply his.reachable_subst ps is hps
  intro index
  rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, ← Ctx.proj_eq_entry]
  exact (interp index).mem

namespace StrongCtorSource

open scoped Classical in
noncomputable def targetValues {h0 : ι.nnested = 0}
    (source : StrongCtorSource E₁ ε₁ I h0 ls ctor params bound)
    (γ : Slots (ι.nparams + csig.nfields)) (i : Fin (ι.nindices s)) : ZFSet :=
  if Reachable ⊤ (params.append source.ordinary).sem γ then
    ε₁[γ]⟦(ctor.targetIndices i){ls}⟧ else ∅

theorem targetValues_denotes {h0 : ι.nnested = 0}
    (source : StrongCtorSource E₁ ε₁ I h0 ls ctor params bound)
    (γ : Slots (ι.nparams + csig.nfields))
    (hγ : Reachable ⊤ (params.append source.ordinary).sem γ) (i : Fin (ι.nindices s)) :
    ε₁[γ]⟦(ctor.targetIndices i){ls}⟧ = source.targetValues γ i := by
  simp [targetValues, hγ]

noncomputable def targetIndex {h0 : ι.nnested = 0}
    (source : StrongCtorSource E₁ ε₁ I h0 ls ctor params bound) :
    Dom (ι.nparams + csig.nfields) :=
  fun γ => sortKey s.val (encode (source.targetValues γ))

noncomputable abbrev code {h0 : ι.nnested = 0}
    (source : StrongCtorSource E₁ ε₁ I h0 ls ctor params bound) :
    CtorCode ι.nparams :=
  ⟨csig.nfields, csig.nrecFields, source.ordinary.sem,
    fun f => StrongRecursiveFieldSource.code (ctor.recursive f) (source.recursive f), source.targetIndex⟩

theorem codeDomsIn {h0 : ι.nnested = 0}
    (source : StrongCtorSource E₁ ε₁ I h0 ls ctor params bound) :
    source.code.DomsIn bound :=
  ⟨source.ordinary.bounded, fun f => (source.recursive f).extension.bounded⟩

theorem code_targetIndex_mem_type {h0 : ι.nnested = 0}
    (source : StrongCtorSource E₁ ε₁ I h0 ls ctor params bound)
    (hvalues : ∀ γ i, source.targetValues γ i ∈ U_ level)
    (γ : Slots ι.nparams) (vargs : ZFSet) :
    source.code.targetIndex γ vargs ∈ U_ level :=
  sortKey_mem_type (encode_fin_mem_type (hvalues _))

end StrongCtorSource

structure StrongCtorModel (E : Env ζ₁) (ε : Atom ζ₁ 0 → ZFSet.{u})
    (I : Inductive ζ₁ ι) (h0 : ι.nnested = 0) (ls : Fin ι.nlevels → Level 0)
    (ctor : Ctor ζ₁ ι s csig)
    (params : StrongTeleModel E ε ![] I.params{ls}) : Type (u + 1) where
  bound : Nat
  source : StrongCtorSource E ε I h0 ls ctor params bound
  targetInterp : ∀ γ, Reachable ⊤ (params.append source.ordinary).sem γ →
    ∀ i, ε[γ] ⊨ (ctor.targetIndices i){ls} ≡ (ctor.targetIndices i){ls} :
      I.indexType ls s (fun param => .var ⟨param.val, by omega⟩) ctor.targetIndices{ls} i
  targetBounded : ∃ level, ∀ γ i, source.targetValues γ i ∈ U_ level
  localDoms : ∀ level,
    I.level{ls}.eval ![] = level + 1 → source.code.DomsIn level

open scoped Classical in
theorem CtorWF.model (hdecl : SemDecls E₁ ε₁ ![])
    (hrule : SemDeclRules E₁ ε₁ ![]) (hE : EnvWF E₁) (hctor : CtorWF E₁ I ctor)
    {h0 : ι.nnested = 0}
    (hordSmall : ∀ f, I.LevelOK (ctor.ordinary f).level)
    (hrecReg : ∀ f, (ctor.recursive f).SetRegular E₁ I h0 (I.params ++ ctor.ordinaryTele))
    (params : StrongTeleModel E₁ ε₁ ![] I.params{ls})
    (indices : StrongTeleExtension E₁ ε₁ ![] params (I.indices s){ls} bound₁) :
    Nonempty (StrongCtorModel E₁ ε₁ I h0 ls ctor params) := by
  have make {bound : Nat} (source : StrongCtorSource E₁ ε₁ I h0 ls ctor params bound)
      (hlocal : ∀ level, I.level{ls}.eval ![] = level + 1 → source.code.DomsIn level) :
      Nonempty (StrongCtorModel E₁ ε₁ I h0 ls ctor params) := by
    have htarget (i : Fin (ι.nindices s)) := (hctor.targetIndices i).instLevel ls
    rw [Ctx.instL_append] at htarget
    have interp (γ : Slots (ι.nparams + csig.nfields))
        (hγ : Reachable ⊤ (params.append source.ordinary).sem γ) (i : Fin (ι.nindices s)) :
        ε₁[γ] ⊨ (ctor.targetIndices i){ls} ≡ (ctor.targetIndices i){ls} :
          I.indexType ls s (fun param => .var ⟨param.val, by omega⟩) ctor.targetIndices{ls} i := by
      simpa! using soundness hdecl hrule hE (htarget i) γ
        ((params.append source.ordinary).semCtx γ hγ)
    refine ⟨bound, source, interp, ⟨bound₁, fun γ i => ?_⟩, hlocal⟩
    by_cases hγ : Reachable ⊤ (params.append source.ordinary).sem γ
    · have hreach := Inductive.indexValuesReachable indices.realizes
        (fun param => .var (param.castAdd csig.nfields)) ctor.targetIndices{ls} γ
        (by exact Reachable.base (Reachable.of_append hγ)) (interp γ hγ)
      simpa [StrongCtorSource.targetValues, hγ] using
        Reachable.mem_type_of_domsIn hreach indices.bounded (Fin.natAdd ι.nparams i) (by simp)
    · simpa [StrongCtorSource.targetValues, hγ] using empty_mem_type
  cases hlevel : I.level{ls}.eval ![] with
  | zero =>
    have ⟨bound, source⟩ := hctor.source hdecl hrule hE hrecReg params
    exact make source fun _ _ => by omega
  | succ level =>
    have ⟨source⟩ : Nonempty (StrongCtorSource E₁ ε₁ I h0 ls ctor params level) :=
      hctor.sourceAt hdecl hrule hE hordSmall hrecReg params (by simpa using hlevel)
    refine make source fun level₁ hlevel₁ => ?_
    obtain rfl : level₁ = level := by omega
    exact source.codeDomsIn

end Metalean
