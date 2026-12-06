import Probe.Contracts
import Metalean.Metatheory.SubjectReduction
import Metalean.Checker.Value.SubstCongr

/-!
# Representation, Coherence, Monotonicity, Frame, and Support Re-indexing Lemmas

Shared infrastructure lemmas over `Probe.Decode` and `Probe.Contracts`:
1. Monotonicity and functionality of `slotVal`, `spineArgs`, `EnvDenotes` (all four `EnvNode`
   shapes), `ListDenotes`, and `SubstDenotes`.
2. Monotonicity and depth-ordering of `ValRigidsBelow` and `EnvRigidsBelow`.
3. `ProjFree` closure for `StepOneEvalExpr`/`StepOneInferExpr`, `TeleAnnotIndep`
   (`ExprDenotes.retele_projFree`), `ExprDenotes.functional_projFree`, and Lemma 2(3) support
   re-indexing (`ExprDenotes.support_reindex_projFree`).
4. `RepR.mono`, frame lemma (`RepR.agree_below`), and binder weakening (`RepR.wk_snoc`).
5. Lemma 3 coherence (`RepR.coherent_slice`), `StrongConvPost.{mono, symm, trans, refl_slice}`,
   and uniform `.mono` transport for shared postconditions.
-/

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory
  Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms

namespace Probe

/-! ### 1. `slotVal`, `spineArgs`, `EnvDenotes`, `ListDenotes`, `SubstDenotes` -/

theorem slotVal_lt {s : Kernel.nbe.Store} {v : U32} {val : Kernel.nbe.Val}
    (h : slotVal s v = some val) : v.val < s.vals.val.length := by
  unfold slotVal at h
  by_contra hge
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem slotVal_mono {s s' : Kernel.nbe.Store} (hext : StoreExtends s s') {v : U32}
    {val : Kernel.nbe.Val} (h : slotVal s v = some val) : slotVal s' v = some val := by
  have hv := slotVal_lt h
  have hv' := Nat.lt_of_lt_of_le hv hext.valsLen
  unfold slotVal at h ⊢
  rw [List.getElem?_eq_getElem hv] at h
  rw [List.getElem?_eq_getElem hv']
  simp only [Option.map_some, Option.some.injEq] at h ⊢
  rw [hext.valsSame v.val hv, h]

theorem slotVal_reflect {s s' : Kernel.nbe.Store} (hext : StoreExtends s s') {v : U32}
    (hv : v.val < s.vals.val.length) {val : Kernel.nbe.Val}
    (h : slotVal s' v = some val) : slotVal s v = some val := by
  have hv' := Nat.lt_of_lt_of_le hv hext.valsLen
  unfold slotVal at h ⊢
  rw [List.getElem?_eq_getElem hv'] at h
  rw [List.getElem?_eq_getElem hv]
  simp only [Option.map_some, Option.some.injEq] at h ⊢
  rw [hext.valsSame v.val hv] at h
  exact h

theorem spineArgs_mono {s s' : Kernel.nbe.Store} (hext : StoreExtends s s') {sp : U32}
    {xs : List U32} (h : spineArgs s sp = some xs) : spineArgs s' sp = some xs := by
  unfold spineArgs at h ⊢
  cases hget : s.spines.val[sp.val]? with
  | none => simp [hget] at h
  | some spNode =>
    simp only [hget] at h
    have hsp : sp.val < s.spines.val.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have hsp' := Nat.lt_of_lt_of_le hsp hext.spinesLen
    have hnode : s'.spines.val[sp.val]'hsp' = spNode := by
      rw [hext.spinesSame sp.val hsp]
      have := List.getElem?_eq_getElem hsp; rw [this] at hget; exact Option.some.inj hget
    rw [List.getElem?_eq_getElem hsp', hnode]
    simp only at h ⊢
    split at h
    · next hle =>
      have hle' := Nat.le_trans hle hext.spineArgsLen
      rw [ite_eq_left_iff.mpr fun hn => absurd hle' hn]
      cases Option.some.inj h
      congr 1
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]; omega
      · intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_drop]
        have hj : spNode.start.val + j < s.spine_args.val.length := by
          simp only [List.length_take, List.length_drop] at hj2; omega
        exact hext.spineArgsSame (spNode.start.val + j) hj
    · cases h

theorem spineArgs_zero {W : EvalWorld} {s : Kernel.nbe.Store} (hcore : StoreCore W s) :
    spineArgs s 0#u32 = some [] := by
  obtain ⟨hspLen, hst0, hln0⟩ := hcore.spinesNonEmpty
  unfold spineArgs
  have h0 : (0#u32).val = 0 := rfl
  rw [h0, List.getElem?_eq_getElem hspLen]
  simp only [hst0, hln0, h0]
  have hle : 0 + 0 ≤ s.spine_args.val.length := Nat.zero_le _
  rw [ite_eq_left_iff.mpr fun hn => absurd hle hn]
  simp

private theorem isDenseFrame_none : isDenseFrame NONE_U32 = false := by
  unfold isDenseFrame NONE_U32 DENSE_FRAME; decide

theorem EnvDenotes.bounds {s : Kernel.nbe.Store} {env : U32} {k : Nat} {sub : U32}
    {get : Nat → Option U32} (h : EnvDenotes s env k sub get) :
    env.val < s.envs.val.length := by
  cases h with
  | root hi => exact hi
  | cons hi => exact hi
  | dense hi => exact hi
  | sparse hi => exact hi

private theorem popcountBelow_mono (mask : U64) {a b : Nat} (hab : a ≤ b) :
    popcountBelow mask a ≤ popcountBelow mask b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [popcountBelow]; omega

private theorem popcountBelow_lt_of_bitSet (mask : U64) {i : Nat}
    (hb : bitSet64 mask i = true) :
    popcountBelow mask i < popcountBelow mask 64 := by
  have hi64 : i < 64 := by
    unfold bitSet64 at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.1
  have hstep : popcountBelow mask (i + 1) = popcountBelow mask i + 1 := by
    simp [popcountBelow, hb]
  have hle := popcountBelow_mono mask (show i + 1 ≤ 64 by omega)
  omega

theorem EnvDenotes.mono {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {env : U32} {k : Nat} {sub : U32} {get : Nat → Option U32}
    (h : EnvDenotes s env k sub get) : EnvDenotes s' env k sub get := by
  induction h with
  | @root id hi hp hl hf hbase hpr =>
    have hi' := Nat.lt_of_lt_of_le hi hext.envsLen
    obtain ⟨ep, _, el, esub, efs, eb, epr⟩ := hext.envsSame id.val hi
    rw [← esub]
    exact .root hi' (ep.trans hp) (el.trans hl) (efs.trans hf) (eb.trans hbase) (epr.trans hpr)
  | @cons id k sub getP hi hp hne hf hlen hsub hbase hpr _ ih =>
    have hi' := Nat.lt_of_lt_of_le hi hext.envsLen
    obtain ⟨ep, eval, el, esub, efs, eb, epr⟩ := hext.envsSame id.val hi
    have hp' : (s'.envs.val[id.val]'hi').parent.val < s'.envs.val.length := by
      rw [ep]; exact Nat.lt_of_lt_of_le hp hext.envsLen
    obtain ⟨_, _, pel, _, pefs, peb, pepr⟩ := hext.envsSame _ hp
    have hbase' : (s'.envs.val[id.val]'hi').base =
        (if (s'.envs.val[(s'.envs.val[id.val]'hi').parent.val]'hp').frame_start ≠ NONE_U32 ∨
            (s'.envs.val[(s'.envs.val[id.val]'hi').parent.val]'hp').len = 0#u32
         then (s'.envs.val[id.val]'hi').parent
         else (s'.envs.val[(s'.envs.val[id.val]'hi').parent.val]'hp').base) := by
      simp only [ep, eb, pefs, pel, peb]; exact hbase
    have hpr' : (s'.envs.val[id.val]'hi').presence.val =
        ((s'.envs.val[(s'.envs.val[id.val]'hi').parent.val]'hp').presence.val * 2 + 1) % 2 ^ 64 := by
      simp only [ep, epr, pepr]; exact hpr
    have hcons := EnvDenotes.cons hi' hp' (ep.symm ▸ hne) (efs.trans hf)
      (by rw [el]; exact hlen) (esub.trans hsub) hbase' hpr' (ep.symm ▸ ih)
    simpa only [eval] using hcons
  | @dense id hi hd hbase hpr hdle hbound =>
    have hi' := Nat.lt_of_lt_of_le hi hext.envsLen
    obtain ⟨_, _, el, esub, efs, eb, epr⟩ := hext.envsSame id.val hi
    have hbound' : ((s'.envs.val[id.val]'hi').frame_start.val - DENSE_FRAME.val) +
        (s'.envs.val[id.val]'hi').len.val ≤ s'.frame_values.val.length := by
      rw [efs, el]; exact Nat.le_trans hbound hext.frameValsLen
    have hres := EnvDenotes.dense hi' (efs.symm ▸ hd) (eb.trans hbase) (epr.trans hpr)
      (efs.symm ▸ hdle) hbound'
    have hfun : (fun i =>
        if h : i < (s'.envs.val[id.val]'hi').len.val then
          some (s'.frame_values.val[((s'.envs.val[id.val]'hi').frame_start.val - DENSE_FRAME.val) + i]'(by omega))
        else none) =
      (fun i =>
        if h : i < (s.envs.val[id.val]'hi).len.val then
          some (s.frame_values.val[((s.envs.val[id.val]'hi).frame_start.val - DENSE_FRAME.val) + i]'(by omega))
        else none) := by
      funext i
      by_cases hlt : i < (s.envs.val[id.val]'hi).len.val
      · have hlt' : i < (s'.envs.val[id.val]'hi').len.val := by rw [el]; exact hlt
        simp only [hlt, hlt', ↓reduceDIte]
        congr 1
        have hidx : ((s'.envs.val[id.val]'hi').frame_start.val - DENSE_FRAME.val) + i =
            ((s.envs.val[id.val]'hi).frame_start.val - DENSE_FRAME.val) + i := by rw [efs]
        simp only [hidx]
        exact hext.frameValsSame _ (by omega)
      · have hlt' : ¬ i < (s'.envs.val[id.val]'hi').len.val := by rw [el]; exact hlt
        simp only [hlt, hlt', ↓reduceDIte]
    rw [hfun, el, esub] at hres
    exact hres
  | @sparse id kP subP getP hi hne hnd hbase hval hbound hle hsub _ ih =>
    have hi' := Nat.lt_of_lt_of_le hi hext.envsLen
    obtain ⟨ep, ev, el, esub, efs, eb, epr⟩ := hext.envsSame id.val hi
    have hbound' : (s'.envs.val[id.val]'hi').frame_start.val +
        popcountBelow (s'.envs.val[id.val]'hi').presence 64 ≤ s'.frame_values.val.length := by
      rw [efs, epr]; exact Nat.le_trans hbound hext.frameValsLen
    have hres := EnvDenotes.sparse hi' (efs.symm ▸ hne) (efs.symm ▸ hnd) (eb.trans hbase) (ev.trans hval)
      hbound' (el.symm ▸ hle) (by rw [el, esub]; exact hsub) (ep.symm ▸ ih)
    have hfun : (fun i =>
        if i < (s'.envs.val[id.val]'hi').len.val then
          if i < 64 then
            if bitSet64 (s'.envs.val[id.val]'hi').presence i = true then
              s'.frame_values.val[(s'.envs.val[id.val]'hi').frame_start.val +
                popcountBelow (s'.envs.val[id.val]'hi').presence i]?
            else none
          else
            let width := (s'.envs.val[id.val]'hi').len.val - kP
            if i < width then none else getP (i - width)
        else none) =
      (fun i =>
        if i < (s.envs.val[id.val]'hi).len.val then
          if i < 64 then
            if bitSet64 (s.envs.val[id.val]'hi).presence i = true then
              s.frame_values.val[(s.envs.val[id.val]'hi).frame_start.val +
                popcountBelow (s.envs.val[id.val]'hi).presence i]?
            else none
          else
            let width := (s.envs.val[id.val]'hi).len.val - kP
            if i < width then none else getP (i - width)
        else none) := by
      funext i
      simp only [el, efs, epr]
      split
      · split
        · split
          · next hb =>
            have hlt := popcountBelow_lt_of_bitSet _ hb
            have hidx : (s.envs.val[id.val]'hi).frame_start.val +
                popcountBelow (s.envs.val[id.val]'hi).presence i < s.frame_values.val.length := by omega
            have hidx' := Nat.lt_of_lt_of_le hidx hext.frameValsLen
            rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hidx']
            exact congrArg some (hext.frameValsSame _ hidx)
          · rfl
        · rfl
      · rfl
    rw [hfun, el, esub] at hres
    exact hres

theorem EnvDenotes.functional {s : Kernel.nbe.Store} {env : U32}
    {k₁ k₂ : Nat} {sub₁ sub₂ : U32} {get₁ get₂ : Nat → Option U32}
    (h₁ : EnvDenotes s env k₁ sub₁ get₁) (h₂ : EnvDenotes s env k₂ sub₂ get₂) :
    k₁ = k₂ ∧ sub₁ = sub₂ ∧ get₁ = get₂ := by
  induction h₁ generalizing k₂ sub₂ get₂ with
  | @root id hi hp hl hf =>
    cases h₂ with
    | root => exact ⟨rfl, rfl, rfl⟩
    | cons _ _ hne => exact absurd hp hne
    | dense _ hd => rw [hf, isDenseFrame_none] at hd; cases hd
    | sparse _ hne => exact absurd hf hne
  | @cons id k sub getP hi hp hne hf _ _ _ _ _ ih =>
    cases h₂ with
    | root _ hp' => exact absurd hp' hne
    | cons _ _ _ _ _ _ _ _ hpar' =>
      obtain ⟨hk, hs, hg⟩ := ih hpar'
      subst hk; subst hs; subst hg
      exact ⟨rfl, rfl, rfl⟩
    | dense _ hd => rw [hf, isDenseFrame_none] at hd; cases hd
    | sparse _ hne' => exact absurd hf hne'
  | @dense id hi hd =>
    cases h₂ with
    | root _ _ _ hf => rw [hf, isDenseFrame_none] at hd; cases hd
    | cons _ _ _ hf => rw [hf, isDenseFrame_none] at hd; cases hd
    | dense => exact ⟨rfl, rfl, rfl⟩
    | sparse _ _ hnd => rw [hd] at hnd; cases hnd
  | @sparse id kP subP getP hi hne hnd _ _ _ _ _ _ ih =>
    cases h₂ with
    | root _ _ _ hf => exact absurd hf hne
    | cons _ _ _ hf => exact absurd hf hne
    | dense _ hd => rw [hd] at hnd; cases hnd
    | sparse _ _ _ _ _ _ _ _ hpar' =>
      obtain ⟨hk, hs, hg⟩ := ih hpar'
      subst hk; subst hs; subst hg
      exact ⟨rfl, rfl, rfl⟩

theorem ListDenotes.mono {W : EvalWorld} {s s' : Kernel.nbe.Store}
    (hext : StoreExtends s s') {lsIdx : Kernel.nbe.List} {ls : List (Level W.ps.length)}
    (h : ListDenotes W s lsIdx ls) : ListDenotes W s' lsIdx ls := by
  obtain ⟨hi, hfa⟩ := h
  have hi' := Nat.lt_of_lt_of_le hi hext.listsLen
  refine ⟨hi', ?_⟩
  rw [hext.listsSame lsIdx.val hi]
  exact hfa.imp fun _ _ hu => hu.mono hext.uLevelsExt

theorem forall₂_univ_functional {levels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {xs : List U32}
    {ls₁ ls₂ : List (Level ps.length)}
    (h₁ : List.Forall₂ (UnivDenotes levels ps hnodup) xs ls₁)
    (h₂ : List.Forall₂ (UnivDenotes levels ps hnodup) xs ls₂) : ls₁ = ls₂ := by
  induction h₁ generalizing ls₂ with
  | nil => cases h₂; rfl
  | cons hxy _ ih =>
    cases h₂ with
    | cons hxy' htl' =>
      exact congrArg₂ List.cons (UnivDenotes.functional hxy hxy') (ih htl')

theorem ListDenotes.functional {W : EvalWorld} {s : Kernel.nbe.Store}
    {lsIdx : Kernel.nbe.List} {ls₁ ls₂ : List (Level W.ps.length)}
    (h₁ : ListDenotes W s lsIdx ls₁) (h₂ : ListDenotes W s lsIdx ls₂) : ls₁ = ls₂ := by
  obtain ⟨_, hfa₁⟩ := h₁
  obtain ⟨_, hfa₂⟩ := h₂
  exact forall₂_univ_functional hfa₁ hfa₂

theorem SubstDenotes.mono {W : EvalWorld} {s s' : Kernel.nbe.Store}
    (hext : StoreExtends s s') {sub : U32} {ps₀ : List U32} {hnd₀ : ps₀.Nodup}
    {ls : Param ps₀.length → Level W.ps.length}
    (h : SubstDenotes W s sub ps₀ hnd₀ ls) : SubstDenotes W s' sub ps₀ hnd₀ ls := by
  rcases h with ⟨hnone, hp, hls⟩ | ⟨hne, hi, lvList, hps, hld, hlen, hls⟩
  · exact Or.inl ⟨hnone, hp, hls⟩
  · right
    have hi' := Nat.lt_of_lt_of_le hi hext.substsLen
    refine ⟨hne, hi', lvList, ?_, ?_, hlen, hls⟩
    · rw [hext.substsSame sub.val hi]; exact hps
    · rw [hext.substsSame sub.val hi]; exact hld.mono hext

theorem SubstDenotes.functional {W : EvalWorld} {s : Kernel.nbe.Store} {sub : U32}
    {ps₁ ps₂ : List U32} {hnd₁ : ps₁.Nodup} {hnd₂ : ps₂.Nodup}
    {ls₁ : Param ps₁.length → Level W.ps.length} {ls₂ : Param ps₂.length → Level W.ps.length}
    (h₁ : SubstDenotes W s sub ps₁ hnd₁ ls₁) (h₂ : SubstDenotes W s sub ps₂ hnd₂ ls₂) :
    ∃ _ : ps₁ = ps₂, HEq ls₁ ls₂ := by
  rcases h₁ with ⟨hnone, hps₁, hls₁⟩ | ⟨hne, _, lv₁, hps₁, hld₁, _, hls₁⟩
  · rcases h₂ with ⟨_, hps₂, hls₂⟩ | ⟨hne₂, _⟩
    · subst hps₁; subst hps₂
      exact ⟨rfl, heq_of_eq (funext fun i => by rw [hls₁ i, hls₂ i])⟩
    · exact absurd hnone hne₂
  · rcases h₂ with ⟨hnone₂, _⟩ | ⟨_, _, lv₂, hps₂, hld₂, _, hls₂⟩
    · exact absurd hnone₂ hne
    · subst hps₁; subst hps₂
      have hlvEq := hld₁.functional hld₂
      subst hlvEq
      exact ⟨rfl, heq_of_eq (funext fun i => by rw [hls₁ i, hls₂ i])⟩

theorem SubstDenotes.none_self (W : EvalWorld) (s : Kernel.nbe.Store) :
    SubstDenotes W s NONE_U32 W.ps W.hnodup Level.param :=
  Or.inl ⟨rfl, rfl, fun _ => rfl⟩

/-! ### 2. `ValRigidsBelow` / `EnvRigidsBelow` Monotonicity & Depth Ordering -/

theorem ValRigidsBelow.mono {s s' : Kernel.nbe.Store} (hext : StoreExtends s s') {d : Nat}
    {v : U32} (h : ValRigidsBelow s d v) : ValRigidsBelow s' d v :=
  @ValRigidsBelow.rec s d
    (fun v _ => ValRigidsBelow s' d v)
    (fun env _ => EnvRigidsBelow s' d env)
    (fun hs => .unused (slotVal_mono hext hs))
    (fun hs => .sort (slotVal_mono hext hs))
    (fun hs => .nat (slotVal_mono hext hs))
    (fun hs => .str (slotVal_mono hext hs))
    (fun hs _ ih => .lam (slotVal_mono hext hs) ih)
    (fun hs _ ih => .pi (slotVal_mono hext hs) ih)
    (fun hs _ _ ihv ihe => .lamType (slotVal_mono hext hs) ihv ihe)
    (fun hs hlt _ hsp _ ihty ihargs =>
      .neuVar (slotVal_mono hext hs) hlt ihty (spineArgs_mono hext hsp) ihargs)
    (fun hs hsp _ ihargs => .neuConst (slotVal_mono hext hs) (spineArgs_mono hext hsp) ihargs)
    (fun hs hsp _ ihargs => .neuLocal (slotVal_mono hext hs) (spineArgs_mono hext hsp) ihargs)
    (fun hs _ hsp _ ihmaj ihargs =>
      .neuProj (slotVal_mono hext hs) ihmaj (spineArgs_mono hext hsp) ihargs)
    (fun hden _ ih => .mk (hden.mono hext) ih)
    v h

theorem EnvRigidsBelow.mono {s s' : Kernel.nbe.Store} (hext : StoreExtends s s') {d : Nat}
    {env : U32} (h : EnvRigidsBelow s d env) : EnvRigidsBelow s' d env := by
  cases h with
  | mk hden hall => exact .mk (hden.mono hext) fun i u hu => (hall i u hu).mono hext

theorem ValRigidsBelow.of_le {s : Kernel.nbe.Store} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {v : U32} (h : ValRigidsBelow s d₁ v) : ValRigidsBelow s d₂ v :=
  @ValRigidsBelow.rec s d₁
    (fun v _ => ValRigidsBelow s d₂ v)
    (fun env _ => EnvRigidsBelow s d₂ env)
    (fun hs => .unused hs)
    (fun hs => .sort hs)
    (fun hs => .nat hs)
    (fun hs => .str hs)
    (fun hs _ ih => .lam hs ih)
    (fun hs _ ih => .pi hs ih)
    (fun hs _ _ ihv ihe => .lamType hs ihv ihe)
    (fun hs hlt _ hsp _ ihty ihargs =>
      .neuVar hs (Nat.lt_of_lt_of_le hlt hle) ihty hsp ihargs)
    (fun hs hsp _ ihargs => .neuConst hs hsp ihargs)
    (fun hs hsp _ ihargs => .neuLocal hs hsp ihargs)
    (fun hs _ hsp _ ihmaj ihargs => .neuProj hs ihmaj hsp ihargs)
    (fun hden _ ih => .mk hden ih)
    v h

theorem EnvRigidsBelow.of_le {s : Kernel.nbe.Store} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {env : U32} (h : EnvRigidsBelow s d₁ env) : EnvRigidsBelow s d₂ env := by
  cases h with
  | mk hden hall => exact .mk hden fun i u hu => (hall i u hu).of_le hle

/-! ### 3. `ExprDenotes`: `ProjFree`, `TeleAnnotIndep`, Functionality, and Support Re-indexing -/

theorem StepOneEvalExpr.projFree {W : EvalWorld} {env : Kernel.env.Environment} {e : U32}
    (h : StepOneEvalExpr W env e) : ProjFree W.nodes e := by
  induction h with
  | sort hn => exact .sort hn
  | bound hn => exact .bound hn
  | constOpaque hn _ => exact .const hn
  | pi hn _ _ _ ihd ihb => exact .pi hn ihd ihb

theorem StepOneInferExpr.projFree {W : EvalWorld} {env : Kernel.env.Environment} {e : U32}
    (h : StepOneInferExpr W env e) : ProjFree W.nodes e := by
  induction h with
  | sort hn => exact .sort hn
  | bound hn => exact .bound hn
  | constMono hn => exact .const hn
  | lam hn _ _ _ _ ihd ihb => exact .lam hn ihd ihb
  | pi hn _ _ _ _ ihd ihb => exact .pi hn ihd ihb
  | app hn _ _ _ _ _ ihf iha => exact .app hn ihf iha

theorem rawUnivDenotes_mono_fn {l₁ l₂ : Nat → Option Kernel.level_ast.Univ}
    (hext : ∀ i u, l₁ i = some u → l₂ i = some u)
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {r : RawLevel ps.length}
    (h : RawUnivDenotes l₁ ps hnodup l r) : RawUnivDenotes l₂ ps hnodup l r := by
  induction h with
  | zero hi => exact .zero (hext _ _ hi)
  | param hi hp => exact .param (hext _ _ hi) hp
  | succ hi _ ih => exact .succ (hext _ _ hi) ih
  | max hi _ _ ih₁ ih₂ => exact .max (hext _ _ hi) ih₁ ih₂
  | imax hi _ _ ih₁ ih₂ => exact .imax (hext _ _ hi) ih₁ ih₂

theorem univDenotes_mono_fn {l₁ l₂ : Nat → Option Kernel.level_ast.Univ}
    (hext : ∀ i u, l₁ i = some u → l₂ i = some u)
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {u : Level ps.length}
    (h : UnivDenotes l₁ ps hnodup l u) : UnivDenotes l₂ ps hnodup l u := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rawUnivDenotes_mono_fn hext hr, rfl⟩

/-- `Proj`-free `ExprDenotes` depends only on binder arity `n`, not on `Ξ` (`TeleAnnotIndep`). -/
theorem ExprDenotes.retele_projFree {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option Kernel.expr_ast.Node}
    {levels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {e : U32} (hpf : ProjFree nodes e) :
    ∀ {n m₁ m₂ : Nat} {Ξ₁ : LocalTele ζ ps.length n m₁} {Ξ₂ : LocalTele ζ ps.length n m₂}
      {φ : U32 → Option (Var n)} {r : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ₁ φ e r →
      ExprDenotes E K B nodes levels ps hnodup Ξ₂ φ e r := by
  induction hpf with
  | bound hn =>
    intro _ _ _ _ _ _ _ hr
    cases hr with | bound hlt hn' => exact .bound hlt hn' | _ => simp [hn] at *
  | free hn =>
    intro _ _ _ _ _ _ _ hr
    cases hr with | free hn' hφ => exact .free hn' hφ | _ => simp [hn] at *
  | sort hn =>
    intro _ _ _ _ _ _ _ hr
    cases hr with | sort hn' hu => exact .sort hn' hu | _ => simp [hn] at *
  | const hn =>
    intro _ _ _ _ _ _ _ hr
    cases hr with | const hn' hres hcoord hls hden => exact .const hn' hres hcoord hls hden | _ => simp [hn] at *
  | nat hn =>
    intro _ _ _ _ _ _ _ hr
    cases hr with | natLit hn' hlit => exact .natLit hn' hlit | _ => simp [hn] at *
  | str hn =>
    intro _ _ _ _ _ _ _ hr
    cases hr with | strLit hn' hlit => exact .strLit hn' hlit | _ => simp [hn] at *
  | app hn _ _ ihf iha =>
    intro _ _ _ _ _ _ _ hr
    cases hr with
    | app hn' hf ha => cases Option.some.inj (hn.symm.trans hn'); exact .app hn (ihf hf) (iha ha)
    | _ => simp [hn] at *
  | lam hn _ _ ihd ihb =>
    intro _ _ _ _ _ _ _ hr
    cases hr with
    | lam hn' hd hb => cases Option.some.inj (hn.symm.trans hn'); exact .lam hn (ihd hd) (ihb hb)
    | _ => simp [hn] at *
  | pi hn _ _ ihd ihb =>
    intro _ _ _ _ _ _ _ hr
    cases hr with
    | pi hn' hd hb => cases Option.some.inj (hn.symm.trans hn'); exact .pi hn (ihd hd) (ihb hb)
    | _ => simp [hn] at *
  | letE hn _ _ _ iht ihv ihb =>
    intro _ _ _ _ _ _ _ hr
    cases hr with
    | letE hn' ht hv hb =>
      cases Option.some.inj (hn.symm.trans hn'); exact .letE hn (iht ht) (ihv hv) (ihb hb)
    | _ => simp [hn] at *

theorem teleAnnotIndep_of_projFree (W : EvalWorld) (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (e : U32) :
    TeleAnnotIndep W ps₀ hnd₀ e :=
  fun hpf _ _ _ _ _ => ⟨ExprDenotes.retele_projFree hpf, ExprDenotes.retele_projFree hpf⟩

/-- Any two `ExprDenotes` readings of a `ProjFree` expression are syntactically equal. -/
theorem ExprDenotes.functional_projFree {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option Kernel.expr_ast.Node}
    {levels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {r₁ r₂ : Expr ζ ps.length n}
    (hpf : ProjFree nodes e)
    (h₁ : ExprDenotes E K B nodes levels ps hnodup Ξ φ e r₁)
    (h₂ : ExprDenotes E K B nodes levels ps hnodup Ξ φ e r₂) :
    r₁ = r₂ := by
  induction h₁ with
  | bound _ hn =>
    cases h₂ with | bound _ hn' => cases Option.some.inj (hn.symm.trans hn'); rfl | _ => simp [hn] at *
  | free hn hφ =>
    cases h₂ with
    | free hn' hφ' =>
      cases Option.some.inj (hn.symm.trans hn')
      cases Option.some.inj (hφ.symm.trans hφ'); rfl
    | _ => simp [hn] at *
  | sort hn hu =>
    cases h₂ with
    | sort hn' hu' =>
      cases Option.some.inj (hn.symm.trans hn')
      exact congrArg Expr.sort (UnivDenotes.functional hu hu')
    | _ => simp [hn] at *
  | const hn hres hcoord hls hden =>
    cases h₂ with
    | const hn' hres' hcoord' hls' hden' =>
      cases Option.some.inj (hn.symm.trans hn')
      cases Option.some.inj (hres.symm.trans hres')
      cases Option.some.inj (hcoord.symm.trans hcoord')
      have hlsEq := forall₂_univ_functional hls hls'
      subst hlsEq
      cases Option.some.inj (hden.symm.trans hden'); rfl
    | _ => simp [hn] at *
  | app hn _ _ ihf iha =>
    cases hpf with
    | app hn0 hpfF hpfA =>
      cases Option.some.inj (hn.symm.trans hn0)
      cases h₂ with
      | app hn' hf' ha' =>
        cases Option.some.inj (hn.symm.trans hn')
        exact congrArg₂ Expr.app (ihf hpfF hf') (iha hpfA ha')
      | _ => simp [hn] at *
    | _ => simp [hn] at *
  | lam hn _ _ iht ihb =>
    cases hpf with
    | lam hn0 hpfT hpfB =>
      cases Option.some.inj (hn.symm.trans hn0)
      cases h₂ with
      | lam hn' ht' hb' =>
        cases Option.some.inj (hn.symm.trans hn')
        have hteq := iht hpfT ht'; subst hteq
        exact congrArg (Expr.lam _) (ihb hpfB hb')
      | _ => simp [hn] at *
    | _ => simp [hn] at *
  | pi hn _ _ iht ihb =>
    cases hpf with
    | pi hn0 hpfT hpfB =>
      cases Option.some.inj (hn.symm.trans hn0)
      cases h₂ with
      | pi hn' ht' hb' =>
        cases Option.some.inj (hn.symm.trans hn')
        have hteq := iht hpfT ht'; subst hteq
        exact congrArg (Expr.forallE _) (ihb hpfB hb')
      | _ => simp [hn] at *
    | _ => simp [hn] at *
  | letE hn _ _ _ iht ihv ihb =>
    cases hpf with
    | letE hn0 hpfT hpfV hpfB =>
      cases Option.some.inj (hn.symm.trans hn0)
      cases h₂ with
      | letE hn' ht' hv' hb' =>
        cases Option.some.inj (hn.symm.trans hn')
        have hteq := iht hpfT ht'; have hveq := ihv hpfV hv'
        subst hteq; subst hveq
        exact congrArg (Expr.letE _ _) (ihb hpfB hb')
      | _ => simp [hn] at *
    | _ => simp [hn] at *
  | natLit hn hlit =>
    cases h₂ with
    | natLit hn' hlit' =>
      cases Option.some.inj (hn.symm.trans hn')
      cases Option.some.inj (hlit.symm.trans hlit'); rfl
    | _ => simp [hn] at *
  | strLit hn hlit =>
    cases h₂ with
    | strLit hn' hlit' =>
      cases Option.some.inj (hn.symm.trans hn')
      cases Option.some.inj (hlit.symm.trans hlit'); rfl
    | _ => simp [hn] at *
  | proj hn => cases hpf <;> simp [hn] at *

private theorem lift_agree {ζ : Sigs} {ℓ k k' n : Nat}
    {σ : Subst ζ ℓ k n} {σ' : Subst ζ ℓ k' n} {P : Nat → Prop}
    (hagree : ∀ i (hk : i < k) (hk' : i < k'), P i →
      σ ⟨k - 1 - i, by omega⟩ = σ' ⟨k' - 1 - i, by omega⟩) :
    ∀ i (hk : i < k + 1) (hk' : i < k' + 1), (∀ j, i = j + 1 → P j) →
      σ.lift ⟨k + 1 - 1 - i, by omega⟩ = σ'.lift ⟨k' + 1 - 1 - i, by omega⟩ := by
  intro i hk hk' hi
  cases i with
  | zero =>
    have h1 : (⟨k + 1 - 1 - 0, by omega⟩ : Var (k + 1)) = Fin.last k := Fin.ext (by simp)
    have h2 : (⟨k' + 1 - 1 - 0, by omega⟩ : Var (k' + 1)) = Fin.last k' := Fin.ext (by simp)
    rw [h1, h2, Subst.lift_last, Subst.lift_last]
  | succ j =>
    have h1 : (⟨k + 1 - 1 - (j + 1), by omega⟩ : Var (k + 1)) =
        (⟨k - 1 - j, by omega⟩ : Var k).castSucc := Fin.ext (by simp; omega)
    have h2 : (⟨k' + 1 - 1 - (j + 1), by omega⟩ : Var (k' + 1)) =
        (⟨k' - 1 - j, by omega⟩ : Var k').castSucc := Fin.ext (by simp; omega)
    rw [h1, h2, Subst.lift_castSucc, Subst.lift_castSucc]
    exact congrArg Expr.wk (hagree j (by omega) (by omega) (hi j rfl))

/-- Lemma 2(3): Support re-indexing proof (`SupportReindexProp`) for `ProjFree` expressions. -/
theorem ExprDenotes.support_reindex_projFree {W : EvalWorld} {ps₀ : List U32} {hnd₀ : ps₀.Nodup}
    {e : U32} (k k' : Nat) :
    SupportReindexProp W ps₀ hnd₀ e k k' := by
  intro hpf hbound n σ σ' hagree r hr
  induction hpf generalizing k k' n σ σ' r with
  | bound hn =>
    cases hr with
    | bound _ hn' =>
      cases Option.some.inj (hn.symm.trans hn')
      have hidx := hbound _ (.bound hn)
      refine ⟨.var ⟨k' - 1 - _, by omega⟩, .bound (by omega) hn, ?_⟩
      simpa only [Expr.subst] using hagree _ hidx.1 hidx.2 (.bound hn)
    | _ => simp [hn] at *
  | free hn =>
    cases hr with | free _ hφ => simp at hφ | _ => simp [hn] at *
  | sort hn =>
    cases hr with
    | sort hn' hu => cases Option.some.inj (hn.symm.trans hn'); exact ⟨.sort _, .sort hn hu, rfl⟩
    | _ => simp [hn] at *
  | const hn =>
    cases hr with
    | const hn' hres hcoord hls hden =>
      cases Option.some.inj (hn.symm.trans hn')
      exact ⟨_, .const hn hres hcoord hls hden, by simp⟩
    | _ => simp [hn] at *
  | nat hn =>
    cases hr with
    | natLit hn' hlit =>
      cases Option.some.inj (hn.symm.trans hn'); exact ⟨_, .natLit hn hlit, by simp⟩
    | _ => simp [hn] at *
  | str hn =>
    cases hr with
    | strLit hn' hlit =>
      cases Option.some.inj (hn.symm.trans hn'); exact ⟨_, .strLit hn hlit, by simp⟩
    | _ => simp [hn] at *
  | app hn _ _ ihf iha =>
    cases hr with
    | app hn' hf ha =>
      cases Option.some.inj (hn.symm.trans hn')
      obtain ⟨f', hf', hfeq⟩ := ihf k k' (fun i hi => hbound i (.appL hn hi)) σ σ'
        (fun i hk hk' hi => hagree i hk hk' (.appL hn hi)) _ hf
      obtain ⟨a', ha', haeq⟩ := iha k k' (fun i hi => hbound i (.appR hn hi)) σ σ'
        (fun i hk hk' hi => hagree i hk hk' (.appR hn hi)) _ ha
      exact ⟨.app f' a', .app hn hf' ha', by simp [Expr.subst, hfeq, haeq]⟩
    | _ => simp [hn] at *
  | lam hn _ hpfb ihd ihb =>
    cases hr with
    | lam hn' hd hb =>
      cases Option.some.inj (hn.symm.trans hn')
      obtain ⟨d', hd', hdeq⟩ := ihd k k' (fun i hi => hbound i (.lamDom hn hi)) σ σ'
        (fun i hk hk' hi => hagree i hk hk' (.lamDom hn hi)) _ hd
      have hlf : liftFree (fun (_ : U32) => (none : Option (Var k))) = fun _ => none := by funext _; rfl
      have hlf' : liftFree (fun (_ : U32) => (none : Option (Var k'))) = fun _ => none := by funext _; rfl
      rw [hlf] at hb
      have hb_vt := ExprDenotes.retele_projFree hpfb (Ξ₂ := varTele (k + 1)) hb
      obtain ⟨b', hb', hbeq⟩ := ihb (k + 1) (k' + 1)
        (fun i hi => by
          cases i with
          | zero => exact ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩
          | succ j => have := hbound j (.lamBody hn hi); omega)
        σ.lift σ'.lift
        (fun i hk hk' hi => lift_agree (P := fun j => LooseIn W.nodes _ (j + 1))
          (fun j hj1 hj2 hj => hagree j hj1 hj2 (.lamBody hn hj)) i hk hk' (fun j hj => hj ▸ hi))
        _ hb_vt
      have hb'_snoc := ExprDenotes.retele_projFree hpfb (Ξ₂ := (varTele k').snocVar d') hb'
      rw [← hlf'] at hb'_snoc
      exact ⟨.lam d' b', .lam hn hd' hb'_snoc, by simp [Expr.subst, hdeq, hbeq]⟩
    | _ => simp [hn] at *
  | pi hn _ hpfb ihd ihb =>
    cases hr with
    | pi hn' hd hb =>
      cases Option.some.inj (hn.symm.trans hn')
      obtain ⟨d', hd', hdeq⟩ := ihd k k' (fun i hi => hbound i (.piDom hn hi)) σ σ'
        (fun i hk hk' hi => hagree i hk hk' (.piDom hn hi)) _ hd
      have hlf : liftFree (fun (_ : U32) => (none : Option (Var k))) = fun _ => none := by funext _; rfl
      have hlf' : liftFree (fun (_ : U32) => (none : Option (Var k'))) = fun _ => none := by funext _; rfl
      rw [hlf] at hb
      have hb_vt := ExprDenotes.retele_projFree hpfb (Ξ₂ := varTele (k + 1)) hb
      obtain ⟨b', hb', hbeq⟩ := ihb (k + 1) (k' + 1)
        (fun i hi => by
          cases i with
          | zero => exact ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩
          | succ j => have := hbound j (.piBody hn hi); omega)
        σ.lift σ'.lift
        (fun i hk hk' hi => lift_agree (P := fun j => LooseIn W.nodes _ (j + 1))
          (fun j hj1 hj2 hj => hagree j hj1 hj2 (.piBody hn hj)) i hk hk' (fun j hj => hj ▸ hi))
        _ hb_vt
      have hb'_snoc := ExprDenotes.retele_projFree hpfb (Ξ₂ := (varTele k').snocVar d') hb'
      rw [← hlf'] at hb'_snoc
      exact ⟨.forallE d' b', .pi hn hd' hb'_snoc, by simp [Expr.subst, hdeq, hbeq]⟩
    | _ => simp [hn] at *
  | letE hn _ _ hpfb iht ihv ihb =>
    cases hr with
    | letE hn' ht hv hb =>
      cases Option.some.inj (hn.symm.trans hn')
      obtain ⟨t', ht', hteq⟩ := iht k k' (fun i hi => hbound i (.letTy hn hi)) σ σ'
        (fun i hk hk' hi => hagree i hk hk' (.letTy hn hi)) _ ht
      obtain ⟨v', hv', hveq⟩ := ihv k k' (fun i hi => hbound i (.letVal hn hi)) σ σ'
        (fun i hk hk' hi => hagree i hk hk' (.letVal hn hi)) _ hv
      have hlf : liftFree (fun (_ : U32) => (none : Option (Var k))) = fun _ => none := by funext _; rfl
      have hlf' : liftFree (fun (_ : U32) => (none : Option (Var k'))) = fun _ => none := by funext _; rfl
      rw [hlf] at hb
      have hb_vt := ExprDenotes.retele_projFree hpfb (Ξ₂ := varTele (k + 1)) hb
      obtain ⟨b', hb', hbeq⟩ := ihb (k + 1) (k' + 1)
        (fun i hi => by
          cases i with
          | zero => exact ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩
          | succ j => have := hbound j (.letBody hn hi); omega)
        σ.lift σ'.lift
        (fun i hk hk' hi => lift_agree (P := fun j => LooseIn W.nodes _ (j + 1))
          (fun j hj1 hj2 hj => hagree j hj1 hj2 (.letBody hn hj)) i hk hk' (fun j hj => hj ▸ hi))
        _ hb_vt
      have hb'_snoc := ExprDenotes.retele_projFree hpfb (Ξ₂ := (varTele k').snocLet t' v') hb'
      rw [← hlf'] at hb'_snoc
      exact ⟨.letE t' v' b', .letE hn ht' hv' hb'_snoc, by simp [Expr.subst, hteq, hveq, hbeq]⟩
    | _ => simp [hn] at *

/-- Any two substitutions agreeing on all loose variables of a `ProjFree` expression yield
propositionally equal instantiated expressions. -/
theorem ExprDenotes.subst_eq_of_agree {W : EvalWorld} {ps₀ : List U32} {hnd₀ : ps₀.Nodup}
    {e : U32} (hpf : ProjFree W.nodes e) {k n : Nat}
    (r : Expr W.ζ ps₀.length k)
    (hr : ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e r)
    (ls : Param ps₀.length → Level W.ps.length)
    {σ₁ σ₂ : Subst W.ζ W.ps.length k n}
    (hagree : ∀ i (hi : i < k), LooseIn W.nodes e i →
      σ₁ ⟨k - 1 - i, by omega⟩ = σ₂ ⟨k - 1 - i, by omega⟩) :
    (r{ls}).subst σ₁ = (r{ls}).subst σ₂ := by
  induction hpf generalizing k n r with
  | bound hn =>
    cases hr with
    | bound hlt hn' =>
      cases Option.some.inj (hn.symm.trans hn')
      simpa using hagree _ hlt (.bound hn)
    | _ => simp [hn] at *
  | free hn => cases hr with | free _ hφ => simp at hφ | _ => simp [hn] at *
  | sort hn => cases hr with | sort _ _ => rfl | _ => simp [hn] at *
  | const hn => cases hr with | const _ _ _ _ _ => simp | _ => simp [hn] at *
  | nat hn => cases hr with | natLit _ _ => simp | _ => simp [hn] at *
  | str hn => cases hr with | strLit _ _ => simp | _ => simp [hn] at *
  | app hn _ _ ihf iha =>
    cases hr with
    | app hn' hf ha =>
      cases Option.some.inj (hn.symm.trans hn')
      simp only [Expr.instL_app, Expr.subst]
      exact congrArg₂ Expr.app
        (ihf _ hf fun i hi hl => hagree i hi (.appL hn hl))
        (iha _ ha fun i hi hl => hagree i hi (.appR hn hl))
    | _ => simp [hn] at *
  | lam hn _ hpfb ihd ihb =>
    cases hr with
    | lam hn' hd hb =>
      cases Option.some.inj (hn.symm.trans hn')
      have hlf : liftFree (fun (_ : U32) => (none : Option (Var k))) = fun _ => none := by funext _; rfl
      rw [hlf] at hb
      have hb_vt := ExprDenotes.retele_projFree hpfb (Ξ₂ := varTele (k + 1)) hb
      have h1 := ihd _ hd fun i hi hl => hagree i hi (.lamDom hn hl)
      have h2 := ihb _ hb_vt fun i hi hl => lift_agree (P := fun j => LooseIn W.nodes _ (j + 1))
          (fun j hj _ hlj => hagree j hj (.lamBody hn hlj)) i hi hi (fun j hj => hj ▸ hl)
      simpa using congrArg₂ Expr.lam h1 h2
    | _ => simp [hn] at *
  | pi hn _ hpfb ihd ihb =>
    cases hr with
    | pi hn' hd hb =>
      cases Option.some.inj (hn.symm.trans hn')
      have hlf : liftFree (fun (_ : U32) => (none : Option (Var k))) = fun _ => none := by funext _; rfl
      rw [hlf] at hb
      have hb_vt := ExprDenotes.retele_projFree hpfb (Ξ₂ := varTele (k + 1)) hb
      have h1 := ihd _ hd fun i hi hl => hagree i hi (.piDom hn hl)
      have h2 := ihb _ hb_vt fun i hi hl => lift_agree (P := fun j => LooseIn W.nodes _ (j + 1))
          (fun j hj _ hlj => hagree j hj (.piBody hn hlj)) i hi hi (fun j hj => hj ▸ hl)
      simpa using congrArg₂ Expr.forallE h1 h2
    | _ => simp [hn] at *
  | letE hn _ _ hpfb iht ihv ihb =>
    cases hr with
    | letE hn' ht hv hb =>
      cases Option.some.inj (hn.symm.trans hn')
      have hlf : liftFree (fun (_ : U32) => (none : Option (Var k))) = fun _ => none := by funext _; rfl
      rw [hlf] at hb
      have hb_vt := ExprDenotes.retele_projFree hpfb (Ξ₂ := varTele (k + 1)) hb
      have h1 := iht _ ht fun i hi hl => hagree i hi (.letTy hn hl)
      have h2 := ihv _ hv fun i hi hl => hagree i hi (.letVal hn hl)
      have h3 := ihb _ hb_vt fun i hi hl => lift_agree (P := fun j => LooseIn W.nodes _ (j + 1))
          (fun j hj _ hlj => hagree j hj (.letBody hn hlj)) i hi hi (fun j hj => hj ▸ hl)
      simpa using congr (congrArg₂ Expr.letE h1 h2) h3
    | _ => simp [hn] at *

/-! ### 4. `RepR.mono`, Frame Lemma (`RepR.agree_below`), and Binder Weakening (`RepR.wk_snoc`) -/

theorem RepR.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {ρ : Nat → Option (Var n)}
    {v : U32} {e : Expr W.ζ W.ps.length n}
    (hr : RepR W s Γ ρ v e) : RepR W s' Γ ρ v e :=
  @RepR.rec W s n Γ ρ
    (fun h e _ => HeadRep W s' Γ ρ h e)
    (fun v e _ => RepR W s' Γ ρ v e)
    (fun hρ _ ihty => .var hρ ihty)
    (fun hres hcoord hls hden => .const hres hcoord (hls.mono hext) hden)
    (fun hs hu => .sort (slotVal_mono hext hs) (hu.mono hext.uLevelsExt))
    (fun hs _ hsp hlen _ ihh ihargs =>
      .neutral (slotVal_mono hext hs) ihh (spineArgs_mono hext hsp) hlen ihargs)
    (fun vals hs henv hsub hd hb hget _ ihrep =>
      .lam vals (slotVal_mono hext hs) (henv.mono hext) (hsub.mono hext) hd hb hget ihrep)
    (fun vals hs henv hsub hd hb hget _ ihrep =>
      .pi vals (slotVal_mono hext hs) (henv.mono hext) (hsub.mono hext) hd hb hget ihrep)
    (fun vals hs _ henv hsub hb hget _ hty ihdv ihrep =>
      .lamType vals (slotVal_mono hext hs) ihdv (henv.mono hext) (hsub.mono hext) hb hget ihrep hty)
    v e hr

theorem HeadRep.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {ρ : Nat → Option (Var n)}
    {h : Kernel.nbe.Head} {e : Expr W.ζ W.ps.length n}
    (hh : HeadRep W s Γ ρ h e) : HeadRep W s' Γ ρ h e := by
  cases hh with
  | var hρ hty => exact .var hρ (hty.mono hext)
  | const hres hcoord hls hden => exact .const hres hcoord (hls.mono hext) hden

theorem RepR.agree_below {W : EvalWorld} {s : Kernel.nbe.Store} {n d : Nat}
    {Γ : Ctx W.ζ W.ps.length 0 n} {ρ₁ ρ₂ : Nat → Option (Var n)}
    (hagree : ∀ l, l < d → ρ₁ l = ρ₂ l)
    {v : U32} {e : Expr W.ζ W.ps.length n}
    (hr : RepR W s Γ ρ₁ v e) (hrig : ValRigidsBelow s d v) :
    RepR W s Γ ρ₂ v e :=
  @RepR.rec W s n Γ ρ₁
    (fun h e _ =>
      (match h with
       | .Var lvl ty => lvl.val < d ∧ ValRigidsBelow s d ty
       | _ => True) → HeadRep W s Γ ρ₂ h e)
    (fun v e _ => ValRigidsBelow s d v → RepR W s Γ ρ₂ v e)
    (fun hρ _ ihty hrig => .var ((hagree _ hrig.1).symm.trans hρ) (ihty hrig.2))
    (fun hres hcoord hls hden _ => .const hres hcoord hls hden)
    (fun hs hu _ => .sort hs hu)
    (fun hs hh hsp hlen _ ihh ihargs hrig => by
      cases hh with
      | var _ _ =>
        cases hrig with
        | neuVar hs' hlt htyrig hsp' hargsrig =>
          cases Option.some.inj (hs.symm.trans hs')
          cases Option.some.inj (hsp.symm.trans hsp')
          exact .neutral hs (ihh ⟨hlt, htyrig⟩) hsp hlen
            (fun i hi => ihargs i hi (hargsrig _ (List.getElem_mem hi)))
        | _ => simp [hs] at *
      | const _ _ _ _ =>
        cases hrig with
        | neuConst hs' hsp' hargsrig =>
          cases Option.some.inj (hs.symm.trans hs')
          cases Option.some.inj (hsp.symm.trans hsp')
          exact .neutral hs (ihh trivial) hsp hlen
            (fun i hi => ihargs i hi (hargsrig _ (List.getElem_mem hi)))
        | _ => simp [hs] at *)
    (fun vals hs henv hsub hd hb hget _ ihrep hrig => by
      cases hrig with
      | lam hs' henvrig =>
        cases Option.some.inj (hs.symm.trans hs')
        cases henvrig with
        | mk hden' hall =>
          obtain ⟨_, _, hgetEq⟩ := henv.functional hden'; subst hgetEq
          exact .lam vals hs henv hsub hd hb hget fun i hi hsup =>
            ihrep i hi hsup (hall i _ (hget i hi hsup))
      | _ => simp [hs] at *)
    (fun vals hs henv hsub hd hb hget _ ihrep hrig => by
      cases hrig with
      | pi hs' henvrig =>
        cases Option.some.inj (hs.symm.trans hs')
        cases henvrig with
        | mk hden' hall =>
          obtain ⟨_, _, hgetEq⟩ := henv.functional hden'; subst hgetEq
          exact .pi vals hs henv hsub hd hb hget fun i hi hsup =>
            ihrep i hi hsup (hall i _ (hget i hi hsup))
      | _ => simp [hs] at *)
    (fun vals hs _ henv hsub hb hget _ hty ihdv ihrep hrig => by
      cases hrig with
      | lamType hs' hdvrig henvrig =>
        cases Option.some.inj (hs.symm.trans hs')
        cases henvrig with
        | mk hden' hall =>
          obtain ⟨_, _, hgetEq⟩ := henv.functional hden'; subst hgetEq
          exact .lamType vals hs (ihdv hdvrig) henv hsub hb hget
            (fun i hi hsup => ihrep i hi hsup (hall i _ (hget i hi hsup))) hty
      | _ => simp [hs] at *)
    v e hr hrig

private theorem applySpineExpr_wk {ζ : Sigs} {ℓ n : Nat} (h : Expr ζ ℓ n)
    (args : List (Expr ζ ℓ n)) :
    (applySpineExpr h args).wk = applySpineExpr h.wk (args.map Expr.wk) := by
  induction args generalizing h with
  | nil => rfl
  | cons a rest ih =>
    have happ : (Expr.app h a).wk = Expr.app h.wk a.wk := by simp [Expr.wk, Expr.wkFrom]
    simpa only [applySpineExpr, List.foldl_cons, List.map_cons, happ] using ih (.app h a)

private theorem subst_wk_eq_subst {ζ : Sigs} {ℓ k n : Nat}
    (σ : Subst ζ ℓ k n) (e : Expr ζ ℓ k) :
    (e.subst σ).wk = e.subst (fun w => (σ w).wk) := by
  rw [← Expr.subst_wk, Expr.subst_subst]
  congr 1; funext w; exact Expr.subst_wk (σ w)

private theorem subst_lift_wkFrom {ζ : Sigs} {ℓ k n : Nat}
    (σ : Subst ζ ℓ k n) (e : Expr ζ ℓ (k + 1)) :
    (e.subst σ.lift).wkFrom n = e.subst (Subst.lift fun w => (σ w).wk) := by
  rw [Expr.subst_wkFrom]
  congr 1; funext w
  cases w using Fin.lastCases with
  | last => simp [Subst.lift_last, Expr.wkFrom_var]
  | cast v =>
    rw [Subst.lift_castSucc, Subst.lift_castSucc, ← Expr.subst_wk, Expr.subst_wkFrom]
    have hcomp : (fun u : Var n => (Subst.wk u : Expr ζ ℓ (n + 1)).wkFrom n) =
        (fun u : Var n => (Subst.wk.comp (Subst.wk : Subst ζ ℓ (n + 1) (n + 2))) u) := by
      funext u; simp [Subst.comp, Subst.wk, Expr.wkFrom_var, u.isLt]
    rw [hcomp, ← Expr.subst_subst, Expr.subst_wk, Expr.subst_wk]

private theorem wk_lam {ζ : Sigs} {ℓ n : Nat} (a : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)) :
    (Expr.lam a b).wk = Expr.lam a.wk (b.wkFrom n) := by simp [Expr.wk, Expr.wkFrom]

private theorem wk_forallE {ζ : Sigs} {ℓ n : Nat} (a : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)) :
    (Expr.forallE a b).wk = Expr.forallE a.wk (b.wkFrom n) := by simp [Expr.wk, Expr.wkFrom]

/-- Binder-entry weakening for partial rigid assignments. -/
theorem RepR.wk_snoc {W : EvalWorld} {s : Kernel.nbe.Store} {n d : Nat}
    {Γ : Ctx W.ζ W.ps.length 0 n} {ρ : Nat → Option (Var n)}
    (D : Expr W.ζ W.ps.length n)
    {v : U32} {e : Expr W.ζ W.ps.length n}
    (hr : RepR W s Γ ρ v e) (hrig : ValRigidsBelow s d v) :
    RepR W s (Γ.snoc D) (extendRigid ρ d) v e.wk :=
  @RepR.rec W s n Γ ρ
    (fun h e _ =>
      (match h with
       | .Var lvl ty => lvl.val < d ∧ ValRigidsBelow s d ty
       | _ => True) → HeadRep W s (Γ.snoc D) (extendRigid ρ d) h e.wk)
    (fun v e _ => ValRigidsBelow s d v → RepR W s (Γ.snoc D) (extendRigid ρ d) v e.wk)
    (fun {lvl ty x} hρ _ ihty hrig => by
      have hρ' : extendRigid ρ d lvl.val = some x.castSucc := by
        unfold extendRigid
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hρ]; rfl
      have hty' : RepR W s (Γ.snoc D) (extendRigid ρ d) ty ((Γ.snoc D).get x.castSucc) := by
        simpa using ihty hrig.2
      have hvar : (Expr.var x : Expr W.ζ W.ps.length n).wk = .var x.castSucc := by
        simp [Expr.wk, Expr.wkFrom_var, x.isLt]
      rw [hvar]; exact .var hρ' hty')
    (fun hres hcoord hls hden _ => .const hres hcoord hls hden)
    (fun hs hu _ => .sort hs hu)
    (fun hs hh hsp hlen _ ihh ihargs hrig => by
      rw [applySpineExpr_wk]
      cases hh with
      | var _ _ =>
        cases hrig with
        | neuVar hs' hlt htyrig hsp' hargsrig =>
          cases Option.some.inj (hs.symm.trans hs')
          cases Option.some.inj (hsp.symm.trans hsp')
          refine .neutral hs (ihh ⟨hlt, htyrig⟩) hsp (by simp [hlen]) fun i hi => ?_
          simpa [List.getElem_map] using ihargs i hi (hargsrig _ (List.getElem_mem hi))
        | _ => simp [hs] at *
      | const _ _ _ _ =>
        cases hrig with
        | neuConst hs' hsp' hargsrig =>
          cases Option.some.inj (hs.symm.trans hs')
          cases Option.some.inj (hsp.symm.trans hsp')
          refine .neutral hs (ihh trivial) hsp (by simp [hlen]) fun i hi => ?_
          simpa [List.getElem_map] using ihargs i hi (hargsrig _ (List.getElem_mem hi))
        | _ => simp [hs] at *)
    (fun vals hs henv hsub hd hb hget _ ihrep hrig => by
      cases hrig with
      | lam hs' henvrig =>
        cases Option.some.inj (hs.symm.trans hs')
        cases henvrig with
        | mk hden' hall =>
          obtain ⟨_, _, hgetEq⟩ := henv.functional hden'; subst hgetEq
          rw [wk_lam, subst_wk_eq_subst, subst_lift_wkFrom]
          exact .lam vals hs henv hsub hd hb hget fun i hi hsup =>
            ihrep i hi hsup (hall i _ (hget i hi hsup))
      | _ => simp [hs] at *)
    (fun vals hs henv hsub hd hb hget _ ihrep hrig => by
      cases hrig with
      | pi hs' henvrig =>
        cases Option.some.inj (hs.symm.trans hs')
        cases henvrig with
        | mk hden' hall =>
          obtain ⟨_, _, hgetEq⟩ := henv.functional hden'; subst hgetEq
          rw [wk_forallE, subst_wk_eq_subst, subst_lift_wkFrom]
          exact .pi vals hs henv hsub hd hb hget fun i hi hsup =>
            ihrep i hi hsup (hall i _ (hget i hi hsup))
      | _ => simp [hs] at *)
    (fun {v dv env body ps₀ hnd₀ k sub get ls σ D₀ b₀ B₀} vals hs _ henv hsub hb hget _ hty ihdv ihrep hrig => by
      cases hrig with
      | lamType hs' hdvrig henvrig =>
        cases Option.some.inj (hs.symm.trans hs')
        cases henvrig with
        | mk hden' hall =>
          obtain ⟨_, _, hgetEq⟩ := henv.functional hden'; subst hgetEq
          have hty' : W.E[(Γ.snoc D).snoc D₀.wk] ⊢[W.K]
              ((b₀{ls}).subst σ.lift).wkFrom n : B₀.wkFrom n :=
            DefeqR.wkFrom Γ (.snoc #t[] D₀) D hty
          rw [subst_lift_wkFrom σ (b₀{ls})] at hty'
          rw [wk_forallE]
          exact .lamType vals hs (ihdv hdvrig) henv hsub hb hget
            (fun i hi hsup => ihrep i hi hsup (hall i _ (hget i hi hsup))) hty'
      | _ => simp [hs] at *)
    v e hr hrig

/-- Pure weakening of `RepR` into `Γ.snoc D` by shifting every rigid variable via `Fin.castSucc`
(requires no `ValRigidsBelow` hypothesis). -/
theorem RepR.wk_snoc_cast {W : EvalWorld} {s : Kernel.nbe.Store} {n : Nat}
    {Γ : Ctx W.ζ W.ps.length 0 n} {ρ : Nat → Option (Var n)}
    (D : Expr W.ζ W.ps.length n)
    {v : U32} {e : Expr W.ζ W.ps.length n}
    (hr : RepR W s Γ ρ v e) :
    RepR W s (Γ.snoc D) (fun l => (ρ l).map Fin.castSucc) v e.wk :=
  @RepR.rec W s n Γ ρ
    (fun h e _ => HeadRep W s (Γ.snoc D) (fun l => (ρ l).map Fin.castSucc) h e.wk)
    (fun v e _ => RepR W s (Γ.snoc D) (fun l => (ρ l).map Fin.castSucc) v e.wk)
    (fun {lvl ty x} hρ _ ihty => by
      have hvar : (Expr.var x : Expr W.ζ W.ps.length n).wk = .var x.castSucc := by
        simp [Expr.wk, Expr.wkFrom_var, x.isLt]
      rw [hvar]
      exact .var (by simp [hρ]) (by simpa using ihty))
    (fun hres hcoord hls hden => .const hres hcoord hls hden)
    (fun hs hu => .sort hs hu)
    (fun hs _ hsp hlen _ ihh ihargs => by
      rw [applySpineExpr_wk]
      exact .neutral hs ihh hsp (by simp [hlen]) fun i hi => by
        simpa [List.getElem_map] using ihargs i hi)
    (fun vals hs henv hsub hd hb hget _ ihrep => by
      rw [wk_lam, subst_wk_eq_subst, subst_lift_wkFrom]
      exact .lam vals hs henv hsub hd hb hget ihrep)
    (fun vals hs henv hsub hd hb hget _ ihrep => by
      rw [wk_forallE, subst_wk_eq_subst, subst_lift_wkFrom]
      exact .pi vals hs henv hsub hd hb hget ihrep)
    (fun {v dv env body ps₀ hnd₀ k sub get ls σ D₀ b₀ B₀} vals hs _ henv hsub hb hget _ hty ihdv ihrep => by
      have hty' : W.E[(Γ.snoc D).snoc D₀.wk] ⊢[W.K]
          ((b₀{ls}).subst σ.lift).wkFrom n : B₀.wkFrom n :=
        DefeqR.wkFrom Γ (.snoc #t[] D₀) D hty
      rw [subst_lift_wkFrom σ (b₀{ls})] at hty'
      rw [wk_forallE]
      exact .lamType vals hs ihdv henv hsub hb hget ihrep hty')
    v e hr

/-! ### 5. Lemma 3 (`RepR.coherent_slice`) and Shared Postcondition Lemmas -/

/-- Coherence of `RepR` for any `SliceStore` value under `StoreCore`: any two typed readings
of the same live handle `v` in one `(Γ, ρ)` are definitionally equal at `T₁`. -/
theorem RepR.coherent_slice {W : EvalWorld} {env : Kernel.env.Environment}
    {s : Kernel.nbe.Store}
    (hcore : StoreCore W s) (hslice : SliceStore W env s) :
    ∀ {m : Nat} {v : U32}, v.val < m →
    ∀ {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {ρ : Nat → Option (Var n)}
      {e₁ e₂ T₁ T₂ : Expr W.ζ W.ps.length n},
      CtxWFR W.E W.K Γ →
      RepR W s Γ ρ v e₁ → RepR W s Γ ρ v e₂ →
      (W.E[Γ] ⊢[W.K] e₁ : T₁) → (W.E[Γ] ⊢[W.K] e₂ : T₂) →
      (W.E[Γ] ⊢[W.K] e₁ ≡ e₂ : T₁) := by
  intro m
  induction m with
  | zero => intro v hv; omega
  | succ m ih =>
    intro v hv n Γ ρ e₁ e₂ T₁ T₂ hΓ hr₁ hr₂ ht₁ ht₂
    have hK := W.hK
    cases hr₁ with
    | sort hs₁ hu₁ =>
      cases hr₂ with
      | sort hs₂ hu₂ =>
        cases Option.some.inj (hs₁.symm.trans hs₂)
        have huEq := UnivDenotes.functional hu₁ hu₂
        subst huEq
        exact ht₁
      | _ => simp [hs₁] at *
    | @neutral _ h₁ sp₁ argVs₁ h₁' argEs₁ hs₁ hh₁ hsp₁ hlen₁ hargs₁ =>
      cases hr₂ with
      | @neutral _ h₂ sp₂ argVs₂ h₂' argEs₂ hs₂ hh₂ hsp₂ hlen₂ hargs₂ =>
        cases Option.some.inj (hs₁.symm.trans hs₂)
        cases Option.some.inj (hsp₁.symm.trans hsp₂)
        have hvlt := slotVal_lt hs₁
        have hsl := hslice.1 v.val hvlt
        unfold slotVal at hs₁
        rw [List.getElem?_eq_getElem hvlt] at hs₁
        simp only [Option.map_some, Option.some.injEq] at hs₁
        rw [hs₁] at hsl
        cases hh₁ with
        | var hρ₁ _ =>
          have hsp0 : sp₁ = 0#u32 := hsl
          subst hsp0
          cases hh₂ with
          | var hρ₂ _ =>
            cases Option.some.inj (hρ₁.symm.trans hρ₂)
            rw [spineArgs_zero hcore] at hsp₁
            cases Option.some.inj hsp₁
            cases argEs₁ with
            | nil => cases argEs₂ with | nil => exact ht₁ | cons _ _ => simp at hlen₂
            | cons _ _ => simp at hlen₁
        | const hres₁ hco₁ hls₁ hden₁ =>
          cases hh₂ with
          | const hres₂ hco₂ hls₂ hden₂ =>
            have hsp0 : sp₁ = 0#u32 := by
              cases ‹Kernel.nbe.Class› <;> simp only at hsl
              · exact hsl.1
            subst hsp0
            cases Option.some.inj (hres₁.symm.trans hres₂)
            cases Option.some.inj (hco₁.symm.trans hco₂)
            have hlsEq := hls₁.functional hls₂
            subst hlsEq
            cases Option.some.inj (hden₁.symm.trans hden₂)
            rw [spineArgs_zero hcore] at hsp₁
            cases Option.some.inj hsp₁
            cases argEs₁ with
            | nil => cases argEs₂ with | nil => exact ht₁ | cons _ _ => simp at hlen₂
            | cons _ _ => simp at hlen₁
      | _ => simp [hs₁] at *
    | @lamType _ dv envId body ps₁ hnd₁ k₁ sub₁ get₁ ls₁ σ₁ D₁ b₁ B₁ vals₁
        hs₁ hdv₁ henv₁ hsub₁ hb₁ hget₁ hrep₁ hty₁ =>
      cases hr₂ with
      | @lamType _ _ _ _ ps₂ hnd₂ k₂ sub₂ get₂ ls₂ σ₂ D₂ b₂ B₂ vals₂
          hs₂ hdv₂ henv₂ hsub₂ hb₂ hget₂ hrep₂ hty₂ =>
        cases Option.some.inj (hs₁.symm.trans hs₂)
        have hvlt := slotVal_lt hs₁
        have hsl := hslice.1 v.val hvlt
        have hacyc := hcore.acyclic.1 v.val hvlt
        unfold slotVal at hs₁
        rw [List.getElem?_eq_getElem hvlt] at hs₁
        simp only [Option.map_some, Option.some.injEq] at hs₁
        rw [hs₁] at hsl hacyc
        rcases hsl with ⟨hinfB, _, _, hrigB⟩
        obtain ⟨hdvLt, _, _⟩ := hacyc
        have hpfB := hinfB.projFree
        rw [hK] at hΓ ht₁ ht₂ hty₁ hty₂ ⊢
        obtain ⟨u₁, v₁, hD₁, hB₁, _⟩ := DefeqR.forallE_ty_inv ht₁
        obtain ⟨u₂, v₂, hD₂, hB₂, _⟩ := DefeqR.forallE_ty_inv ht₂
        have hDEq : W.E[Γ] ⊢ D₁ ≡ D₂ : .sort u₁ := by
          have := ih (by omega : dv.val < m) (by rw [hK]; exact hΓ) hdv₁ hdv₂
            (by rw [hK]; exact hD₁) (by rw [hK]; exact hD₂)
          rwa [hK] at this
        obtain ⟨hkEq, hsubEq, hgetEq⟩ := henv₁.functional henv₂
        subst hkEq; subst hsubEq; subst hgetEq
        obtain ⟨hpsEq, hlsEq⟩ := hsub₁.functional hsub₂
        subst hpsEq; cases hlsEq
        have hbEq := ExprDenotes.functional_projFree hpfB hb₁ hb₂
        subst hbEq
        have hσEq : ∀ i (hi : i < k₁ + 1), LooseIn W.nodes body i →
            σ₁.lift ⟨k₁ + 1 - 1 - i, by omega⟩ = σ₂.lift ⟨k₁ + 1 - 1 - i, by omega⟩ := by
          intro i hi hloose
          cases i with
          | zero =>
            have hlast : (⟨k₁ + 1 - 1 - 0, by omega⟩ : Var (k₁ + 1)) = Fin.last k₁ := Fin.ext (by simp)
            rw [hlast, Subst.lift_last, Subst.lift_last]
          | succ j =>
            have hcast : (⟨k₁ + 1 - 1 - (j + 1), by omega⟩ : Var (k₁ + 1)) =
                (⟨k₁ - 1 - j, by omega⟩ : Var k₁).castSucc := Fin.ext (by simp; omega)
            rw [hcast, Subst.lift_castSucc, Subst.lift_castSucc]
            have hjlt : j < k₁ := by omega
            have hgetJ := hget₁ j hjlt hloose
            have hgetJ₂ := hget₂ j hjlt hloose
            have hvalEq : vals₁ ⟨j, hjlt⟩ = vals₂ ⟨j, hjlt⟩ :=
              Option.some.inj (hgetJ.symm.trans hgetJ₂)
            obtain ⟨lvl, ty, hslot⟩ := hrigB k₁ sub₁ get₁ henv₁ (j + 1) (vals₁ ⟨j, hjlt⟩)
              (Nat.succ_ne_zero j) hloose (by simpa using hgetJ)
            have hr1 := hrep₁ j hjlt hloose
            have hr2 := hvalEq ▸ hrep₂ j hjlt hloose
            apply congrArg Expr.wk
            have hrigid_eq : ∀ {w : U32} {x₁ x₂ : Expr W.ζ W.ps.length n},
                slotVal s w = some (.Neutral (.Var lvl ty) 0#u32) →
                RepR W s Γ ρ w x₁ → RepR W s Γ ρ w x₂ → x₁ = x₂ := by
              intro w x₁ x₂ hslw h1 h2
              cases h1 with
              | @neutral _ _ _ _ _ argEs₁ hs1' hh1' hsp1' hlen1' _ =>
                cases Option.some.inj (hslw.symm.trans hs1')
                cases hh1' with
                | var hρ1' _ =>
                  cases h2 with
                  | @neutral _ _ _ _ _ argEs₂ hs2' hh2' hsp2' hlen2' _ =>
                    cases Option.some.inj (hslw.symm.trans hs2')
                    cases hh2' with
                    | var hρ2' _ =>
                      cases Option.some.inj (hρ1'.symm.trans hρ2')
                      rw [spineArgs_zero hcore] at hsp1' hsp2'
                      cases Option.some.inj hsp1'; cases Option.some.inj hsp2'
                      cases argEs₁ with
                      | nil =>
                        cases argEs₂ with
                        | nil => rfl
                        | cons _ _ => simp at hlen2'
                      | cons _ _ => simp at hlen1'
                  | _ => simp [hslw] at *
              | _ => simp [hslw] at *
            exact hrigid_eq hslot hr1 hr2
        have hbSubstEq := ExprDenotes.subst_eq_of_agree hpfB b₁ hb₁ ls₁ hσEq
        have hty₂' : W.E[Γ.snoc D₁] ⊢ (b₁{ls₁}).subst σ₁.lift : B₂ := by
          rw [hbSubstEq]
          exact DefeqR.snocConv hDEq.symm hty₂
        have hΓD₁ : W.E[Γ.snoc D₁] ⊢ ok := hΓ.snoc ⟨u₁, hD₁⟩
        have hBEqTy := Defeq.uniqTy W.hE hΓD₁ hty₁ hty₂'
        have ⟨_, hBEq⟩ := hBEqTy.sort_uniq W.hE hΓD₁
        have hBEq' : W.E[Γ.snoc D₁] ⊢ B₁ ≡ B₂ : .sort v₁ :=
          Defeq.retype W.hE hΓD₁ hBEq hB₁
        have hPiEq : W.E[Γ] ⊢ .forallE D₁ B₁ ≡ .forallE D₂ B₂ : .sort (.imax u₁ v₁) :=
          .forallEDF hDEq hBEq' (DefeqR.snocConv hDEq hBEq')
        exact Defeq.retype W.hE hΓ hPiEq ht₁
      | _ => simp [hs₁] at *
    | @pi _ dom envId body ps₁ hnd₁ k₁ sub₁ get₁ ls₁ σ₁ d₁ b₁ vals₁
        hs₁ henv₁ hsub₁ hd₁ hb₁ hget₁ hrep₁ =>
      cases hr₂ with
      | @pi _ _ _ _ ps₂ hnd₂ k₂ sub₂ get₂ ls₂ σ₂ d₂ b₂ vals₂
          hs₂ henv₂ hsub₂ hd₂ hb₂ hget₂ hrep₂ =>
        cases Option.some.inj (hs₁.symm.trans hs₂)
        have hvlt := slotVal_lt hs₁
        have hsl := hslice.1 v.val hvlt
        have hacyc := hcore.acyclic.1 v.val hvlt
        unfold slotVal at hs₁
        rw [List.getElem?_eq_getElem hvlt] at hs₁
        simp only [Option.map_some, Option.some.injEq] at hs₁
        rw [hs₁] at hsl hacyc
        rcases hsl with ⟨hevD, hevB, _, _, _, _⟩
        obtain ⟨_, hEnvLt⟩ := hacyc
        obtain ⟨hkEq, hsubEq, hgetEq⟩ := henv₁.functional henv₂
        subst hkEq; subst hsubEq; subst hgetEq
        obtain ⟨hpsEq, hlsEq⟩ := hsub₁.functional hsub₂
        subst hpsEq; cases hlsEq
        have hdEq := ExprDenotes.functional_projFree hevD.projFree hd₁ hd₂
        have hbEq := ExprDenotes.functional_projFree hevB.projFree hb₁ hb₂
        subst hdEq; subst hbEq
        have hEvalCoh : ∀ {e' : U32}, StepOneEvalExpr W env e' →
            ∀ {k' n' : Nat} {Γ' : Ctx W.ζ W.ps.length 0 n'} {ρ' : Nat → Option (Var n')}
              {r : Expr W.ζ ps₁.length k'}
              {τ₁ τ₂ : Subst W.ζ W.ps.length k' n'}
              {S₁ S₂ : Expr W.ζ W.ps.length n'},
              CtxWFR W.E W.K Γ' →
              ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₁ hnd₁ (varTele k') (fun _ => none) e' r →
              (∀ i (hi : i < k'), LooseIn W.nodes e' i →
                τ₁ ⟨k' - 1 - i, by omega⟩ = τ₂ ⟨k' - 1 - i, by omega⟩ ∨
                ∃ u : U32, u.val < m ∧
                  RepR W s Γ' ρ' u (τ₁ ⟨k' - 1 - i, by omega⟩) ∧
                  RepR W s Γ' ρ' u (τ₂ ⟨k' - 1 - i, by omega⟩)) →
              (W.E[Γ'] ⊢[W.K] (r{ls₁}).subst τ₁ : S₁) →
              (W.E[Γ'] ⊢[W.K] (r{ls₁}).subst τ₂ : S₂) →
              (W.E[Γ'] ⊢[W.K] (r{ls₁}).subst τ₁ ≡ (r{ls₁}).subst τ₂ : S₁) := by
          intro e' hev'
          induction hev' with
          | sort hn =>
            intro _ _ _ _ _ _ _ _ _ _ hr' _ hs1 _
            cases hr' with | sort _ _ => exact hs1 | _ => simp [hn] at *
          | constOpaque hn _ =>
            intro _ _ _ _ _ _ _ _ _ _ hr' _ hs1 _
            cases hr' with | const _ _ _ _ _ => simpa using hs1 | _ => simp [hn] at *
          | bound hn =>
            intro k' n' Γ' ρ' r τ₁ τ₂ S₁ S₂ hΓ' hr' hτ hs1 hs2
            cases hr' with
            | bound hlt hn' =>
              cases Option.some.inj (hn.symm.trans hn')
              dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at hs1 hs2 ⊢
              rcases hτ _ hlt (.bound hn) with heq | ⟨u, hum, hr1, hr2⟩
              · rw [← heq]; exact hs1
              · exact ih hum hΓ' hr1 hr2 hs1 hs2
            | _ => simp [hn] at *
          | @pi _ _ bNode hn _ _ hevB' ihd' ihb' =>
            intro k' n' Γ' ρ' r τ₁ τ₂ S₁ S₂ hΓ' hr' hτ hs1 hs2
            cases hr' with
            | @pi _ _ _ _ _ _ _ d' b' hn' hd' hb' =>
              cases Option.some.inj (hn.symm.trans hn')
              have hlf : liftFree (fun (_ : U32) => (none : Option (Var k'))) = fun _ => none := by
                funext _; rfl
              rw [hlf] at hb'
              have hb'_vt := ExprDenotes.retele_projFree hevB'.projFree (Ξ₂ := varTele (k' + 1)) hb'
              have h1 : ((Expr.forallE d' b'){ls₁}).subst τ₁ =
                  .forallE ((d'{ls₁}).subst τ₁) ((b'{ls₁}).subst τ₁.lift) := rfl
              have h2 : ((Expr.forallE d' b'){ls₁}).subst τ₂ =
                  .forallE ((d'{ls₁}).subst τ₂) ((b'{ls₁}).subst τ₂.lift) := rfl
              rw [h1] at hs1 ⊢; rw [h2] at hs2 ⊢
              rw [hK] at hΓ' hs1 hs2 ⊢
              obtain ⟨u₁, v₁, hD₁, hB₁, _⟩ := DefeqR.forallE_ty_inv hs1
              obtain ⟨u₂, v₂, hD₂, hB₂, _⟩ := DefeqR.forallE_ty_inv hs2
              have hDEq : W.E[Γ'] ⊢ (d'{ls₁}).subst τ₁ ≡ (d'{ls₁}).subst τ₂ : .sort u₁ := by
                have := ihd' (by rw [hK]; exact hΓ') hd'
                  (fun i hi hl => hτ i hi (.piDom hn hl))
                  (by rw [hK]; exact hD₁) (by rw [hK]; exact hD₂)
                rwa [hK] at this
              have hΓD₁ : W.E[Γ'.snoc ((d'{ls₁}).subst τ₁)] ⊢ ok := hΓ'.snoc ⟨u₁, hD₁⟩
              have hB₂' : W.E[Γ'.snoc ((d'{ls₁}).subst τ₁)] ⊢ (b'{ls₁}).subst τ₂.lift : .sort v₂ :=
                DefeqR.snocConv hDEq.symm hB₂
              have hBEq : W.E[Γ'.snoc ((d'{ls₁}).subst τ₁)] ⊢
                  (b'{ls₁}).subst τ₁.lift ≡ (b'{ls₁}).subst τ₂.lift : .sort v₁ := by
                have hτ' : ∀ i (hi : i < k' + 1), LooseIn W.nodes bNode i →
                    τ₁.lift ⟨k' + 1 - 1 - i, by omega⟩ = τ₂.lift ⟨k' + 1 - 1 - i, by omega⟩ ∨
                    ∃ u : U32, u.val < m ∧
                      RepR W s (Γ'.snoc ((d'{ls₁}).subst τ₁)) (fun l => (ρ' l).map Fin.castSucc) u
                        (τ₁.lift ⟨k' + 1 - 1 - i, by omega⟩) ∧
                      RepR W s (Γ'.snoc ((d'{ls₁}).subst τ₁)) (fun l => (ρ' l).map Fin.castSucc) u
                        (τ₂.lift ⟨k' + 1 - 1 - i, by omega⟩) := by
                  intro i hi hl
                  cases i with
                  | zero =>
                    left
                    have hlast : (⟨k' + 1 - 1 - 0, by omega⟩ : Var (k' + 1)) = Fin.last k' := Fin.ext (by simp)
                    rw [hlast, Subst.lift_last, Subst.lift_last]
                  | succ j =>
                    have hcast : (⟨k' + 1 - 1 - (j + 1), by omega⟩ : Var (k' + 1)) =
                        (⟨k' - 1 - j, by omega⟩ : Var k').castSucc := Fin.ext (by simp; omega)
                    rw [hcast, Subst.lift_castSucc, Subst.lift_castSucc]
                    rcases hτ j (by omega) (.piBody hn hl) with heq | ⟨u, hum, hr1, hr2⟩
                    · left; exact congrArg Expr.wk heq
                    · right
                      exact ⟨u, hum, hr1.wk_snoc_cast _, hr2.wk_snoc_cast _⟩
                have := ihb' (by rw [hK]; exact hΓD₁) hb'_vt hτ'
                  (by rw [hK]; exact hB₁) (by rw [hK]; exact hB₂')
                rwa [hK] at this
              exact Defeq.retype W.hE hΓ' (.forallEDF hDEq hBEq (DefeqR.snocConv hDEq hBEq)) hs1
            | _ => simp [hn] at *
        rw [hK] at hΓ ht₁ ht₂ ⊢
        obtain ⟨u₁, v₁, hD₁, hB₁, _⟩ := DefeqR.forallE_ty_inv ht₁
        obtain ⟨u₂, v₂, hD₂, hB₂, _⟩ := DefeqR.forallE_ty_inv ht₂
        have hDEq : W.E[Γ] ⊢ (d₁{ls₁}).subst σ₁ ≡ (d₁{ls₁}).subst σ₂ : .sort u₁ := by
          have := hEvalCoh hevD (by rw [hK]; exact hΓ) hd₁
            (fun i hi hl => by
              right
              have hgetI := hget₁ i hi (Or.inl hl)
              have hgetI₂ := hget₂ i hi (Or.inl hl)
              have hvalEq : vals₁ ⟨i, hi⟩ = vals₂ ⟨i, hi⟩ :=
                Option.some.inj (hgetI.symm.trans hgetI₂)
              have hult := hEnvLt k₁ sub₁ get₁ henv₁ i (vals₁ ⟨i, hi⟩) hgetI
              exact ⟨vals₁ ⟨i, hi⟩, by omega, hrep₁ i hi (Or.inl hl), hvalEq ▸ hrep₂ i hi (Or.inl hl)⟩)
            (by rw [hK]; exact hD₁) (by rw [hK]; exact hD₂)
          rwa [hK] at this
        have hΓD₁ : W.E[Γ.snoc ((d₁{ls₁}).subst σ₁)] ⊢ ok := hΓ.snoc ⟨u₁, hD₁⟩
        have hB₂' : W.E[Γ.snoc ((d₁{ls₁}).subst σ₁)] ⊢ (b₁{ls₁}).subst σ₂.lift : .sort v₂ :=
          DefeqR.snocConv hDEq.symm hB₂
        have hBEq : W.E[Γ.snoc ((d₁{ls₁}).subst σ₁)] ⊢
            (b₁{ls₁}).subst σ₁.lift ≡ (b₁{ls₁}).subst σ₂.lift : .sort v₁ := by
          have hσ' : ∀ i (hi : i < k₁ + 1), LooseIn W.nodes body i →
              σ₁.lift ⟨k₁ + 1 - 1 - i, by omega⟩ = σ₂.lift ⟨k₁ + 1 - 1 - i, by omega⟩ ∨
              ∃ u : U32, u.val < m ∧
                RepR W s (Γ.snoc ((d₁{ls₁}).subst σ₁)) (fun l => (ρ l).map Fin.castSucc) u
                  (σ₁.lift ⟨k₁ + 1 - 1 - i, by omega⟩) ∧
                RepR W s (Γ.snoc ((d₁{ls₁}).subst σ₁)) (fun l => (ρ l).map Fin.castSucc) u
                  (σ₂.lift ⟨k₁ + 1 - 1 - i, by omega⟩) := by
            intro i hi hl
            cases i with
            | zero =>
              left
              have hlast : (⟨k₁ + 1 - 1 - 0, by omega⟩ : Var (k₁ + 1)) = Fin.last k₁ := Fin.ext (by simp)
              rw [hlast, Subst.lift_last, Subst.lift_last]
            | succ j =>
              right
              have hcast : (⟨k₁ + 1 - 1 - (j + 1), by omega⟩ : Var (k₁ + 1)) =
                  (⟨k₁ - 1 - j, by omega⟩ : Var k₁).castSucc := Fin.ext (by simp; omega)
              rw [hcast, Subst.lift_castSucc, Subst.lift_castSucc]
              have hjlt : j < k₁ := by omega
              have hgetJ := hget₁ j hjlt (Or.inr hl)
              have hgetJ₂ := hget₂ j hjlt (Or.inr hl)
              have hvalEq : vals₁ ⟨j, hjlt⟩ = vals₂ ⟨j, hjlt⟩ :=
                Option.some.inj (hgetJ.symm.trans hgetJ₂)
              have hult := hEnvLt k₁ sub₁ get₁ henv₁ j (vals₁ ⟨j, hjlt⟩) hgetJ
              exact ⟨vals₁ ⟨j, hjlt⟩, by omega,
                (hrep₁ j hjlt (Or.inr hl)).wk_snoc_cast _,
                (hvalEq ▸ hrep₂ j hjlt (Or.inr hl)).wk_snoc_cast _⟩
          have := hEvalCoh hevB (by rw [hK]; exact hΓD₁) hb₁ hσ'
            (by rw [hK]; exact hB₁) (by rw [hK]; exact hB₂')
          rwa [hK] at this
        exact Defeq.retype W.hE hΓ (.forallEDF hDEq hBEq (DefeqR.snocConv hDEq hBEq)) ht₁
      | _ => simp [hs₁] at *
    | lam _ hs =>
      have hvlt := slotVal_lt hs; have hsl := hslice.1 v.val hvlt
      unfold slotVal at hs; rw [List.getElem?_eq_getElem hvlt] at hs
      simp only [Option.map_some, Option.some.injEq] at hs; rw [hs] at hsl; exact False.elim hsl

/-! ### 6. Uniform Postcondition Transport & `StrongConvPost` Algebraic Lemmas -/

theorem StrongConvPost.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {x y : U32} (h : StrongConvPost W s x y) : StrongConvPost W s' x y :=
  fun W' s'' hW hext' hcore => h W' s'' hW (hext.trans hext') hcore

theorem StrongConvPost.symm {W : EvalWorld} {s : Kernel.nbe.Store}
    {x y : U32} (h : StrongConvPost W s x y) : StrongConvPost W s y x := by
  intro W' s' hW hext hcore n Γ ρ e₂ e₁ T₂ T₁ hΓ hr₂ hr₁ ht₂ ht₁
  have heq := h W' s' hW hext hcore Γ ρ e₁ e₂ T₁ T₂ hΓ hr₁ hr₂ ht₁ ht₂
  have hK' := W'.hK
  rw [hK'] at hΓ heq ht₂ ⊢
  exact Defeq.retype W'.hE hΓ heq.symm ht₂

theorem StrongConvPost.refl_slice {W : EvalWorld} {env : Kernel.env.Environment}
    {s : Kernel.nbe.Store} (x : U32)
    (hSliceExt : ∀ W' s', WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
      SliceStore W' env s') :
    StrongConvPost W s x x := by
  intro W' s' hW hext hcore n Γ ρ e₁ e₂ T₁ T₂ hΓ hr₁ hr₂ ht₁ ht₂
  exact RepR.coherent_slice hcore (hSliceExt W' s' hW hext hcore) (Nat.lt_succ_self x.val)
    hΓ hr₁ hr₂ ht₁ ht₂

theorem EvalPost.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {env e v : U32} (h : EvalPost W s env e v) : EvalPost W s' env e v :=
  ⟨Nat.lt_of_lt_of_le h.1 hext.valsLen,
   fun s'' d hext' => h.2.1 s'' d (hext.trans hext'),
   fun W' s'' hW hext' hcore => h.2.2 W' s'' hW (hext.trans hext') hcore⟩

theorem WhnfPost.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {v w : U32} (h : WhnfPost W s v w) : WhnfPost W s' v w :=
  ⟨Nat.lt_of_lt_of_le h.1 hext.valsLen,
   fun s'' d hext' => h.2.1 s'' d (hext.trans hext'),
   fun W' s'' hW hext' hcore => h.2.2 W' s'' hW (hext.trans hext') hcore⟩

theorem DomainPost.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {v dv : U32} (h : DomainPost W s v dv) : DomainPost W s' v dv :=
  ⟨Nat.lt_of_lt_of_le h.1 hext.valsLen,
   fun s'' d hext' => h.2.1 s'' d (hext.trans hext'),
   fun W' s'' hW hext' hcore => h.2.2 W' s'' hW (hext.trans hext') hcore⟩

theorem InstPost.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {p a res : U32} (h : InstPost W s p a res) : InstPost W s' p a res :=
  ⟨Nat.lt_of_lt_of_le h.1 hext.valsLen,
   fun s'' d hext' => h.2.1 s'' d (hext.trans hext'),
   fun W' s'' hW hext' hcore => h.2.2 W' s'' hW (hext.trans hext') hcore⟩

theorem InferValPost.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {v vt : U32} (h : InferValPost W s v vt) : InferValPost W s' v vt :=
  ⟨Nat.lt_of_lt_of_le h.1 hext.valsLen,
   fun s'' d hext' => h.2.1 s'' d (hext.trans hext'),
   fun W' s'' hW hext' hcore => h.2.2 W' s'' hW (hext.trans hext') hcore⟩

theorem InferOnlyPost.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {env e vt : U32} (h : InferOnlyPost W s env e vt) : InferOnlyPost W s' env e vt :=
  ⟨Nat.lt_of_lt_of_le h.1 hext.valsLen,
   fun s'' d hext' => h.2.1 s'' d (hext.trans hext'),
   fun W' s'' hW hext' hcore => h.2.2 W' s'' hW (hext.trans hext') hcore⟩

theorem InferFullPost.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {env e vt : U32} (h : InferFullPost W s env e vt) : InferFullPost W s' env e vt :=
  ⟨Nat.lt_of_lt_of_le h.1 hext.valsLen,
   fun s'' d hext' => h.2.1 s'' d (hext.trans hext'),
   fun W' s'' hW hps hu hp hext' hcore => h.2.2 W' s'' hW hps hu hp (hext.trans hext') hcore⟩

theorem ConstTypePost.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {cname : U32} {lsIdx : Kernel.nbe.List} {vt : U32}
    (h : ConstTypePost W s cname lsIdx vt) : ConstTypePost W s' cname lsIdx vt :=
  ⟨Nat.lt_of_lt_of_le h.1 hext.valsLen,
   fun s'' hext' => h.2.1 s'' (hext.trans hext'),
   fun W' s'' hW hext' hcore => h.2.2 W' s'' hW (hext.trans hext') hcore⟩

theorem TypeLevelPost.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    (hlen : arenaLen s.u.levels ≤ arenaLen s'.u.levels)
    {ty l : U32} (h : TypeLevelPost W s ty l) : TypeLevelPost W s' ty l :=
  ⟨Nat.lt_of_lt_of_le h.1 hlen,
   fun W' s'' hW hext' hcore => h.2 W' s'' hW (hext.trans hext') hcore⟩

theorem PropTypePost.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hext : StoreExtends s s')
    {ty : U32} (h : PropTypePost W s ty) : PropTypePost W s' ty :=
  fun W' s'' hW hext' hcore => h W' s'' hW (hext.trans hext') hcore

/-! ### 7. Level Parameter Freedom (`MetaWF.monoSound`) and `ExprDenotes` World Transport -/

private theorem level_inst_max {ℓ ℓ' : Nat} (σ : Param ℓ → Level ℓ') (a b : Level ℓ) :
    (Level.max a b){σ} = Level.max (a{σ}) (b{σ}) := by
  rcases a; rcases b; rfl

/-- A `LevelNoParam` handle denotes a parameter-free `u₀ : Level 0` whose `u₀{Fin.elim0}`
is its denotation in any parameter list `ps'` and any extended level arena `l₂`. -/
theorem levelNoParam_factor {l₁ : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {l : U32} {u : Level ps.length}
    (hnp : LevelNoParam l₁ l) (hu : UnivDenotes l₁ ps hnd l u) :
    ∃ u₀ : Level 0, u = u₀{(Fin.elim0 : Param 0 → Level ps.length)} ∧
      ∀ (l₂ : Nat → Option Kernel.level_ast.Univ), (∀ i x, l₁ i = some x → l₂ i = some x) →
        ∀ (ps' : List U32) (hnd' : ps'.Nodup),
          UnivDenotes l₂ ps' hnd' l (u₀{(Fin.elim0 : Param 0 → Level ps'.length)}) := by
  induction hnp generalizing u with
  | zero hi =>
    have h0 : UnivDenotes l₁ ps hnd _ .zero := ⟨.zero, .zero hi, rfl⟩
    have hu0 := UnivDenotes.functional hu h0
    subst hu0
    exact ⟨.zero, rfl, fun l₂ hext ps' hnd' => ⟨.zero, .zero (hext _ _ hi), rfl⟩⟩
  | succ hi _ ih =>
    obtain ⟨r, hr, rfl⟩ := hu
    cases hr with
    | succ hi' ha =>
      cases Option.some.inj (hi.symm.trans hi')
      obtain ⟨a₀, haEq, haAll⟩ := ih ⟨_, ha, rfl⟩
      refine ⟨.succ a₀, ?_, fun l₂ hext ps' hnd' => ?_⟩
      · change Level.succ ⟦_⟧ = (Level.succ a₀){(Fin.elim0 : Param 0 → Level ps.length)}
        rw [Level.inst_succ, ← haEq]
      · obtain ⟨ra, hra, hrea⟩ := haAll l₂ hext ps' hnd'
        exact ⟨.succ ra, .succ (hext _ _ hi) hra, by
          change (Level.succ a₀){(Fin.elim0 : Param 0 → Level ps'.length)} = Level.succ ⟦ra⟧
          rw [Level.inst_succ, hrea]⟩
    | _ => simp [hi] at *
  | max hi _ _ ih₁ ih₂ =>
    obtain ⟨r, hr, rfl⟩ := hu
    cases hr with
    | max hi' ha hb =>
      cases Option.some.inj (hi.symm.trans hi')
      obtain ⟨a₀, haEq, haAll⟩ := ih₁ ⟨_, ha, rfl⟩
      obtain ⟨b₀, hbEq, hbAll⟩ := ih₂ ⟨_, hb, rfl⟩
      refine ⟨.max a₀ b₀, ?_, fun l₂ hext ps' hnd' => ?_⟩
      · change Level.max ⟦_⟧ ⟦_⟧ = (Level.max a₀ b₀){(Fin.elim0 : Param 0 → Level ps.length)}
        rw [level_inst_max, ← haEq, ← hbEq]
      · obtain ⟨ra, hra, hrea⟩ := haAll l₂ hext ps' hnd'
        obtain ⟨rb, hrb, hreb⟩ := hbAll l₂ hext ps' hnd'
        exact ⟨.max ra rb, .max (hext _ _ hi) hra hrb, by
          change (Level.max a₀ b₀){(Fin.elim0 : Param 0 → Level ps'.length)} = Level.max ⟦ra⟧ ⟦rb⟧
          rw [level_inst_max, hrea, hreb]⟩
    | _ => simp [hi] at *
  | imax hi _ _ ih₁ ih₂ =>
    obtain ⟨r, hr, rfl⟩ := hu
    cases hr with
    | imax hi' ha hb =>
      cases Option.some.inj (hi.symm.trans hi')
      obtain ⟨a₀, haEq, haAll⟩ := ih₁ ⟨_, ha, rfl⟩
      obtain ⟨b₀, hbEq, hbAll⟩ := ih₂ ⟨_, hb, rfl⟩
      refine ⟨.imax a₀ b₀, ?_, fun l₂ hext ps' hnd' => ?_⟩
      · change Level.imax ⟦_⟧ ⟦_⟧ = (Level.imax a₀ b₀){(Fin.elim0 : Param 0 → Level ps.length)}
        rw [Level.inst_imax, ← haEq, ← hbEq]
      · obtain ⟨ra, hra, hrea⟩ := haAll l₂ hext ps' hnd'
        obtain ⟨rb, hrb, hreb⟩ := hbAll l₂ hext ps' hnd'
        exact ⟨.imax ra rb, .imax (hext _ _ hi) hra hrb, by
          change (Level.imax a₀ b₀){(Fin.elim0 : Param 0 → Level ps'.length)} = Level.imax ⟦ra⟧ ⟦rb⟧
          rw [Level.inst_imax, hrea, hreb]⟩
    | _ => simp [hi] at *

/-- Transport of `denoteCoord` along `ext : W₁.E.as ⟶ W₂.E.as` for `.const` coordinates. -/
theorem denoteCoord_const_map {W₁ W₂ : EvalWorld} {ext : W₁.E.as ⟶ W₂.E.as}
    {kind : ConstKind} {nl ℓ : Nat} {η : Head W₁.ζ (.const kind nl)}
    {ls : List (Level ℓ)} {t : Expr W₁.ζ ℓ 0}
    (h : denoteCoord W₁.E W₁.B (.const kind nl η) ls = some t) :
    denoteCoord W₂.E W₂.B ((RoleCoord.const kind nl η).map ext.sigs) ls = some (t.map ext.sigs) := by
  simp only [denoteCoord, RoleCoord.map] at h ⊢
  cases hlf : listToFinFun ls nl with
  | none => simp [hlf] at h
  | some f =>
    simp only [hlf, Option.map_some, Option.some.injEq] at h ⊢
    rw [← h]; rfl

theorem ProjFree.mono_nodes {n₁ n₂ : Nat → Option Kernel.expr_ast.Node}
    (hExt : ∀ i nd, n₁ i = some nd → n₂ i = some nd) {e : U32}
    (h : ProjFree n₁ e) : ProjFree n₂ e := by
  induction h with
  | bound h => exact .bound (hExt _ _ h)
  | free h => exact .free (hExt _ _ h)
  | sort h => exact .sort (hExt _ _ h)
  | const h => exact .const (hExt _ _ h)
  | nat h => exact .nat (hExt _ _ h)
  | str h => exact .str (hExt _ _ h)
  | app h _ _ ih1 ih2 => exact .app (hExt _ _ h) ih1 ih2
  | lam h _ _ ih1 ih2 => exact .lam (hExt _ _ h) ih1 ih2
  | pi h _ _ ih1 ih2 => exact .pi (hExt _ _ h) ih1 ih2
  | letE h _ _ _ ih1 ih2 ih3 => exact .letE (hExt _ _ h) ih1 ih2 ih3

/-- Transport of `ExprDenotes` along `EnvCompat W₁ W₂ ext` + monotone arenas for any
`ProjFree` expression without Nat/Str literals when `W₁.B` has `.const` coordinates. -/
theorem ExprDenotes.mono_world_const {W₁ W₂ : EvalWorld} {ext : W₁.E.as ⟶ W₂.E.as}
    (hEnv : EnvCompat W₁ W₂ ext)
    (hNodes : ∀ i nd, W₁.nodes i = some nd → W₂.nodes i = some nd)
    (hSrc : ∀ i lv, W₁.srcLevels i = some lv → W₂.srcLevels i = some lv)
    (hConstCoords : ∀ o rc, W₁.B.coord o = some rc → ∃ k nl η, rc = .const k nl η)
    {ps : List U32} {hnd : ps.Nodup} {e : U32} (hpf : ProjFree W₁.nodes e)
    {k : Nat} {φ : U32 → Option (Var k)} {r : Expr W₁.ζ ps.length k}
    (h : ExprDenotes W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels ps hnd (varTele k) φ e r)
    (hNoNatStr : ∀ i, (∃ m, W₁.nodes i = some (.Nat m)) ∨ (∃ s, W₁.nodes i = some (.Str s)) → False) :
    ExprDenotes W₂.E W₂.K W₂.B W₂.nodes W₂.srcLevels ps hnd (varTele k) φ e (r.map ext.sigs) := by
  induction hpf generalizing k φ r with
  | bound hn =>
    cases h with
    | bound hlt hn' => cases Option.some.inj (hn.symm.trans hn'); exact .bound hlt (hNodes _ _ hn)
    | _ => simp [hn] at *
  | free hn =>
    cases h with
    | free hn' hφ => cases Option.some.inj (hn.symm.trans hn'); exact .free (hNodes _ _ hn) hφ
    | _ => simp [hn] at *
  | sort hn =>
    cases h with
    | sort hn' hu =>
      cases Option.some.inj (hn.symm.trans hn')
      exact .sort (hNodes _ _ hn) (univDenotes_mono_fn hSrc hu)
    | _ => simp [hn] at *
  | const hn =>
    cases h with
    | const hn' hres hco hls hden =>
      cases Option.some.inj (hn.symm.trans hn')
      obtain ⟨ck, nl, η, rfl⟩ := hConstCoords _ _ hco
      have hd := denoteCoord_const_map (ext := ext) hden
      rw [Expr.map_wkClosed]
      exact .const (hNodes _ _ hn) (hEnv.resolveExt _ _ hres) (hEnv.coordExt _ _ hco)
        (hls.imp fun _ _ hu => univDenotes_mono_fn hSrc hu) hd
    | _ => simp [hn] at *
  | nat hn => exact False.elim (hNoNatStr _ (Or.inl ⟨_, hn⟩))
  | str hn => exact False.elim (hNoNatStr _ (Or.inr ⟨_, hn⟩))
  | app hn _ _ ihf iha =>
    cases h with
    | app hn' hf ha =>
      cases Option.some.inj (hn.symm.trans hn')
      exact .app (hNodes _ _ hn) (ihf hf) (iha ha)
    | _ => simp [hn] at *
  | lam hn _ hpfb ihd ihb =>
    cases h with
    | @lam _ _ _ _ _ _ _ d' _ hn' hd hb =>
      cases Option.some.inj (hn.symm.trans hn')
      have hb_vt := ExprDenotes.retele_projFree hpfb (Ξ₂ := varTele (k + 1)) hb
      exact .lam (hNodes _ _ hn) (ihd hd)
        (ExprDenotes.retele_projFree (hpfb.mono_nodes hNodes)
          (Ξ₂ := (varTele k).snocVar (d'.map ext.sigs)) (ihb hb_vt))
    | _ => simp [hn] at *
  | pi hn _ hpfb ihd ihb =>
    cases h with
    | @pi _ _ _ _ _ _ _ d' _ hn' hd hb =>
      cases Option.some.inj (hn.symm.trans hn')
      have hb_vt := ExprDenotes.retele_projFree hpfb (Ξ₂ := varTele (k + 1)) hb
      exact .pi (hNodes _ _ hn) (ihd hd)
        (ExprDenotes.retele_projFree (hpfb.mono_nodes hNodes)
          (Ξ₂ := (varTele k).snocVar (d'.map ext.sigs)) (ihb hb_vt))
    | _ => simp [hn] at *
  | letE hn _ _ hpfb iht ihv ihb =>
    cases h with
    | @letE _ _ _ _ _ _ _ _ t' v' _ hn' ht hv hb =>
      cases Option.some.inj (hn.symm.trans hn')
      have hb_vt := ExprDenotes.retele_projFree hpfb (Ξ₂ := varTele (k + 1)) hb
      exact .letE (hNodes _ _ hn) (iht ht) (ihv hv)
        (ExprDenotes.retele_projFree (hpfb.mono_nodes hNodes)
          (Ξ₂ := (varTele k).snocLet (t'.map ext.sigs) (v'.map ext.sigs)) (ihb hb_vt))
    | _ => simp [hn] at *

/-- Transport of `ExprDenotes` along `EnvCompat W₁ W₂ ext` + monotone arenas for any
`StepOneEvalExpr` when `W₁.B` has `.const` coordinates. -/
theorem ExprDenotes.mono_world_eval {W₁ W₂ : EvalWorld} {ext : W₁.E.as ⟶ W₂.E.as}
    {env : Kernel.env.Environment}
    (hEnv : EnvCompat W₁ W₂ ext)
    (hNodes : ∀ i nd, W₁.nodes i = some nd → W₂.nodes i = some nd)
    (hSrc : ∀ i lv, W₁.srcLevels i = some lv → W₂.srcLevels i = some lv)
    (hConstCoords : ∀ o rc, W₁.B.coord o = some rc → ∃ k nl η, rc = .const k nl η)
    {ps : List U32} {hnd : ps.Nodup} {e : U32} (hev : StepOneEvalExpr W₁ env e)
    {k : Nat} {φ : U32 → Option (Var k)} {r : Expr W₁.ζ ps.length k}
    (h : ExprDenotes W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels ps hnd (varTele k) φ e r) :
    ExprDenotes W₂.E W₂.K W₂.B W₂.nodes W₂.srcLevels ps hnd (varTele k) φ e (r.map ext.sigs) := by
  induction hev generalizing k φ r with
  | sort hn =>
    cases h with
    | sort hn' hu =>
      cases Option.some.inj (hn.symm.trans hn')
      exact .sort (hNodes _ _ hn) (univDenotes_mono_fn hSrc hu)
    | _ => simp [hn] at *
  | bound hn =>
    cases h with
    | bound hlt hn' =>
      cases Option.some.inj (hn.symm.trans hn')
      exact .bound hlt (hNodes _ _ hn)
    | _ => simp [hn] at *
  | constOpaque hn _ =>
    cases h with
    | const hn' hres hco hls hden =>
      cases Option.some.inj (hn.symm.trans hn')
      obtain ⟨ck, nl, η, rfl⟩ := hConstCoords _ _ hco
      have hd := denoteCoord_const_map (ext := ext) hden
      rw [Expr.map_wkClosed]
      exact .const (hNodes _ _ hn) (hEnv.resolveExt _ _ hres) (hEnv.coordExt _ _ hco)
        (hls.imp fun _ _ hu => univDenotes_mono_fn hSrc hu) hd
    | _ => simp [hn] at *
  | pi hn _ _ hevB ihd ihb =>
    cases h with
    | @pi _ _ _ _ _ _ _ d' _ hn' hd hb =>
      cases Option.some.inj (hn.symm.trans hn')
      have hb_vt := ExprDenotes.retele_projFree hevB.projFree (Ξ₂ := varTele (k + 1)) hb
      exact .pi (hNodes _ _ hn) (ihd hd)
        (ExprDenotes.retele_projFree (hevB.projFree.mono_nodes hNodes)
          (Ξ₂ := (varTele k).snocVar (d'.map ext.sigs)) (ihb hb_vt))
    | _ => simp [hn] at *

end Probe
