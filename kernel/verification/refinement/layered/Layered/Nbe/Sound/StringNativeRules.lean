import Layered.Nbe.Sound.ConvAndCongRules

/-!
# Soundness Preservation Proofs: Strings, Byte Arrays, Numerals, Native Ops & Simple Steps

Proves `SoundnessMotive` preservation for:
1. `sound_stepSucc` (`Derives.stepSucc`)
2. `sound_strProjBytes` (`Derives.strProjBytes`)
3. `sound_byteListNil` (`Derives.byteListNil`)
4. `sound_byteListCons` (`Derives.byteListCons`)
5. `sound_byteArrayData` (`Derives.byteArrayData`)
6. `sound_byteArrayProj` (`Derives.byteArrayProj`)
7. `sound_asNatLit`, `sound_asNatZero`, `sound_asNatSucc`
8. `sound_stepLocal`, `sound_stepProj`
9. `sound_stepNative`, `sound_stepByteSize`, `sound_stepByteGet`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   litU8List litB StageOwnerOK splitFields ExprDenotes UnivDenotes fixedSpellings)
open Leap.SessionTheory (canonicalProjTerm_typing_inv)

namespace Layered.Nbe.Sound

/-! ### Small Helpers -/

private theorem listToFinFun_len {α : Type} {xs : List α} {k : Nat} {f : Fin k → α}
    (h : Leap.EndStatement.listToFinFun xs k = some f) : xs.length = k := by
  unfold Leap.EndStatement.listToFinFun at h
  split at h
  · assumption
  · cases h

private theorem listToFinFun_nil_some {α : Type} {k : Nat} (hk : k = 0) :
    ∃ f : Fin k → α, Leap.EndStatement.listToFinFun List.nil k = some f := by
  subst hk
  exact ⟨fun i => i.elim0, by
    simp only [Leap.EndStatement.listToFinFun, List.length_nil, ↓reduceDIte, Option.some.injEq]
    funext i; exact i.elim0⟩

/-- If `denoteCoord E B rc ls = some t` and `denoteCoord E B rc List.nil = some t₀`, then
`ls = List.nil` (because `denoteCoord` checks exact universe-level arity). -/
theorem denoteCoord_eq_nil_of_nil {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ₁ ℓ₂ : Nat}
    {rc : RoleCoord (ζ := ζ)} {ls : List (Level ℓ₁)} {t : Expr ζ ℓ₁ 0} {t₀ : Expr ζ ℓ₂ 0}
    (h1 : denoteCoord E B rc ls = some t)
    (h0 : denoteCoord E B rc List.nil = some t₀) :
    ls = List.nil := by
  cases rc with
  | const kind nl η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h1 h0
    obtain ⟨_, h1', _⟩ := h1; obtain ⟨_, h0', _⟩ := h0
    have hl1 := listToFinFun_len h1'; have hl0 := listToFinFun_len h0'
    simp at hl0; exact List.eq_nil_of_length_eq_zero (by omega)
  | ind η s =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h1 h0
    obtain ⟨_, h1', _⟩ := h1; obtain ⟨_, h0', _⟩ := h0
    have hl1 := listToFinFun_len h1'; have hl0 := listToFinFun_len h0'
    simp at hl0; exact List.eq_nil_of_length_eq_zero (by omega)
  | ctor η s c =>
    simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff] at h1 h0
    obtain ⟨dec1, _, _, hf1', _⟩ := h1
    obtain ⟨dec0, _, _, hf0', _⟩ := h0
    have hl1 := listToFinFun_len hf1'; have hl0 := listToFinFun_len hf0'
    simp at hl0; exact List.eq_nil_of_length_eq_zero (by omega)
  | recr η s =>
    simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff] at h1 h0
    obtain ⟨dec1, hdec1, hf1⟩ := h1
    obtain ⟨dec0, hdec0, hf0⟩ := h0
    rw [hdec1] at hdec0; cases hdec0
    cases hop : dec1.onlyProp with
    | false => simp [hop] at hf0
    | true =>
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff] at hf1 hf0
      obtain ⟨_, hf1', _⟩ := hf1; obtain ⟨_, hf0', _⟩ := hf0
      have hl1 := listToFinFun_len hf1'; have hl0 := listToFinFun_len hf0'
      simp at hl0; exact List.eq_nil_of_length_eq_zero (by omega)
  | quotTy η | quotMk η | quotLift η | quotInd η =>
    simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h0

/-- If `denoteCoord E B rc List.nil = some t` at level `ℓ`, then `denoteCoord E B rc List.nil`
also succeeds at level `0` with some `t₀` such that `t = t₀{fun i => i.elim0}`. -/
theorem denoteCoord_nil_at_zero {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ : Nat}
    {rc : RoleCoord (ζ := ζ)} {t : Expr ζ ℓ 0}
    (h : denoteCoord E B rc List.nil = some t) :
    ∃ t₀ : Expr ζ 0 0,
      denoteCoord E B rc List.nil = some t₀ ∧
      t = t₀{(fun i : Param 0 => i.elim0 : Param 0 → Level ℓ)} := by
  let ls0 : Param 0 → Level ℓ := fun i => i.elim0
  suffices hex : ∃ t₀ : Expr ζ 0 0, denoteCoord E B rc List.nil = some t₀ by
    obtain ⟨t₀, ht₀⟩ := hex
    have hinst := denoteCoord_instL ls0 ht₀
    simp only [List.map_nil] at hinst
    rw [h] at hinst
    exact ⟨t₀, ht₀, Option.some.inj hinst⟩
  cases rc with
  | const kind nl η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h ⊢
    obtain ⟨_, h', _⟩ := h
    have hl := listToFinFun_len h'; simp at hl
    obtain ⟨f0, hf0⟩ := listToFinFun_nil_some (α := Level 0) hl
    exact ⟨.const η f0, f0, hf0, rfl⟩
  | ind η s =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h ⊢
    obtain ⟨_, h', _⟩ := h
    have hl := listToFinFun_len h'; simp at hl
    obtain ⟨f0, hf0⟩ := listToFinFun_nil_some (α := Level 0) hl
    exact ⟨(Metalean.Checker.Value.indHeadSpec E η s f0).term, f0, hf0, rfl⟩
  | ctor η s c =>
    simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨dec, hdec, _, hf', _⟩ := h
    have hl := listToFinFun_len hf'; simp at hl
    obtain ⟨f0, hf0⟩ := listToFinFun_nil_some (α := Level 0) hl
    exact ⟨_, dec, hdec, f0, hf0, rfl⟩
  | recr η s =>
    simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨dec, hdec, hf⟩ := h
    cases hop : dec.onlyProp with
    | false => simp [hop] at hf
    | true =>
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff] at hf
      obtain ⟨_, hf', _⟩ := hf
      have hl := listToFinFun_len hf'; simp at hl
      obtain ⟨f0, hf0⟩ := listToFinFun_nil_some (α := Level 0) hl
      exact ⟨_, dec, hdec, by simp [hop, Option.bind_eq_some_iff]; exact ⟨f0, hf0, rfl⟩⟩
  | quotTy η | quotMk η | quotLift η | quotInd η =>
    simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h

/-- Lift `litC E B sp List.nil = some t` down to universe depth `0`. -/
theorem litC_nil_at_zero {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ : Nat} {sp : Lean.Name} {t : Expr ζ ℓ 0}
    (h : litC E B sp List.nil = some t) :
    ∃ t₀ : Expr ζ 0 0,
      litC E B sp List.nil = some t₀ ∧
      t = t₀{(fun i : Param 0 => i.elim0 : Param 0 → Level ℓ)} := by
  unfold litC at h ⊢
  cases hsup : B.support sp with
  | none => simp [hsup] at h
  | some occ =>
    simp only [hsup, Bind.bind, Option.bind] at h ⊢
    cases hco : B.coord occ with
    | none => simp [hco] at h
    | some rc =>
      simp only [hco] at h ⊢
      exact denoteCoord_nil_at_zero h

private theorem fixed_mem_list_nil : `List.nil ∈ fixedSpellings := by decide
private theorem fixed_mem_list_cons : `List.cons ∈ fixedSpellings := by decide
private theorem fixed_mem_uint8 : `UInt8 ∈ fixedSpellings := by decide
private theorem fixed_mem_uint8_of_nat : `UInt8.ofNat ∈ fixedSpellings := by decide
private theorem fixed_mem_array_mk : `Array.mk ∈ fixedSpellings := by decide
private theorem fixed_mem_byte_array_mk : `ByteArray.mk ∈ fixedSpellings := by decide
private theorem fixed_mem_nat_zero : `Nat.zero ∈ fixedSpellings := by decide
private theorem fixed_mem_nat_succ : `Nat.succ ∈ fixedSpellings := by decide

/-- From `W.Known slot n`, `slot = g.resolve sp`, and `L.B.support sp = some occ`, deduce
`L.B.resolve n = some occ`. -/
private theorem resolve_of_support {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {sp : Lean.Name} (hsp : sp ∈ fixedSpellings)
    {slot : Option Std.U32} {n : Std.U32} {occ : Occurrence}
    (hkm : slot = g.resolve sp) (hslot : slot = some n) (hsup : L.B.support sp = some occ) :
    L.B.resolve n = some occ := by
  have hg : g.resolve sp = some n := hkm.symm.trans hslot
  have hagree := hL.spellingsAgree sp hsp
  rw [hg] at hagree
  dsimp only at hagree
  cases hd : W.decl n with
  | none => rw [hd] at hagree; rw [hsup] at hagree; cases hagree
  | some d =>
    rw [hd] at hagree
    by_cases hs : d.unsafe_ = false ∧ d.partial_ = false
    · simp only [hs, and_self, ↓reduceIte] at hagree
      obtain ⟨occ', hres', hsup'⟩ := hagree
      rw [hsup] at hsup'; cases hsup'; exact hres'
    · simp only [hs, ↓reduceIte] at hagree; rw [hsup] at hagree; cases hagree

theorem applyArgs_head_typed {ζ : Sigs} {E : Env ζ}
    {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {h : Expr ζ ℓ n} {args : List (Expr ζ ℓ n)} {T : Expr ζ ℓ n}
    (ht : E[Γ] ⊢ applyArgs h args : T) :
    ∃ Th, E[Γ] ⊢ h : Th := by
  induction args generalizing h T with
  | nil => exact ⟨T, ht⟩
  | cons a rest ih =>
    obtain ⟨T1, h1⟩ := ih ht
    obtain ⟨D, B, hf, _, _⟩ := Defeq.app_inv h1
    exact ⟨.forallE D B, hf⟩

theorem repC_below_zero_any_rigid {W : World} {L : LogicalWorld}
    {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    {ρ₁ ρ₂ : VarMap L.ζ L.ps.length m} (hloc : ρ₁.loc = ρ₂.loc)
    {v : CVal} {e : Expr L.ζ L.ps.length m}
    (hb : v.Below 0) (hr : RepC W L Γ ρ₁ v e) :
    RepC W L Γ ρ₂ v e :=
  repC_frame L 0 Γ ρ₁ ρ₂ v e hb hloc (fun _ h => by omega) hr

private theorem repC_neutral_nil {W : World} {L : LogicalWorld} {m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {h : CHead} {h' : Expr L.ζ L.ps.length m}
    (hh : CHeadRep W L Γ ρ h h') :
    RepC W L Γ ρ (.neutral h List.nil) h' := by
  simpa [applyArgs] using
    RepC.neutral (args := List.nil) (args' := List.nil) hh rfl (fun _ hi => by cases hi)

private theorem repC_neutral_one {W : World} {L : LogicalWorld} {m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {h : CHead} {a : CVal} {h' a' : Expr L.ζ L.ps.length m}
    (hh : CHeadRep W L Γ ρ h h') (ha : RepC W L Γ ρ a a') :
    RepC W L Γ ρ (.neutral h (a :: List.nil)) (.app h' a') := by
  simpa [applyArgs] using
    RepC.neutral (args := a :: List.nil) (args' := a' :: List.nil) hh rfl (fun j hj => by
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; exact ha)

private theorem repC_neutral_two {W : World} {L : LogicalWorld} {m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {h : CHead} {a b : CVal} {h' a' b' : Expr L.ζ L.ps.length m}
    (hh : CHeadRep W L Γ ρ h h')
    (ha : RepC W L Γ ρ a a') (hb : RepC W L Γ ρ b b') :
    RepC W L Γ ρ (.neutral h (a :: b :: List.nil)) (.app (.app h' a') b') := by
  simpa [applyArgs] using
    RepC.neutral (args := a :: b :: List.nil) (args' := a' :: b' :: List.nil) hh rfl
      (fun j hj => by
        match j with
        | 0 => exact ha
        | 1 => exact hb)

private theorem repC_neutral_three {W : World} {L : LogicalWorld} {m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {h : CHead} {a b c : CVal} {h' a' b' c' : Expr L.ζ L.ps.length m}
    (hh : CHeadRep W L Γ ρ h h')
    (ha : RepC W L Γ ρ a a') (hb : RepC W L Γ ρ b b') (hc : RepC W L Γ ρ c c') :
    RepC W L Γ ρ (.neutral h (a :: b :: c :: List.nil)) (.app (.app (.app h' a') b') c') := by
  simpa [applyArgs] using
    RepC.neutral (args := a :: b :: c :: List.nil) (args' := a' :: b' :: c' :: List.nil) hh rfl
      (fun j hj => by
        match j with
        | 0 => exact ha
        | 1 => exact hb
        | 2 => exact hc)

/-! ### 1. `stepSucc` -/

theorem sound_stepSucc {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {s : Std.U32} {us : List Lvl} {c : nbe.Class} {a : CVal} {k : Nat}
    (hsucc : W.known.nat_succ = some s)
    (ihA : SoundnessMotiveP BInv W g Δ (.asNat a k)) :
    SoundnessMotiveP BInv W g Δ
      (.step (.neutral (.const s us c) (a :: List.nil)) (.nat (k + 1))) := by
  refine ⟨(fun _ hc => by cases hc), ?_⟩
  intro L hL dep m Γ ρ e' hΓ hρ hloc heB heRep hty
  cases heB with
  | neutral _ haB =>
    have haB0 : a.Below dep := haB a List.mem_cons_self
    cases heRep with
    | @neutral _ _ h' args' hhRep hlen hargsRep =>
      cases args' with
      | nil => simp at hlen
      | cons a' rest' =>
        cases rest' with
        | cons _ _ => simp at hlen
        | nil =>
          cases hhRep with
          | @const _ _ _ occ rc _ t_s hres hco _ hden =>
            have haRep : RepC W L Γ ρ a a' := hargsRep 0 (by simp)
            obtain ⟨T₀, hT₀⟩ := hty
            simp only [applyArgs] at hT₀
            obtain ⟨D, B, hfTy, haTy, _⟩ := Defeq.app_inv hT₀
            have hLA : WorldAgreesP BInv W g (Form.inputNames W Δ (.asNat a k)) L :=
              hL.of_sub (fun x hx => by
                rcases hx with hx | hx
                · exact .inl hx
                · exact .inr (.neuSpine List.mem_cons_self hx))
            obtain ⟨na', haLit, haEq⟩ := ihA L hLA dep Γ ρ a' hΓ hρ hloc haB0 haRep ⟨D, haTy⟩
            obtain ⟨d', hd', hdsafe⟩ := hL.resolveSafe s occ hres
            obtain ⟨occ', hres', hsup⟩ :=
              resolve_known_safe hL.toWorldAgreesC fixed_mem_nat_succ hL.knownMatch.nat_succ hsucc hd' hdsafe
            rw [hres] at hres'; cases hres'
            have hg : g.resolve `Nat.succ = some s := hL.knownMatch.nat_succ.symm.trans hsucc
            obtain ⟨s₀, hs₀⟩ := hL.reservedBuiltins.2.2.1 s d' hg hd' hdsafe
            let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
            have hsL : litC L.E L.B (ℓ := L.ps.length) `Nat.succ List.nil = some (s₀{ls0}) := by
              simpa using litC_instL ls0 hs₀
            have hden0 : denoteCoord L.E L.B rc List.nil = some (s₀{ls0}) := by
              simpa [litC, hsup, hco] using hsL
            have hlsNil : _ = List.nil := denoteCoord_eq_nil_of_nil hden hden0
            subst hlsNil
            rw [hden] at hden0
            have htEq : t_s = s₀{ls0} := Option.some.inj hden0
            have hlitSucc : litN L.E L.B (k + 1) = some (.app t_s na') := by
              unfold litN
              simp only [hsL, ← htEq, haLit, Bind.bind, Option.bind, Pure.pure]
            have hAppEq := Defeq.app_typed_congr hfTy (haEq D haTy)
            refine ⟨.nat, .app t_s.wkClosed na'.wkClosed, ?_, fun T hT => ?_⟩
            · simpa [Expr.wkClosed] using
                (RepC.nat (W := W) (L := L) (Γ := Γ) (ρ := ρ) hlitSucc)
            · exact Defeq.retype L.hE hΓ hAppEq hT

/-! ### 2. `strProjBytes`, `byteListNil`, `byteListCons`, `byteArrayData`, `byteArrayProj` -/

theorem sound_strProjBytes {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {e n ol : Std.U32} {s : String}
    (hnd : W.node e = some (.Str s))
    (hstr : W.known.string = some n)
    (hsch : W.StringTypeSchema e)
    (hol : W.known.string_of_list = some ol)
    (hauth : W.authorized ol) :
    SoundnessMotiveP BInv W g Δ (.project (.str e) n 0 (.byteArray s.toUTF8.data.toList)) := by
  refine ⟨(fun _ hx => by cases hx), ?_⟩
  intro L hL dep m Γ ρ hΓ _ _ _
  refine ⟨fun _ _ _ => .byteArray, fun p' hhRep _ => ?_⟩
  cases hhRep with
  | @proj ι η _ _ _ s' occ sSort c hi ls v ps_raw fieldIdx dec
      hres hco hdec hc hlt hfi hsRep _ _ hgp _ =>
    cases hsRep with
    | @str _ s₁ t_s hnd' hlitS =>
      rw [hnd] at hnd'; cases hnd'
      have hsch' := hsch
      obtain ⟨_, _, nStr, nCtor, _, _, _, _, _, _, dStr, dCtor, _, _, _,
        hnStr, hdStr, _, hStrStruct, _, _, _, _, _, _, _, _, _, _, _, _,
        hStrTyOne, _, _, _, _⟩ := hsch'
      rw [hstr] at hnStr; cases hnStr
      obtain ⟨⟨ctors, all, res, idx, isImp, isK, hasLarge, hStrKind, _⟩, _, _, _, _, _, _⟩ := hStrStruct
      obtain ⟨rc', _, _, _, hco', _, _, _, _, _, hIndInfo, _, _, _⟩ :=
        hL.declSound n dStr occ hdStr hres
      rw [hco] at hco'; cases hco'
      obtain ⟨ι', η', sSort', dec', hrcEq, _, hnpEq, _, _, _, _, _, _, _, _, _, hEqLv, _, _⟩ :=
        hIndInfo _ _ _ _ _ _ _ _ _ _ _ _ _ hStrKind
      cases hrcEq
      have hlevels : ι.nlevels = 0 := by
        have hps : dStr.params = [] := hStrTyOne.1
        rw [hps] at hEqLv; exact hEqLv
      have hparams : ι.nparams = 0 := hnpEq.symm
      obtain ⟨s0, b0, T0, v0, hlitS0, hlitB0, hgp0, heq0⟩ :=
        hL.strProjSound e s n ol occ η sSort c hi dec hlevels hparams hlt
          hnd hstr ‹W.StringTypeSchema e› hol hauth hres hco hdec hc
      let lsLift : Param 0 → Level L.ps.length := Fin.elim0
      have hlitS' : litS L.E L.B (ℓ := L.ps.length) s = some (s0{lsLift}) := litS_instL lsLift hlitS0
      rw [hlitS] at hlitS'
      have ht_s_eq : t_s = s0{lsLift} := Option.some.inj hlitS'
      have hlitB' : litB L.E L.B (ℓ := L.ps.length) s.toUTF8.data.toList = some (b0{lsLift}) :=
        litB_instL lsLift hlitB0
      have hlsFunEq : (fun i : Fin ι.nlevels => (Fin.elim0 (i.cast hlevels) : Level 0){lsLift}) = ls := by
        funext i; exact Fin.elim0 (i.cast hlevels)
      have hpsFunEq : (fun i : Fin ι.nparams =>
          ((Fin.elim0 (i.cast hparams) : Expr L.ζ 0 0){lsLift}).subst (fun j : Var 0 => j.elim0)) = ps_raw := by
        funext i; exact Fin.elim0 (i.cast hparams)
      have hgp0' : Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
          sSort c hi ls (v0{lsLift}) fieldIdx := by
        subst hfi; rw [← hlsFunEq]; exact hgp0.instL lsLift
      have hvEq : v = v0{lsLift} := hgp.level_unique L.hE hgp0'
      have heqΓ := Defeq.wkClosed_defeq (Γ := Γ) hΓ (heq0.instLevel lsLift)
      rw [Metalean.Checker.Value.canonicalProjTerm_instL] at heqΓ
      have hwkSub :
          (Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
            sSort c hi (fun i => (Fin.elim0 (i.cast hlevels) : Level 0){lsLift}) (v0{lsLift})
            (fun i => (Fin.elim0 (i.cast hparams) : Expr L.ζ 0 0){lsLift})
            (splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨0, hlt⟩)) (s0{lsLift})).wkClosed (n := m) =
          Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
            sSort c hi ls v ps_raw fieldIdx t_s.wkClosed := by
        rw [← Expr.wkClosed_subst (m := 0) _ (fun j : Var 0 => j.elim0)]
        dsimp only [Expr.wkClosed]
        rw [Metalean.Checker.Value.canonicalProjTerm_subst, hlsFunEq, hpsFunEq, ← hvEq, ← hfi]
        congr 1
        rw [ht_s_eq]
        simpa [Expr.wkClosed] using Expr.wkClosed_subst (m := 0) (s0{lsLift}) (fun j : Var 0 => j.elim0)
      rw [hwkSub] at heqΓ
      refine ⟨.byteArray, (b0{lsLift}).wkClosed, .byteArray hlitB', fun U hU => ?_⟩
      exact Defeq.retype L.hE hΓ heqΓ hU

private theorem derives_apply_const_nonnat {W : World} {Δ : Ctx}
    {cn : Std.U32} {us : List Lvl} {cls : nbe.Class} {args : List CVal} {a r : CVal}
    (_ha : ∀ k, a ≠ .nat k)
    (hd : Derives W Δ (.apply (.neutral (.const cn us cls) args) a r)) :
    r = .neutral (.const cn us cls) (args ++ (a :: List.nil)) := by
  generalize hf : Form.apply (.neutral (.const cn us cls) args) a r = f at hd
  cases hd with
  | neutralApp _ => cases hf; rfl
  | stuckApp hs => cases hf; cases hs
  | _ => cases hf

private theorem derives_apply_const_nat {W : World} {Δ : Ctx}
    {cn : Std.U32} {us : List Lvl} {cls : nbe.Class} {k : Nat} {r : CVal}
    (hd : Derives W Δ (.apply (.neutral (.const cn us cls) List.nil) (.nat k) r)) :
    r = .neutral (.const cn us cls) (.nat k :: List.nil) ∨
      (W.known.nat_succ = some cn ∧ r = .nat (k + 1)) := by
  generalize hf : Form.apply (.neutral (.const cn us cls) List.nil) (.nat k) r = f at hd
  cases hd with
  | neutralApp _ => cases hf; exact .inl rfl
  | stuckApp hs => cases hf; cases hs
  | _ => cases hf

private theorem derives_apply_const_cons {W : World} {Δ : Ctx}
    {cn : Std.U32} {us : List Lvl} {cls : nbe.Class} {x : CVal} {xs : List CVal} {a r : CVal}
    (hd : Derives W Δ (.apply (.neutral (.const cn us cls) (x :: xs)) a r)) :
    r = .neutral (.const cn us cls) ((x :: xs) ++ (a :: List.nil)) := by
  generalize hf : Form.apply (.neutral (.const cn us cls) (x :: xs)) a r = f at hd
  cases hd with
  | neutralApp _ => cases hf; rfl
  | stuckApp hs => cases hf; cases hs
  | _ => cases hf

theorem sound_byteListNil {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {u8 ni : Std.U32} {u8C niC r : CVal}
    (hkm : GenKnownMatch W g)
    (hu8K : W.Known W.known.uint8 u8)
    (hniK : W.Known W.known.list_nil ni)
    (hu8N : W.Named u8 List.nil u8C)
    (hniN : W.Named ni (Lvl.zero :: List.nil) niC)
    (hdApp : Derives W Δ (.apply niC u8C r)) :
    SoundnessMotiveP BInv W g Δ (.byteList List.nil r) := by
  obtain ⟨clsU8, _, rfl⟩ := hu8N
  obtain ⟨clsNi, _, rfl⟩ := hniN
  have hr : r = .neutral (.const ni (Lvl.zero :: List.nil) clsNi)
      (.neutral (.const u8 List.nil clsU8) List.nil :: List.nil) :=
    derives_apply_const_nonnat (fun _ h => by cases h) hdApp
  subst hr
  set rVal : CVal := .neutral (.const ni (Lvl.zero :: List.nil) clsNi)
      (.neutral (.const u8 List.nil clsU8) List.nil :: List.nil)
  have hfoot : ∀ x, CValNames W.node rVal x →
      CFootprint W g (Form.inputNames W Δ (.byteList List.nil rVal)) x := by
    intro x hx
    dsimp only [rVal] at hx
    cases hx with
    | neuHead hh =>
      cases hh
      exact .ofSpelling ⟨`List.nil, fixed_mem_list_nil, hkm.list_nil.symm.trans hniK.1⟩
    | neuSpine hm ha =>
      simp only [List.mem_singleton] at hm
      subst hm
      cases ha with
      | neuHead hh =>
        cases hh
        exact .ofSpelling ⟨`UInt8, fixed_mem_uint8, hkm.uint8.symm.trans hu8K.1⟩
      | neuSpine hm' _ => cases hm'
  refine ⟨hfoot, ?_⟩
  intro L hL m Γ ρ _ _
  have hrB : rVal.Below 0 :=
    .neutral .const (fun a ha => by
      simp at ha; subst ha; exact .neutral .const (fun _ h => by cases h))
  refine ⟨hrB, fun t ht => ?_⟩
  unfold litU8List at ht
  cases hniL : litC L.E L.B (ℓ := L.ps.length) `List.nil (Level.zero :: List.nil) with
  | none => simp [hniL] at ht
  | some nil_ =>
    simp only [hniL, Bind.bind, Option.bind] at ht
    cases hu8L : litC L.E L.B (ℓ := L.ps.length) `UInt8 List.nil with
    | none => simp [hu8L] at ht
    | some u8_ =>
      simp only [hu8L, Pure.pure, Option.some.injEq] at ht
      subst ht
      unfold litC at hniL hu8L
      cases hsupNi : L.B.support `List.nil with
      | none => simp [hsupNi] at hniL
      | some occNi =>
        simp only [hsupNi, Bind.bind, Option.bind] at hniL
        cases hcoNi : L.B.coord occNi with
        | none => simp [hcoNi] at hniL
        | some rcNi =>
          simp only [hcoNi] at hniL
          cases hsupU8 : L.B.support `UInt8 with
          | none => simp [hsupU8] at hu8L
          | some occU8 =>
            simp only [hsupU8, Bind.bind, Option.bind] at hu8L
            cases hcoU8 : L.B.coord occU8 with
            | none => simp [hcoU8] at hu8L
            | some rcU8 =>
              simp only [hcoU8] at hu8L
              have hresNi := resolve_of_support hL.toWorldAgreesC fixed_mem_list_nil hL.knownMatch.list_nil hniK.1 hsupNi
              have hresU8 := resolve_of_support hL.toWorldAgreesC fixed_mem_uint8 hL.knownMatch.uint8 hu8K.1 hsupU8
              simpa [Expr.wkClosed] using
                repC_neutral_one (CHeadRep.const hresNi hcoNi (List.Forall₂.cons LvlDenotes.zero .nil) hniL)
                  (repC_neutral_nil (CHeadRep.const hresU8 hcoU8 .nil hu8L))

theorem sound_byteListCons {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {b : UInt8} {bs : List UInt8} {u8 co u8OfNat : Std.U32}
    {u8C coC ofNatC Lval C1 Bv P r : CVal}
    (hkm : GenKnownMatch W g)
    (ihTail : SoundnessMotiveP BInv W g Δ (.byteList bs Lval))
    (hu8K : W.Known W.known.uint8 u8)
    (hcoK : W.Known W.known.list_cons co)
    (honK : W.Known W.known.uint8_of_nat u8OfNat)
    (hu8N : W.Named u8 List.nil u8C)
    (hcoN : W.Named co (Lvl.zero :: List.nil) coC)
    (honN : W.Named u8OfNat List.nil ofNatC)
    (hd1 : Derives W Δ (.apply coC u8C C1))
    (hd2 : Derives W Δ (.apply ofNatC (.nat b.toNat) Bv))
    (hd3 : Derives W Δ (.apply C1 Bv P))
    (hd4 : Derives W Δ (.apply P Lval r)) :
    SoundnessMotiveP BInv W g Δ (.byteList (b :: bs) r) := by
  obtain ⟨clsU8, _, rfl⟩ := hu8N
  obtain ⟨clsCo, _, rfl⟩ := hcoN
  obtain ⟨clsOn, _, rfl⟩ := honN
  have hC1 := derives_apply_const_nonnat (fun _ h => by cases h) hd1
  subst hC1
  have hBvOr := derives_apply_const_nat hd2
  have hP := derives_apply_const_cons hd3
  subst hP
  have hr := derives_apply_const_cons hd4
  subst hr
  set rVal : CVal := .neutral (.const co (Lvl.zero :: List.nil) clsCo)
      (.neutral (.const u8 List.nil clsU8) List.nil :: Bv :: Lval :: List.nil)
  have hfoot : ∀ x, CValNames W.node rVal x →
      CFootprint W g (Form.inputNames W Δ (.byteList (b :: bs) rVal)) x := by
    intro x hx
    dsimp only [rVal] at hx
    cases hx with
    | neuHead hh =>
      cases hh
      exact .ofSpelling ⟨`List.cons, fixed_mem_list_cons, hkm.list_cons.symm.trans hcoK.1⟩
    | neuSpine hm ha =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · cases ha with
        | neuHead hh => cases hh; exact .ofSpelling ⟨`UInt8, fixed_mem_uint8, hkm.uint8.symm.trans hu8K.1⟩
        | neuSpine hm' _ => cases hm'
      · rcases hBvOr with rfl | ⟨_, rfl⟩
        · cases ha with
          | neuHead hh => cases hh; exact .ofSpelling ⟨`UInt8.ofNat, fixed_mem_uint8_of_nat, hkm.uint8_of_nat.symm.trans honK.1⟩
          | neuSpine hm' hnat =>
            simp only [List.mem_singleton] at hm'; subst hm'; cases hnat
        · cases ha
      · exact (ihTail.1 x ha).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; cases hz)
  refine ⟨hfoot, ?_⟩
  intro L hL m Γ ρ hΓ hloc
  have hLtail : WorldAgreesP BInv W g (Form.inputNames W Δ (.byteList bs Lval)) L :=
    hL.of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; cases hz)
  obtain ⟨hLvalB, hTailLit⟩ := ihTail.2 L hLtail Γ ρ hΓ hloc
  have hBvB : Bv.Below 0 := by
    rcases hBvOr with rfl | ⟨_, rfl⟩
    · exact .neutral .const (fun a ha => by simp at ha; subst ha; exact .nat)
    · exact .nat
  have hrB : rVal.Below 0 :=
    .neutral .const (fun a ha => by
      simp at ha
      rcases ha with rfl | rfl | rfl
      · exact .neutral .const (fun _ h => by cases h)
      · exact hBvB
      · exact hLvalB)
  refine ⟨hrB, fun t ht => ?_⟩
  unfold litU8List at ht
  cases hcoL : litC L.E L.B (ℓ := L.ps.length) `List.cons (Level.zero :: List.nil) with
  | none => simp [hcoL] at ht
  | some cons_ =>
    simp only [hcoL, Bind.bind, Option.bind] at ht
    cases hu8L : litC L.E L.B (ℓ := L.ps.length) `UInt8 List.nil with
    | none => simp [hu8L] at ht
    | some u8_ =>
      simp only [hu8L] at ht
      cases honL : litC L.E L.B (ℓ := L.ps.length) `UInt8.ofNat List.nil with
      | none => simp [honL] at ht
      | some ofNat_ =>
        simp only [honL] at ht
        cases hnL : litN L.E L.B (ℓ := L.ps.length) b.toNat with
        | none => simp [hnL] at ht
        | some n_ =>
          simp only [hnL] at ht
          cases htlL : litU8List L.E L.B (ℓ := L.ps.length) bs with
          | none => simp [htlL] at ht
          | some tl_ =>
            simp only [htlL, Pure.pure, Option.some.injEq] at ht
            subst ht
            have htlRep := hTailLit tl_ htlL
            unfold litC at hcoL hu8L honL
            cases hsupCo : L.B.support `List.cons with
            | none => simp [hsupCo] at hcoL
            | some occCo =>
              simp only [hsupCo, Bind.bind, Option.bind] at hcoL
              cases hcoCo : L.B.coord occCo with
              | none => simp [hcoCo] at hcoL
              | some rcCo =>
                simp only [hcoCo] at hcoL
                cases hsupU8 : L.B.support `UInt8 with
                | none => simp [hsupU8] at hu8L
                | some occU8 =>
                  simp only [hsupU8, Bind.bind, Option.bind] at hu8L
                  cases hcoU8 : L.B.coord occU8 with
                  | none => simp [hcoU8] at hu8L
                  | some rcU8 =>
                    simp only [hcoU8] at hu8L
                    cases hsupOn : L.B.support `UInt8.ofNat with
                    | none => simp [hsupOn] at honL
                    | some occOn =>
                      simp only [hsupOn, Bind.bind, Option.bind] at honL
                      cases hcoOn : L.B.coord occOn with
                      | none => simp [hcoOn] at honL
                      | some rcOn =>
                        simp only [hcoOn] at honL
                        have hresCo := resolve_of_support hL.toWorldAgreesC fixed_mem_list_cons hL.knownMatch.list_cons hcoK.1 hsupCo
                        have hresU8 := resolve_of_support hL.toWorldAgreesC fixed_mem_uint8 hL.knownMatch.uint8 hu8K.1 hsupU8
                        have hresOn := resolve_of_support hL.toWorldAgreesC fixed_mem_uint8_of_nat hL.knownMatch.uint8_of_nat honK.1 hsupOn
                        have hBvRep : RepC W L Γ ρ Bv (Expr.app ofNat_ n_).wkClosed := by
                          rcases hBvOr with rfl | ⟨hsuccEq, rfl⟩
                          · simpa [Expr.wkClosed] using
                              repC_neutral_one (CHeadRep.const hresOn hcoOn .nil honL) (RepC.nat hnL)
                          · have hsupSucc : L.B.support `Nat.succ = some occOn := by
                              obtain ⟨dOn, hdOn, hdsOn⟩ := hL.resolveSafe u8OfNat occOn hresOn
                              obtain ⟨occ', hres', hsup'⟩ :=
                                resolve_known_safe hL.toWorldAgreesC fixed_mem_nat_succ hL.knownMatch.nat_succ hsuccEq hdOn hdsOn
                              rw [hresOn] at hres'; cases hres'; exact hsup'
                            have hlitSucc : litN L.E L.B (ℓ := L.ps.length) (b.toNat + 1) = some (.app ofNat_ n_) := by
                              simp [litN, litC, hsupSucc, hcoOn, honL, hnL]
                            exact RepC.nat hlitSucc
                        simpa [Expr.wkClosed] using
                          repC_neutral_three
                            (CHeadRep.const hresCo hcoCo (List.Forall₂.cons LvlDenotes.zero .nil) hcoL)
                            (repC_neutral_nil (CHeadRep.const hresU8 hcoU8 .nil hu8L))
                            hBvRep htlRep

private theorem derives_applySpine_two_const {W : World} {Δ : Ctx}
    {cn : Std.U32} {us : List Lvl} {cls : nbe.Class} {a b r : CVal}
    (ha : ∀ k, a ≠ .nat k)
    (hd : Derives W Δ (.applySpine (.neutral (.const cn us cls) List.nil) (a :: b :: List.nil) r)) :
    r = .neutral (.const cn us cls) (a :: b :: List.nil) := by
  cases hd with
  | applySpineCons hd1 hdSp1 =>
    have hf1 := derives_apply_const_nonnat ha hd1
    subst hf1
    cases hdSp1 with
    | applySpineCons hd2 hdSp2 =>
      have hf3 := derives_apply_const_cons hd2
      subst hf3
      cases hdSp2 with
      | applySpineNil => rfl

theorem sound_byteArrayData {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {bs : List UInt8} {u8 mk : Std.U32} {u8C mkC Lval r : CVal}
    (hkm : GenKnownMatch W g)
    (hu8K : W.Known W.known.uint8 u8)
    (hmkK : W.Known W.known.array_mk mk)
    (hu8N : W.Named u8 List.nil u8C)
    (hmkN : W.Named mk (Lvl.zero :: List.nil) mkC)
    (ihList : SoundnessMotiveP BInv W g Δ (.byteList bs Lval))
    (hdSpine : Derives W Δ (.applySpine mkC (u8C :: Lval :: List.nil) r)) :
    SoundnessMotiveP BInv W g Δ (.byteArrayData bs r) := by
  obtain ⟨clsU8, _, rfl⟩ := hu8N
  obtain ⟨clsMk, _, rfl⟩ := hmkN
  have hrEq := derives_applySpine_two_const (fun _ h => by cases h) hdSpine
  subst hrEq
  set rVal : CVal := .neutral (.const mk (Lvl.zero :: List.nil) clsMk)
      (.neutral (.const u8 List.nil clsU8) List.nil :: Lval :: List.nil)
  have hfoot : ∀ x, CValNames W.node rVal x →
      CFootprint W g (Form.inputNames W Δ (.byteArrayData bs rVal)) x := by
    intro x hx
    dsimp only [rVal] at hx
    cases hx with
    | neuHead hh =>
      cases hh
      exact .ofSpelling ⟨`Array.mk, fixed_mem_array_mk, hkm.array_mk.symm.trans hmkK.1⟩
    | neuSpine hm ha =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl
      · cases ha with
        | neuHead hh => cases hh; exact .ofSpelling ⟨`UInt8, fixed_mem_uint8, hkm.uint8.symm.trans hu8K.1⟩
        | neuSpine hm' _ => cases hm'
      · exact (ihList.1 x ha).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; cases hz)
  refine ⟨hfoot, ?_⟩
  intro L hL m Γ ρ hΓ hloc
  have hLlist : WorldAgreesP BInv W g (Form.inputNames W Δ (.byteList bs Lval)) L :=
    hL.of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; cases hz)
  obtain ⟨hLvalB, hLlit⟩ := ihList.2 L hLlist Γ ρ hΓ hloc
  have hrB : rVal.Below 0 :=
    .neutral .const (fun a ha => by
      simp at ha
      rcases ha with rfl | rfl
      · exact .neutral .const (fun _ h => by cases h)
      · exact hLvalB)
  refine ⟨hrB, fun arrMk u8_ l_ harrMkL hu8L hlL => ?_⟩
  have hLRep := hLlit l_ hlL
  unfold litC at harrMkL hu8L
  cases hsupMk : L.B.support `Array.mk with
  | none => simp [hsupMk] at harrMkL
  | some occMk =>
    simp only [hsupMk, Bind.bind, Option.bind] at harrMkL
    cases hcoMk : L.B.coord occMk with
    | none => simp [hcoMk] at harrMkL
    | some rcMk =>
      simp only [hcoMk] at harrMkL
      cases hsupU8 : L.B.support `UInt8 with
      | none => simp [hsupU8] at hu8L
      | some occU8 =>
        simp only [hsupU8, Bind.bind, Option.bind] at hu8L
        cases hcoU8 : L.B.coord occU8 with
        | none => simp [hcoU8] at hu8L
        | some rcU8 =>
          simp only [hcoU8] at hu8L
          have hresMk := resolve_of_support hL.toWorldAgreesC fixed_mem_array_mk hL.knownMatch.array_mk hmkK.1 hsupMk
          have hresU8 := resolve_of_support hL.toWorldAgreesC fixed_mem_uint8 hL.knownMatch.uint8 hu8K.1 hsupU8
          simpa [Expr.wkClosed] using
            repC_neutral_two
              (CHeadRep.const hresMk hcoMk (List.Forall₂.cons LvlDenotes.zero .nil) harrMkL)
              (repC_neutral_nil (CHeadRep.const hresU8 hcoU8 .nil hu8L))
              hLRep

theorem sound_byteArrayProj {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {bs : List UInt8} {n : Std.U32} {τ r : CVal}
    (hba : W.known.byte_array = some n)
    (hdType : Derives W Δ (.byteArrayType .io (.byteArray bs) τ))
    (ihData : SoundnessMotiveP BInv W g Δ (.byteArrayData bs r)) :
    SoundnessMotiveP BInv W g Δ (.project (.byteArray bs) n 0 r) := by
  have hsch : W.ByteArrayTypeSchema := by
    generalize hf : Form.byteArrayType .io (.byteArray bs) τ = f at hdType
    cases hdType with
    | byteArrayTypeIO _ _ hs => cases hf; exact hs
    | _ => cases hf
  have hfoot_data : ∀ x, Form.inputNames W Δ (.byteArrayData bs r) x →
      Form.inputNames W Δ (.project (.byteArray bs) n 0 r) x := fun x hx => by
    rcases hx with hx | hx
    · exact .inl hx
    · cases hx
  refine ⟨fun x hx => (ihData.1 x hx).of_sub hfoot_data, ?_⟩
  intro L hL dep m Γ ρ hΓ _ hloc _
  have hLdata : WorldAgreesP BInv W g (Form.inputNames W Δ (.byteArrayData bs r)) L :=
    hL.of_sub hfoot_data
  obtain ⟨hrB0, hDataLit⟩ := ihData.2 L hLdata Γ ρ hΓ hloc
  refine ⟨fun _ _ _ => hrB0.mono (Nat.zero_le _), fun p' hhRep hpTy => ?_⟩
  cases hhRep with
  | @proj ι η _ _ _ recv' occ_n sSort c₀ hi ls v ps_raw fieldIdx dec
      hres_n hco_n hdec hc_uniq hlt_0 hfi hrecvRep hrecvTy _ hgp _ =>
    cases hrecvRep with
    | @byteArray _ t_ba hlitB =>
      simp only [litB, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hlitB
      obtain ⟨baMk, hbaMkL, arrMk, harrMkL, u8_, hu8L, l_, hlL, rfl⟩ := hlitB
      have hrRep : RepC W L Γ ρ r (Expr.app (.app arrMk u8_) l_).wkClosed :=
        hDataLit arrMk u8_ l_ harrMkL hu8L hlL
      obtain ⟨_, _, _, _, _, _, _, _, _, _, nBytes, nBaMk,
        _, _, _, _, _, _, _, _, _, _, dBytes, dBaMk,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hnBytes, _, _, hnBaMk, hBaStruct, _⟩ := hsch
      rw [hba] at hnBytes; cases hnBytes
      obtain ⟨_, hdBaMk, _, _, nf, hBaMkKind, hnfEq⟩ := hBaStruct
      unfold litC at hbaMkL
      cases hsupC : L.B.support `ByteArray.mk with
      | none => simp [hsupC] at hbaMkL
      | some occ_c =>
        simp only [hsupC, Bind.bind, Option.bind] at hbaMkL
        cases hco_c : L.B.coord occ_c with
        | none => simp [hco_c] at hbaMkL
        | some rc_c =>
          simp only [hco_c] at hbaMkL
          have hres_c := resolve_of_support hL.toWorldAgreesC fixed_mem_byte_array_mk hL.knownMatch.byte_array_mk hnBaMk hsupC
          obtain ⟨rc_c', _, _, _, hco_c', _, _, _, _, _, _, hctorInfo, _, _⟩ :=
            hL.declSound nBaMk dBaMk occ_c hdBaMk hres_c
          rw [hco_c] at hco_c'; cases hco_c'
          obtain ⟨ι', η', sSort', c', occInd', rfl, hres_n', hco_n', hpEq, hfEq, _⟩ :=
            hctorInfo n 0#usize nf hBaMkKind
          rw [hres_n] at hres_n'; cases hres_n'
          rw [hco_n] at hco_n'; cases hco_n'
          rcases hc_uniq c' with rfl
          simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff, Pure.pure,
            Option.some.injEq] at hbaMkL
          obtain ⟨dec', hdec', ls_c_fn, _, rfl⟩ := hbaMkL
          rw [hdec] at hdec'; cases hdec'
          set perm := dec.ctorPerm (.inl sSort) c'
          set H := Metalean.Checker.Value.ctorHeadSpec L.E η sSort c' ls_c_fn perm
            (dec.srcFields (.inl sSort) c'){ls_c_fn}
          let dataExpr : Expr L.ζ L.ps.length m := (Expr.app (.app arrMk u8_) l_).wkClosed
          have harity_eq : ι.allCtorArity (.inl sSort) c' =
              (ι.ctors sSort c').nfields + (ι.ctors sSort c').nrecFields := rfl
          have hp0 : (0#usize).val = 0 := rfl
          have harity1 : H.arity = 1 := by
            change ι.nparams + ((ι.ctors sSort c').nfields + (ι.ctors sSort c').nrecFields) = 1
            omega
          let xs : Fin H.arity → Expr L.ζ L.ps.length m := fun _ => dataExpr
          have happsEq : Expr.app H.term.wkClosed dataExpr = H.term.wkClosed.apps xs := by
            have := applyArgs_eq_apps (k := H.arity) H.term.wkClosed (dataExpr :: List.nil) (by simp [harity1])
            simpa [applyArgs, xs] using this
          have hwkEq : (Expr.app H.term (.app (.app arrMk u8_) l_)).wkClosed (n := m) =
              Expr.app H.term.wkClosed dataExpr :=
            Expr.wkClosed_app H.term (.app (.app arrMk u8_) l_)
          have hrecvTy' : L.E[Γ] ⊢ H.term.wkClosed.apps xs : .ind η sSort ls ps_raw hi.elim := by
            rw [hwkEq, happsEq] at hrecvTy; exact hrecvTy
          have hbeta : L.E[Γ] ⊢ H.term.wkClosed.apps xs ≡ H.body.subst xs :
              .ind η sSort ls ps_raw hi.elim :=
            H.term_saturate_defeq L.hE hΓ hrecvTy'
          let ps_c : Fin ι.nparams → Expr L.ζ L.ps.length m :=
            fun q => xs ⟨q.val, by change q.val < ι.nparams + _; omega⟩
          let fds_c : Fin (ι.ctors sSort c').nfields → Expr L.ζ L.ps.length m :=
            fun f₀ => xs ⟨ι.nparams + (perm.toLean (f₀.castAdd (ι.ctors sSort c').nrecFields)).val,
              by have := (perm.toLean (f₀.castAdd (ι.ctors sSort c').nrecFields)).isLt
                 change ι.nparams + _ < ι.nparams + ((ι.ctors sSort c').nfields + (ι.ctors sSort c').nrecFields)
                 omega⟩
          let rec_c : Fin (ι.ctors sSort c').nrecFields → Expr L.ζ L.ps.length m :=
            fun r₀ => xs ⟨ι.nparams + (perm.toLean (Fin.natAdd (ι.ctors sSort c').nfields r₀)).val,
              by have := (perm.toLean (Fin.natAdd (ι.ctors sSort c').nfields r₀)).isLt
                 change ι.nparams + _ < ι.nparams + ((ι.ctors sSort c').nfields + (ι.ctors sSort c').nrecFields)
                 omega⟩
          have hbodySub : H.body.subst xs = .ctor η sSort c' ls_c_fn ps_c fds_c rec_c := rfl
          rw [hbodySub] at hbeta
          have hctorTy : L.E[Γ] ⊢ .ctor η sSort c' ls_c_fn ps_c fds_c rec_c :
              .ind η sSort ls ps_raw hi.elim := hbeta.right
          obtain ⟨ps₁, fds₁, _, hps₁Eq, _, _, hind₁Eq, htIndEq⟩ := Defeq.ctor_inv hctorTy
          have hps_c_ty : ∀ q, L.E[Γ] ⊢ ps_c q : (L.E.get η).block.paramType ls_c_fn ps_c q := fun q => by
            have hTEq := (L.hE.inductiveWF η).paramType_congr q hps₁Eq
            exact hTEq.conv (hps₁Eq q).right
          have hindTarget1 : (fun idx : Fin (ι.nindices sSort) =>
              ((L.E.get η).block.ctors sSort c').targetIndex ls_c_fn ps₁ fds₁ idx) = hi.elim :=
            funext fun idx => hi.elim idx
          have hindTarget2 : (fun idx : Fin (ι.nindices sSort) =>
              ((L.E.get η).block.ctors sSort c').targetIndex ls_c_fn ps_c fds_c idx) = hi.elim :=
            funext fun idx => hi.elim idx
          rw [hindTarget1] at htIndEq hind₁Eq
          rw [hindTarget2] at hind₁Eq
          have hindTEq : L.E[Γ] ⊢ .ind η sSort ls ps_raw hi.elim ≡
              .ind η sSort ls_c_fn ps_c hi.elim typ :=
            htIndEq.trans (.ofDefEq hind₁Eq)
          obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq L.hE hΓ
          obtain ⟨_, hpTy'⟩ := hpTy
          obtain ⟨hpsRaw, _⟩ := canonicalProjTerm_typing_inv L.hE hpTy'
          have hindSortRaw : L.E[Γ] ⊢ .ind η sSort ls ps_raw hi.elim :
              .sort (L.E.get η).block.level{ls} :=
            Defeq.indDF hpsRaw (fun idx => hi.elim idx)
          have hindDefEq' := Defeq.retype L.hE hΓ hindDefEq hindSortRaw
          obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj L.hE hΓ hindDefEq'
          subst hlsEq
          have hpsCongr : ∀ q, L.E[Γ] ⊢ ps_raw q ≡ ps_c q :
              (L.E.get η).block.paramType ls ps_raw q := fun q => by
            obtain ⟨_, hq⟩ := hpsRawEq q
            exact Defeq.retype L.hE hΓ hq (hpsRaw q)
          have hctorTyC : L.E[Γ] ⊢ .ctor η sSort c' ls ps_c fds_c rec_c :
              .ind η sSort ls ps_c hi.elim := hindTEq.conv hctorTy
          have hrecvBeta : L.E[Γ] ⊢ (Expr.app H.term (.app (.app arrMk u8_) l_)).wkClosed ≡
              .ctor η sSort c' ls ps_c fds_c rec_c : .ind η sSort ls ps_raw hi.elim := by
            rw [hwkEq, happsEq]; exact hbeta
          have hcongr := hgp.congr L.hE hpsCongr hrecvBeta
          have hiota := hgp.iota L.hE hΓ hps_c_ty hctorTyC
          have hfieldEq : fieldIdx.elim fds_c rec_c = dataExpr := by
            cases fieldIdx <;> rfl
          rw [hfieldEq] at hiota
          refine ⟨hrB0.mono (Nat.zero_le _), dataExpr, hrRep, fun U hU => ?_⟩
          have hchain := hcongr.trans (Defeq.retype L.hE hΓ hiota hcongr.right)
          exact Defeq.retype L.hE hΓ hchain hU

/-! ### 5. `asNatLit`, `asNatZero`, `asNatSucc` -/

theorem sound_asNatLit {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx} {v : CVal} {k : Nat}
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf v (.nat k))) :
    SoundnessMotiveP BInv W g Δ (.asNat v k) := by
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep hTy
  obtain ⟨_, r', hr'Rep, hr'Eq⟩ := ihWhnf.2 L hL dep Γ ρ e hΓ hρ hloc hvB heRep hTy
  cases hr'Rep with
  | nat hlit =>
    exact ⟨_, hlit, hr'Eq⟩

theorem sound_asNatZero {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {v : CVal} {z : Std.U32} {us : List Lvl} {c : nbe.Class}
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf v (.neutral (.const z us c) List.nil)))
    (hz : W.ReservedSafe W.known.nat_zero z) :
    SoundnessMotiveP BInv W g Δ (.asNat v 0) := by
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep hTy
  obtain ⟨_, r', hr'Rep, hr'Eq⟩ := ihWhnf.2 L hL dep Γ ρ e hΓ hρ hloc hvB heRep hTy
  cases hr'Rep with
  | @neutral _ _ _ a' hhRep hlen _ =>
    cases a' with | cons _ _ => simp at hlen | nil =>
    cases hhRep with | @const _ _ _ _ rc _ z_t hres hco _ hden =>
      obtain ⟨d, hd, hdsafe⟩ := hz.2
      obtain ⟨occ', hres', hsup⟩ :=
        resolve_known_safe hL.toWorldAgreesC fixed_mem_nat_zero hL.knownMatch.nat_zero hz.1 hd hdsafe
      rw [hres] at hres'; cases hres'
      have hg : g.resolve `Nat.zero = some z := hL.knownMatch.nat_zero.symm.trans hz.1
      obtain ⟨z₀, hz₀⟩ := hL.reservedBuiltins.2.1 z d hg hd hdsafe
      let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
      have hzL : litC L.E L.B (ℓ := L.ps.length) `Nat.zero List.nil = some (z₀{ls0}) := by
        simpa using litC_instL ls0 hz₀
      have hden0 : denoteCoord L.E L.B rc List.nil = some (z₀{ls0}) := by
        simpa [litC, hsup, hco] using hzL
      have hlsNil : _ = List.nil := denoteCoord_eq_nil_of_nil hden hden0
      subst hlsNil
      rw [hden] at hden0
      have htEq : z_t = z₀{ls0} := Option.some.inj hden0
      have hlit0 : litN L.E L.B (ℓ := L.ps.length) 0 = some z_t := by
        simpa [litN, htEq] using hzL
      exact ⟨z_t, hlit0, by simpa [applyArgs] using hr'Eq⟩

theorem sound_asNatSucc {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {v a : CVal} {s : Std.U32} {us : List Lvl} {c : nbe.Class} {k : Nat}
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf v (.neutral (.const s us c) (a :: List.nil))))
    (hs : W.ReservedSafe W.known.nat_succ s)
    (ihAsNat : SoundnessMotiveP BInv W g Δ (.asNat a k)) :
    SoundnessMotiveP BInv W g Δ (.asNat v (k + 1)) := by
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  obtain ⟨hneuB, r', hr'Rep, hr'Eq⟩ := ihWhnf.2 L hL dep Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  have hneuTy := (hr'Eq T₀ hT₀).right
  have haB : a.Below dep := by
    cases hneuB with | neutral _ h => exact h a (by simp)
  have hfoot_a : ∀ x, Form.inputNames W Δ (.asNat a k) x →
      CFootprint W g (Form.inputNames W Δ (.asNat v (k + 1))) x := fun x hx => by
    rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact ihWhnf.1 x (.neuSpine (by simp) hx)
  have hLa : WorldAgreesP BInv W g (Form.inputNames W Δ (.asNat a k)) L := hL.mono hfoot_a
  cases hr'Rep with
  | @neutral _ _ _ a' hhRep hlen hargsRep =>
    cases a' with | nil => simp at hlen | cons arg' ar =>
    cases ar with | cons _ _ => simp at hlen | nil =>
    have haRep := hargsRep 0 (by simp)
    cases hhRep with | @const _ _ _ _ rc _ s_t hres hco _ hden =>
      obtain ⟨d, hd, hdsafe⟩ := hs.2
      obtain ⟨occ', hres', hsup⟩ :=
        resolve_known_safe hL.toWorldAgreesC fixed_mem_nat_succ hL.knownMatch.nat_succ hs.1 hd hdsafe
      rw [hres] at hres'; cases hres'
      have hg : g.resolve `Nat.succ = some s := hL.knownMatch.nat_succ.symm.trans hs.1
      obtain ⟨s₀, hs₀⟩ := hL.reservedBuiltins.2.2.1 s d hg hd hdsafe
      let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
      have hsL : litC L.E L.B (ℓ := L.ps.length) `Nat.succ List.nil = some (s₀{ls0}) := by
        simpa using litC_instL ls0 hs₀
      have hden0 : denoteCoord L.E L.B rc List.nil = some (s₀{ls0}) := by
        simpa [litC, hsup, hco] using hsL
      have hlsNil : _ = List.nil := denoteCoord_eq_nil_of_nil hden hden0
      subst hlsNil
      rw [hden] at hden0
      have htEq : s_t = s₀{ls0} := Option.some.inj hden0
      have hAppTy : L.E[Γ] ⊢ .app s_t.wkClosed arg' : T₀ := by simpa [applyArgs] using hneuTy
      obtain ⟨D, B, hfunTy, haTy, _⟩ := Defeq.app_inv hAppTy
      obtain ⟨ak, hlitK, haEq⟩ := ihAsNat L hLa dep Γ ρ arg' hΓ hρ hloc haB haRep ⟨D, haTy⟩
      have haEqD := haEq D haTy
      have hlitSucc : litN L.E L.B (ℓ := L.ps.length) (k + 1) = some (.app s_t ak) := by
        unfold litN
        simp only [hsL, ← htEq, hlitK, Bind.bind, Option.bind, Pure.pure]
      refine ⟨.app s_t ak, hlitSucc, fun T hT => ?_⟩
      have hstep1 := hr'Eq T hT
      have hAppT : L.E[Γ] ⊢ .app s_t.wkClosed arg' : T := by simpa [applyArgs] using hstep1.right
      have hAppCongr := Defeq.retype L.hE hΓ (Defeq.app_typed_congr hfunTy.left haEqD) hAppT
      simpa [Expr.wkClosed] using hstep1.trans hAppCongr

/-! ### 6. `stepLocal`, `stepProj`, `stepNative` -/

theorem sound_stepLocal {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {lid i : Nat} {ty : CVal} {value : Std.U32} {args : List CVal} {h r : CVal}
    (ihEval : SoundnessMotiveP BInv W g Δ (.eval CEnv.empty value h))
    (ihSpine : SoundnessMotiveP BInv W g Δ (.applySpine h args r))
    (hΔloc : Δ.locals lid = some ⟨i, ty, some value⟩) :
    SoundnessMotiveP BInv W g Δ (.step (.neutral (.loc lid i ty (some value)) args) r) := by
  have hfoot_ev : ∀ x, CValNames W.node h x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.loc lid i ty (some value)) args) r)) x := by
    intro x hx
    refine (ihEval.1 x hx).of_sub (fun z hz => ?_)
    rcases hz with hz | hz | hz
    · exact .inl hz
    · cases hz with | cell hget _ => simp at hget
    · exact .inl ⟨lid, ⟨i, ty, some value⟩, hΔloc, .inr ⟨value, rfl, hz⟩⟩
  have hfoot_sp : ∀ x, Form.inputNames W Δ (.applySpine h args r) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.loc lid i ty (some value)) args) r)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact hfoot_ev x hx
    · obtain ⟨a, haM, haN⟩ := hx
      exact .ofKey (.inr (.neuSpine haM haN))
  refine ⟨fun x hx => (ihSpine.1 x hx).mono hfoot_sp, ?_⟩
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  cases hvB with
  | neutral _ hargsB =>
    cases heRep with
    | @neutral _ _ h' args' hhRep hlen hargsRep =>
      cases hhRep with
      | loc hγ _ _ =>
        obtain ⟨_, _, hvalInfo⟩ := hloc lid ⟨i, ty, some value⟩ h' hΔloc hγ
        obtain ⟨hAvoids, k, mv, Ξ, φ, sub, v', Tv, hET, hfm, hden, hpt, hxeq⟩ := hvalInfo value rfl
        have hLeval : WorldAgreesP BInv W g (Form.inputNames W Δ (.eval CEnv.empty value h)) L :=
          hL.of_sub (fun z hz => by
            rcases hz with hz | hz | hz
            · exact .inl hz
            · cases hz with | cell hget _ => simp at hget
            · exact .inl ⟨lid, ⟨i, ty, some value⟩, hΔloc, .inr ⟨value, rfl, hz⟩⟩)
        have hLsp : WorldAgreesP BInv W g (Form.inputNames W Δ (.applySpine h args r)) L :=
          hL.mono hfoot_sp
        have hσEmpty : CEnvRepOn W L Γ ρ CEnv.empty L.ps L.hnodup k Level.param sub
            (fun j => ¬ Avoids W value j) :=
          ⟨SubstDenotesC.id, hET,
            fun _ _ hj => by simp [CEnv.empty, CEnv.cell, CEnv.cells] at hj,
            fun j _ hnav => absurd (hAvoids j) hnav⟩
        have hσB : CEnv.empty.Below dep :=
          .mk (fun _ hm => by cases hm)
        have hv'Ty : L.E[Γ] ⊢ (v'{Level.param (ℓ := L.ps.length)}).subst sub : Tv := by
          simpa [Expr.instL_param] using hxeq.right
        obtain ⟨hhB, h₁', hh₁Rep, hv_h₁⟩ :=
          ihEval.2 L hLeval dep Γ ρ L.ps L.hnodup k Ξ φ Level.param sub v'
            hΓ hρ hloc hσB hfm hσEmpty hden hpt ⟨Tv, hv'Ty⟩
        have hx_h₁ : L.E[Γ] ⊢ h' ≡ h₁' : Tv :=
          hxeq.trans (by simpa [Expr.instL_param] using hv_h₁ Tv hv'Ty)
        have hAppHeadEq := Defeq.applyArgs_head_congr L.hE hΓ hx_h₁ hT₀
        have hfa : List.Forall₂ (RepC W L Γ ρ) args args' := by
          rw [List.forall₂_iff_get]
          exact ⟨hlen, fun q hq1 _ => hargsRep q hq1⟩
        obtain ⟨hrB, r', hr'Rep, hr'Eq⟩ :=
          ihSpine.2 L hLsp dep Γ ρ h₁' args' hΓ hρ hloc hhB hargsB hh₁Rep hfa ⟨T₀, hAppHeadEq.right⟩
        refine ⟨hrB, r', hr'Rep, fun T hT => ?_⟩
        have hHeadT := Defeq.applyArgs_head_congr L.hE hΓ hx_h₁ hT
        exact hHeadT.trans (hr'Eq T hHeadT.right)

theorem sound_stepLet {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {v tv : CVal} {args : List CVal} {r : CVal}
    (ihSpine : SoundnessMotiveP BInv W g Δ (.applySpine v args r)) :
    SoundnessMotiveP BInv W g Δ (.step (.neutral (.letVal v tv) args) r) := by
  have hfoot_sp : ∀ x, Form.inputNames W Δ (.applySpine v args r) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.letVal v tv) args) r)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.neuHead (.letVal hx)))
    · obtain ⟨a, haM, haN⟩ := hx
      exact .ofKey (.inr (.neuSpine haM haN))
  refine ⟨fun x hx => (ihSpine.1 x hx).mono hfoot_sp, ?_⟩
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep hty
  cases hvB with
  | neutral hhB hargsB =>
    cases hhB with
    | letVal hvB' _ =>
      cases heRep with
      | @neutral _ _ h' args' hhRep hlen hargsRep =>
        cases hhRep with
        | letVal hvRep _ _ =>
          have hLsp : WorldAgreesP BInv W g (Form.inputNames W Δ (.applySpine v args r)) L :=
            hL.mono hfoot_sp
          have hfa : List.Forall₂ (RepC W L Γ ρ) args args' := by
            rw [List.forall₂_iff_get]
            exact ⟨hlen, fun q hq1 _ => hargsRep q hq1⟩
          exact ihSpine.2 L hLsp dep Γ ρ h' args' hΓ hρ hloc hvB' hargsB hvRep hfa hty

theorem sound_stepProj {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {owner : Std.U32} {field : Nat} {recv recv' gval r : CVal} {args : List CVal}
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf recv recv'))
    (ihProj : SoundnessMotiveP BInv W g Δ (.project recv' owner field gval))
    (ihSpine : SoundnessMotiveP BInv W g Δ (.applySpine gval args r)) :
    SoundnessMotiveP BInv W g Δ (.step (.neutral (.proj owner field recv) args) r) := by
  have hfoot_wh : ∀ x, CValNames W.node recv' x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.proj owner field recv) args) r)) x :=
    fun x hx => (ihWhnf.1 x hx).of_sub (fun z hz => by
      rcases hz with hz | hz; exact .inl hz; exact .inr (.neuHead (.projRecv hz)))
  have hfoot_pr : ∀ x, Form.inputNames W Δ (.project recv' owner field gval) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.proj owner field recv) args) r)) x :=
    fun x hx => by
      rcases hx with hx | hx | rfl
      · exact .ofKey (.inl hx)
      · exact hfoot_wh x hx
      · exact .ofKey (.inr (.neuHead .projOwner))
  have hfoot_sp : ∀ x, Form.inputNames W Δ (.applySpine gval args r) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.proj owner field recv) args) r)) x :=
    fun x hx => by
      rcases hx with hx | hx | hx
      · exact .ofKey (.inl hx)
      · exact (ihProj.1 x hx).mono hfoot_pr
      · obtain ⟨a, haM, haN⟩ := hx
        exact .ofKey (.inr (.neuSpine haM haN))
  refine ⟨fun x hx => (ihSpine.1 x hx).mono hfoot_sp, ?_⟩
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  cases hvB with
  | neutral hhB hargsB =>
    cases hhB with | proj hrecvB =>
      cases heRep with
      | @neutral _ _ _ args' hhRep hlen hargsRep =>
        cases hhRep with
        | @proj ι η _ _ _ s' occ sSort cIdx hi ls₀ v₀ ps_raw fieldIdx dec
            hres hco hdec hc hlt hfi hsRep hsIndTy hSO hgp hpt =>
          have hLwh : WorldAgreesP BInv W g (Form.inputNames W Δ (.whnf recv recv')) L :=
            hL.of_sub (fun z hz => by
              rcases hz with hz | hz; exact .inl hz; exact .inr (.neuHead (.projRecv hz)))
          have hLpr : WorldAgreesP BInv W g (Form.inputNames W Δ (.project recv' owner field gval)) L :=
            hL.mono hfoot_pr
          have hLsp : WorldAgreesP BInv W g (Form.inputNames W Δ (.applySpine gval args r)) L :=
            hL.mono hfoot_sp
          obtain ⟨Tp0, hTp0⟩ := applyArgs_head_typed hT₀
          obtain ⟨hpsTy, _⟩ := canonicalProjTerm_typing_inv L.hE hTp0
          obtain ⟨hrecv'B, s₂, hs₂Rep, hs_s₂⟩ :=
            ihWhnf.2 L hLwh dep Γ ρ s' hΓ hρ hloc hrecvB hsRep ⟨_, hsIndTy⟩
          have hs_s₂Ind := hs_s₂ _ hsIndTy
          let p₂ := Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
            sSort cIdx hi ls₀ v₀ ps_raw fieldIdx s₂
          have hp₂Rep : CHeadRep W L Γ ρ (.proj owner field recv') p₂ :=
            .proj hres hco hdec hc hlt hfi hs₂Rep hs_s₂Ind.right hSO hgp hpt
          have hcongr := hgp.congr L.hE hpsTy hs_s₂Ind
          obtain ⟨hgB, g', hg'Rep, hp₂g⟩ :=
            (ihProj.2 L hLpr dep Γ ρ hΓ hρ hloc hrecv'B).2 p₂ hp₂Rep ⟨_, hcongr.right⟩
          have hp_g := hcongr.trans (hp₂g _ hcongr.right)
          have hAppHeadEq := Defeq.applyArgs_head_congr L.hE hΓ hp_g hT₀
          have hfa : List.Forall₂ (RepC W L Γ ρ) args args' := by
            rw [List.forall₂_iff_get]
            exact ⟨hlen, fun q hq1 _ => hargsRep q hq1⟩
          obtain ⟨hrB, r', hr'Rep, hr'Eq⟩ :=
            ihSpine.2 L hLsp dep Γ ρ g' args' hΓ hρ hloc hgB hargsB hg'Rep hfa ⟨T₀, hAppHeadEq.right⟩
          refine ⟨hrB, r', hr'Rep, fun T hT => ?_⟩
          have hHeadT := Defeq.applyArgs_head_congr L.hE hΓ hp_g hT
          exact hHeadT.trans (hr'Eq T hHeadT.right)

theorem sound_stepNative {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {a b r : CVal} {op : native.Op} {x y : Nat}
    (hkm : GenKnownMatch W g)
    (hcls : W.ClassIs n .Definition)
    (hop : W.natOp n = some op)
    (hauth : W.authorized n)
    (ihA : SoundnessMotiveP BInv W g Δ (.asNat a x))
    (ihB : SoundnessMotiveP BInv W g Δ (.asNat b y))
    (hres : NativeResult W op x y r) :
    SoundnessMotiveP BInv W g Δ (.step (.neutral (.const n us .Definition) (a :: b :: List.nil)) r) := by
  have hfoot : ∀ c, CValNames W.node r c →
      CFootprint W g (Form.inputNames W Δ
        (.step (.neutral (.const n us .Definition) (a :: b :: List.nil)) r)) c := by
    intro c hc
    cases op <;> simp only [NativeResult] at hres
    all_goals try (subst hres; cases hc)
    · split at hres
      · obtain ⟨bn, hbn, cls', _, rfl⟩ := hres
        cases hc with
        | neuHead hh => cases hh; exact .ofSpelling ⟨`Bool.true, by decide, hkm.bool_true.symm.trans hbn.1⟩
        | neuSpine hm _ => cases hm
      · obtain ⟨bn, hbn, cls', _, rfl⟩ := hres
        cases hc with
        | neuHead hh => cases hh; exact .ofSpelling ⟨`Bool.false, by decide, hkm.bool_false.symm.trans hbn.1⟩
        | neuSpine hm _ => cases hm
    · split at hres
      · obtain ⟨bn, hbn, cls', _, rfl⟩ := hres
        cases hc with
        | neuHead hh => cases hh; exact .ofSpelling ⟨`Bool.true, by decide, hkm.bool_true.symm.trans hbn.1⟩
        | neuSpine hm _ => cases hm
      · obtain ⟨bn, hbn, cls', _, rfl⟩ := hres
        cases hc with
        | neuHead hh => cases hh; exact .ofSpelling ⟨`Bool.false, by decide, hkm.bool_false.symm.trans hbn.1⟩
        | neuSpine hm _ => cases hm
  refine ⟨hfoot, ?_⟩
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  cases hvB with
  | neutral _ hargsB =>
    have haB : a.Below dep := hargsB a (by simp)
    have hbB : b.Below dep := hargsB b (by simp)
    cases heRep with
    | @neutral _ _ _ args' hhRep hlen hargsRep =>
      cases args' with | nil => simp at hlen | cons a' ar1 =>
      cases ar1 with | nil => simp at hlen | cons b' ar2 =>
      cases ar2 with | cons _ _ => simp at hlen | nil =>
      have haRep := hargsRep 0 (by simp)
      have hbRep := hargsRep 1 (by simp)
      cases hhRep with | @const _ _ _ _ rc _ h_t hresN hcoN _ hdenN =>
        obtain ⟨h0, a0, b0, Tnat0, r0, hh0, ha0, hb0, hrNat, hrBool, hEq0⟩ :=
          hL.nativeSound n op x y r _ rc hcls hop hauth hres hresN hcoN
        let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
        have hhL : denoteCoord L.E L.B rc List.nil = some (h0{ls0}) := by
          simpa using denoteCoord_instL ls0 hh0
        have hlsNil : _ = List.nil := denoteCoord_eq_nil_of_nil hdenN hhL
        subst hlsNil
        rw [hdenN] at hhL
        have htEq : h_t = h0{ls0} := Option.some.inj hhL
        have haL : litN L.E L.B (ℓ := L.ps.length) x = some (a0{ls0}) := litN_instL ls0 ha0
        have hbL : litN L.E L.B (ℓ := L.ps.length) y = some (b0{ls0}) := litN_instL ls0 hb0
        have hApp2Ty : L.E[Γ] ⊢ .app (.app h_t.wkClosed a') b' : T₀ := by simpa [applyArgs] using hT₀
        obtain ⟨Db, Bb, hApp1Ty, hbTy, _⟩ := Defeq.app_inv hApp2Ty
        obtain ⟨Da, Ba, hhTy, haTy, _⟩ := Defeq.app_inv hApp1Ty
        have hLa : WorldAgreesP BInv W g (Form.inputNames W Δ (.asNat a x)) L :=
          hL.of_sub (fun z hz => by
            rcases hz with hz | hz; exact .inl hz; exact .inr (.neuSpine (by simp) hz))
        have hLb : WorldAgreesP BInv W g (Form.inputNames W Δ (.asNat b y)) L :=
          hL.of_sub (fun z hz => by
            rcases hz with hz | hz; exact .inl hz; exact .inr (.neuSpine (by simp) hz))
        obtain ⟨ax, haxLit, haEq⟩ := ihA L hLa dep Γ ρ a' hΓ hρ hloc haB haRep ⟨Da, haTy⟩
        obtain ⟨by_, hbyLit, hbEq⟩ := ihB L hLb dep Γ ρ b' hΓ hρ hloc hbB hbRep ⟨Db, hbTy⟩
        rw [haL] at haxLit; have haxEq : a0{ls0} = ax := Option.some.inj haxLit; subst haxEq
        rw [hbL] at hbyLit; have hbyEq : b0{ls0} = by_ := Option.some.inj hbyLit; subst hbyEq
        have haEqDa := haEq Da haTy
        have hbEqDb := hbEq Db hbTy
        have hStep1 := Defeq.retype L.hE hΓ (Defeq.app_typed_congr hhTy.left haEqDa) hApp1Ty
        have hEqΓ : L.E[Γ] ⊢ .app (.app (h0{ls0}).wkClosed (a0{ls0}).wkClosed) (b0{ls0}).wkClosed ≡
            (r0{ls0}).wkClosed : (Tnat0{ls0}).wkClosed := by
          have h1 := Defeq.wkClosed_defeq (Γ := Γ) hΓ (hEq0.instLevel ls0)
          simpa [Expr.instL_app, Expr.wkClosed] using h1
        have hrB : r.Below dep := by
          cases op <;> simp only [NativeResult] at hres
          all_goals try (subst hres; exact .nat)
          · split at hres
            · obtain ⟨_, _, _, _, rfl⟩ := hres; exact .neutral .const (fun _ h => by cases h)
            · obtain ⟨_, _, _, _, rfl⟩ := hres; exact .neutral .const (fun _ h => by cases h)
          · split at hres
            · obtain ⟨_, _, _, _, rfl⟩ := hres; exact .neutral .const (fun _ h => by cases h)
            · obtain ⟨_, _, _, _, rfl⟩ := hres; exact .neutral .const (fun _ h => by cases h)
        have hrRep : RepC W L Γ ρ r (r0{ls0}).wkClosed := by
          cases op <;> simp only [NativeResult] at hres
          all_goals try (subst hres; exact RepC.nat (litN_instL ls0 (hrNat _ rfl)))
          · split at hres
            · obtain ⟨bn, _, cls', _, rfl⟩ := hres
              obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hrBool bn cls' rfl
              have hbDenL : denoteCoord L.E L.B brc List.nil = some (r0{ls0}) := by
                simpa using denoteCoord_instL ls0 hbDen
              exact repC_neutral_nil (.const hbRes hbCo .nil hbDenL)
            · obtain ⟨bn, _, cls', _, rfl⟩ := hres
              obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hrBool bn cls' rfl
              have hbDenL : denoteCoord L.E L.B brc List.nil = some (r0{ls0}) := by
                simpa using denoteCoord_instL ls0 hbDen
              exact repC_neutral_nil (.const hbRes hbCo .nil hbDenL)
          · split at hres
            · obtain ⟨bn, _, cls', _, rfl⟩ := hres
              obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hrBool bn cls' rfl
              have hbDenL : denoteCoord L.E L.B brc List.nil = some (r0{ls0}) := by
                simpa using denoteCoord_instL ls0 hbDen
              exact repC_neutral_nil (.const hbRes hbCo .nil hbDenL)
            · obtain ⟨bn, _, cls', _, rfl⟩ := hres
              obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hrBool bn cls' rfl
              have hbDenL : denoteCoord L.E L.B brc List.nil = some (r0{ls0}) := by
                simpa using denoteCoord_instL ls0 hbDen
              exact repC_neutral_nil (.const hbRes hbCo .nil hbDenL)
        refine ⟨hrB, (r0{ls0}).wkClosed, hrRep, fun T hT => ?_⟩
        have hApp2T : L.E[Γ] ⊢ .app (.app h_t.wkClosed a') b' : T := by simpa [applyArgs] using hT
        have hAppCongr := Defeq.retype L.hE hΓ (Defeq.app_typed_congr hStep1 hbEqDb) hApp2T
        rw [htEq] at hAppCongr
        have hEqT := Defeq.retype L.hE hΓ hEqΓ hAppCongr.right
        simpa [applyArgs, htEq] using hAppCongr.trans hEqT

theorem sound_stepByteSize {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {a : CVal} {bs : List UInt8}
    (hcls : W.ClassIs n .Definition)
    (hop : W.byteOp n = some .size)
    (hauth : W.authorized n)
    (ihA : SoundnessMotiveP BInv W g Δ (.whnf a (.byteArray bs))) :
    SoundnessMotiveP BInv W g Δ (.step (.neutral (.const n us .Definition) (a :: List.nil)) (.nat bs.length)) := by
  refine ⟨(fun _ hc => by cases hc), ?_⟩
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  cases hvB with
  | neutral _ hargsB =>
    have haB : a.Below dep := hargsB a (by simp)
    cases heRep with
    | @neutral _ _ _ args' hhRep hlen hargsRep =>
      cases args' with | nil => simp at hlen | cons a' ar =>
      cases ar with | cons _ _ => simp at hlen | nil =>
      have haRep := hargsRep 0 (by simp)
      cases hhRep with | @const _ _ _ _ rc _ h_t hresN hcoN _ hdenN =>
        obtain ⟨h0, b0, r0, Tnat0, hh0, hb0, hr0, hEq0⟩ :=
          hL.byteOpSound.1 n bs _ rc hcls hop hauth hresN hcoN
        let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
        have hhL : denoteCoord L.E L.B rc List.nil = some (h0{ls0}) := by
          simpa using denoteCoord_instL ls0 hh0
        have hlsNil : _ = List.nil := denoteCoord_eq_nil_of_nil hdenN hhL
        subst hlsNil
        rw [hdenN] at hhL
        have htEq : h_t = h0{ls0} := Option.some.inj hhL
        have hbL : litB L.E L.B (ℓ := L.ps.length) bs = some (b0{ls0}) := litB_instL ls0 hb0
        have hrL : litN L.E L.B (ℓ := L.ps.length) bs.length = some (r0{ls0}) := litN_instL ls0 hr0
        have hAppTy : L.E[Γ] ⊢ .app h_t.wkClosed a' : T₀ := by simpa [applyArgs] using hT₀
        obtain ⟨Da, Ba, hhTy, haTy, _⟩ := Defeq.app_inv hAppTy
        have hLa : WorldAgreesP BInv W g (Form.inputNames W Δ (.whnf a (.byteArray bs))) L :=
          hL.of_sub (fun z hz => by
            rcases hz with hz | hz; exact .inl hz; exact .inr (.neuSpine (by simp) hz))
        obtain ⟨_, b', hb'Rep, haEq⟩ := ihA.2 L hLa dep Γ ρ a' hΓ hρ hloc haB haRep ⟨Da, haTy⟩
        cases hb'Rep with | byteArray hb'Lit =>
          rw [hbL] at hb'Lit
          have hbEq : b0{ls0} = _ := Option.some.inj hb'Lit
          subst hbEq
          have haEqDa := haEq Da haTy
          have hEqΓ : L.E[Γ] ⊢ .app (h0{ls0}).wkClosed (b0{ls0}).wkClosed ≡
              (r0{ls0}).wkClosed : (Tnat0{ls0}).wkClosed := by
            have h1 := Defeq.wkClosed_defeq (Γ := Γ) hΓ (hEq0.instLevel ls0)
            simpa [Expr.instL_app, Expr.wkClosed] using h1
          refine ⟨.nat, (r0{ls0}).wkClosed, .nat hrL, fun T hT => ?_⟩
          have hAppT : L.E[Γ] ⊢ .app h_t.wkClosed a' : T := by simpa [applyArgs] using hT
          have hAppCongr := Defeq.retype L.hE hΓ (Defeq.app_typed_congr hhTy.left haEqDa) hAppT
          rw [htEq] at hAppCongr
          have hEqT := Defeq.retype L.hE hΓ hEqΓ hAppCongr.right
          simpa [applyArgs, htEq] using hAppCongr.trans hEqT

theorem sound_stepByteGet {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {a idx : CVal} {bs : List UInt8} {i : Nat}
    (hcls : W.ClassIs n .Definition)
    (hop : W.byteOp n = some .getAsNat)
    (hauth : W.authorized n)
    (ihA : SoundnessMotiveP BInv W g Δ (.whnf a (.byteArray bs)))
    (ihIdx : SoundnessMotiveP BInv W g Δ (.asNat idx i)) :
    SoundnessMotiveP BInv W g Δ
      (.step (.neutral (.const n us .Definition) (a :: idx :: List.nil))
        (.nat (if hi : i < bs.length then (bs[i]'hi).toNat else 0))) := by
  refine ⟨(fun _ hc => by cases hc), ?_⟩
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  cases hvB with
  | neutral _ hargsB =>
    have haB : a.Below dep := hargsB a (by simp)
    have hidxB : idx.Below dep := hargsB idx (by simp)
    cases heRep with
    | @neutral _ _ _ args' hhRep hlen hargsRep =>
      cases args' with | nil => simp at hlen | cons a' ar1 =>
      cases ar1 with | nil => simp at hlen | cons idx' ar2 =>
      cases ar2 with | cons _ _ => simp at hlen | nil =>
      have haRep := hargsRep 0 (by simp)
      have hidxRep := hargsRep 1 (by simp)
      cases hhRep with | @const _ _ _ _ rc _ h_t hresN hcoN _ hdenN =>
        obtain ⟨h0, b0, i0, r0, Tnat0, hh0, hb0, hi0, hr0, hEq0⟩ :=
          hL.byteOpSound.2 n bs i _ rc hcls hop hauth hresN hcoN
        let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
        have hhL : denoteCoord L.E L.B rc List.nil = some (h0{ls0}) := by
          simpa using denoteCoord_instL ls0 hh0
        have hlsNil : _ = List.nil := denoteCoord_eq_nil_of_nil hdenN hhL
        subst hlsNil
        rw [hdenN] at hhL
        have htEq : h_t = h0{ls0} := Option.some.inj hhL
        have hbL : litB L.E L.B (ℓ := L.ps.length) bs = some (b0{ls0}) := litB_instL ls0 hb0
        have hiL : litN L.E L.B (ℓ := L.ps.length) i = some (i0{ls0}) := litN_instL ls0 hi0
        have hrL : litN L.E L.B (ℓ := L.ps.length)
            (if hi : i < bs.length then (bs[i]'hi).toNat else 0) = some (r0{ls0}) :=
          litN_instL ls0 hr0
        have hApp2Ty : L.E[Γ] ⊢ .app (.app h_t.wkClosed a') idx' : T₀ := by simpa [applyArgs] using hT₀
        obtain ⟨Di, Bi, hApp1Ty, hidxTy, _⟩ := Defeq.app_inv hApp2Ty
        obtain ⟨Da, Ba, hhTy, haTy, _⟩ := Defeq.app_inv hApp1Ty
        have hLa : WorldAgreesP BInv W g (Form.inputNames W Δ (.whnf a (.byteArray bs))) L :=
          hL.of_sub (fun z hz => by
            rcases hz with hz | hz; exact .inl hz; exact .inr (.neuSpine (by simp) hz))
        have hLi : WorldAgreesP BInv W g (Form.inputNames W Δ (.asNat idx i)) L :=
          hL.of_sub (fun z hz => by
            rcases hz with hz | hz; exact .inl hz; exact .inr (.neuSpine (by simp) hz))
        obtain ⟨_, b', hb'Rep, haEq⟩ := ihA.2 L hLa dep Γ ρ a' hΓ hρ hloc haB haRep ⟨Da, haTy⟩
        obtain ⟨ix, hixLit, hidxEq⟩ := ihIdx L hLi dep Γ ρ idx' hΓ hρ hloc hidxB hidxRep ⟨Di, hidxTy⟩
        cases hb'Rep with | byteArray hb'Lit =>
          rw [hbL] at hb'Lit
          have hbEq : b0{ls0} = _ := Option.some.inj hb'Lit
          subst hbEq
          rw [hiL] at hixLit
          have hixEq : i0{ls0} = ix := Option.some.inj hixLit
          subst hixEq
          have haEqDa := haEq Da haTy
          have hidxEqDi := hidxEq Di hidxTy
          have hStep1 := Defeq.retype L.hE hΓ (Defeq.app_typed_congr hhTy.left haEqDa) hApp1Ty
          have hEqΓ : L.E[Γ] ⊢ .app (.app (h0{ls0}).wkClosed (b0{ls0}).wkClosed) (i0{ls0}).wkClosed ≡
              (r0{ls0}).wkClosed : (Tnat0{ls0}).wkClosed := by
            have h1 := Defeq.wkClosed_defeq (Γ := Γ) hΓ (hEq0.instLevel ls0)
            simpa [Expr.instL_app, Expr.wkClosed] using h1
          refine ⟨.nat, (r0{ls0}).wkClosed, .nat hrL, fun T hT => ?_⟩
          have hApp2T : L.E[Γ] ⊢ .app (.app h_t.wkClosed a') idx' : T := by simpa [applyArgs] using hT
          have hAppCongr := Defeq.retype L.hE hΓ (Defeq.app_typed_congr hStep1 hidxEqDi) hApp2T
          rw [htEq] at hAppCongr
          have hEqT := Defeq.retype L.hE hΓ hEqΓ hAppCongr.right
          simpa [applyArgs, htEq] using hAppCongr.trans hEqT

end Layered.Nbe.Sound
