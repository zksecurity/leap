import Layered.Check.Ctors
import Layered.Check.LitReplays
import Layered.Check.LitOcc
import Layered.Check.CtorFieldsWF

/-!
# Constructor certificates under another known table

The certificates `check_ctor` leaves read only literal-free inputs when the constructor type has no literal of a
gated kind and the frame's locals hold none. Then they replay under any known table that agrees with the world's
on the slots the derivation rules read outside the gated literals.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Terms
open Leap.EndStatement (arenaCell termCell)
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- What moves a certificate read in `W` with locals table `T` and frame `Δ` to the known table `k'`: the tables
agree outside the gate, and the rows and the frame's locals in `F` hold no gated literal. -/
def LitFrame (W : World) (g : LitGate) (F : Nat → Prop) (k' : nbe.Known) (T : LocalTable) (Δ : Ctx) : Prop :=
  KnownAgrees W.known k' g ∧ LitWorld W g F ∧ LitTable W g F T Δ.context

section
variable {rows : U32 → Option env.Decl} {W : World} {g : LitGate} {F : Nat → Prop} {k' : nbe.Known}
  {T : LocalTable} {Δ : Ctx}

theorem Replays.lit_form (hL : LitFrame W g F k' T Δ) {f : Form} (h : Replays W T Δ f)
    (hin : LitInputs W g F f) : Replays { W with known := k' } T Δ f ∧ LitOutputs W g F f :=
  ⟨Replays.lit_transport hL.1 hL.2.1 hL.2.2 h hin, Replays.lit_outputs hL.1 hL.2.1 hL.2.2 h hin (oframe_of_localTable T Δ)⟩

theorem ConvReplays.lit (hL : LitFrame W g F k' T Δ) {a b : CVal} (h : ConvReplays W T Δ a b)
    (ha : LitVal W g F a) (hb : LitVal W g F b) : ConvReplays { W with known := k' } T Δ a b := fun Δ' hf =>
  (h Δ' hf).imp (fun d => (Derives.lit_transport_of hL.1 hL.2.1 d (hL.2.2.ctx hf)
      (show LitInputs W g F (.conv a b) from ⟨ha, hb⟩)).2)
    (fun d => (Derives.lit_transport_of hL.1 hL.2.1 d (hL.2.2.ctx hf)
      (show LitInputs W g F (.conv b a) from ⟨hb, ha⟩)).2)

theorem ParamCert.lit (hL : LitFrame W g F k' T Δ) {en : nbe.Engine} {d p : U32} (h : ParamCert W T Δ en d p)
    (hd : LitTerm W g F d)
    (hpt : ∀ i pt o, termCell en.t.scope p.val = some (.Free i) → en.locals.val[i.val]? = some (pt, o) →
      LitTerm W g F pt) :
    ParamCert { W with known := k' } T Δ en d p := by
  obtain ⟨i, pt, o, va, vb, hc, hl, hRa, hRb, hcv⟩ := h
  obtain ⟨hRa', hva⟩ := Replays.lit_form hL hRa ⟨litEnvFor_empty _ _ _ _, hd⟩
  obtain ⟨hRb', hvb⟩ := Replays.lit_form hL hRb ⟨litEnvFor_empty _ _ _ _, hpt i pt o hc hl⟩
  exact ⟨i, pt, o, va, vb, hc, hl, hRa', hRb', ConvReplays.lit hL hcv hva hvb⟩

theorem FieldCert.lit (hL : LitFrame W g F k' T Δ) {d : U32} {ul : Lvl} (h : FieldCert W T Δ d ul)
    (hd : LitTerm W g F d) : FieldCert { W with known := k' } T Δ d ul := by
  obtain ⟨τ, u, hI, hWh, hlv⟩ := h
  obtain ⟨hI', hτ⟩ := Replays.lit_form hL hI ⟨litEnvFor_empty _ _ _ _, hd⟩
  exact ⟨τ, u, hI', (Replays.lit_form hL hWh hτ).1, hlv⟩

theorem FieldCertImp.lit (hL : LitFrame W g F k' T Δ) {d : U32} {ul : Lvl} {isImp : Bool}
    (h : FieldCertImp W T Δ d ul isImp)
    (hd : LitTerm W g F d) : FieldCertImp { W with known := k' } T Δ d ul isImp := by
  obtain ⟨τ, u, hI, hWh, hlv⟩ := h
  obtain ⟨hI', hτ⟩ := Replays.lit_form hL hI ⟨litEnvFor_empty _ _ _ _, hd⟩
  exact ⟨τ, u, hI', (Replays.lit_form hL hWh hτ).1, hlv⟩

theorem CtorArg.lit (hL : LitFrame W g F k' T Δ) {ck ck' : check.Checker} {np : Usize} {ps : Slice U32}
    {ul : Lvl} {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32} {count : Nat}
    {ra : RawTerm} {a x : U32} {q : U32 × RawTerm} {qs : List (U32 × RawTerm)} {rf rf' : alloc.vec.Vec U32}
    {sh sh' : alloc.vec.Vec (Option (U32 × Usize))}
    (h : CtorArg rows W T Δ ck ck' np ps ul f inds lvls count ra a x q qs rf rf' sh sh')
    (ha : LitTerm W g F a)
    (hpt : count < np.val → ∀ i pt o, termCell ck'.en.t.scope x.val = some (.Free i) →
      ck'.en.locals.val[i.val]? = some (pt, o) → LitTerm W g F pt) :
    CtorArg rows { W with known := k' } T Δ ck ck' np ps ul f inds lvls count ra a x q qs rf rf' sh sh' := by
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · obtain ⟨h1, h2, h3, hp⟩ := h.1 hlt
    exact ⟨h1, h2, h3, ParamCert.lit hL hp ha (hpt hlt)⟩
  · obtain ⟨hf, rest⟩ := h.2 hge
    exact ⟨FieldCertImp.lit hL hf ha, rest⟩

theorem CtorStep.lit (hL : LitFrame W g F k' T Δ) {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl}
    {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32}
    {s s' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {a x : U32}
    (hn : ∀ y, W.node y = termCell ckF.en.t.scope y.val)
    (h : CtorStep rows W T Δ ckF np ps ul f inds lvls s a x s')
    (ha : ∀ ra, RawTermDenotes (termCell ckF.en.t.scope) a ra → ¬ RawHasLit g ra ∧ ∀ i, ¬ RawFree ra i)
    (hF : ∀ q ∈ s.1, F q.1.val)
    (hpt : s.1.length < np.val → ∀ i pt o, termCell ckF.en.t.scope x.val = some (.Free i) →
      ckF.en.locals.val[i.val]? = some (pt, o) → LitTerm W g F pt) :
    CtorStep rows { W with known := k' } T Δ ckF np ps ul f inds lvls s a x s' := by
  obtain ⟨ck0, q, ra, d, h1, h2, h3, h4, h5, hra, hd, harg⟩ := h
  obtain ⟨hnl, hnf⟩ := ha ra hra
  have hargs : ∀ (g' : LitGate), ∀ y ∈ s.1.map (fun q => RawTerm.free q.1), ¬ RawHasLit g' y :=
    fun _ => RawHasLit.not_free_map (·.1) s.1
  have hdl : LitTerm W g F d := RawTermDenotes.litTerm hn hd
    (fun hl => hnl (RawHasLit.substBlock (hargs g) hl))
    (fun i hi => by
      rcases RawFree.substBlock hi with h' | ⟨y, hy, hfy⟩
      · exact absurd h' (hnf i)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        simp only [RawFree] at hfy
        subst hfy
        exact hF p hp)
  exact ⟨ck0, q, ra, d, h1, h2, h3, h4, h5, hra, hd, CtorArg.lit hL harg hdl hpt⟩

theorem CtorStep.prefix {W' : World} {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl}
    {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32}
    {s s' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {a x : U32}
    (h : CtorStep rows W' T Δ ckF np ps ul f inds lvls s a x s') : ∃ q, s'.1 = s.1 ++ [q] := by
  obtain ⟨_, q, _, _, h1, -⟩ := h
  exact ⟨q, h1⟩

theorem CtorTele.lit (hL : LitFrame W g F k' T Δ) {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl}
    {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32}
    (hn : ∀ y, W.node y = termCell ckF.en.t.scope y.val)
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32}
    (h : CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δ ckF np ps ul f inds lvls) s e xs s'' ef) :
    (∃ r, RawTermDenotes (termCell ckF.en.t.scope) e r ∧ ¬ RawHasLit g r ∧ ∀ i, ¬ RawFree r i) →
    (∀ q ∈ s''.1, F q.1.val) →
    List.Forall₂ (VarOK ckF.en.t.scope ckF.en.locals) xs (s''.1.drop s.1.length) →
    (∀ k (hk : k < s''.1.length), k < np.val → ∀ ty v, ckF.en.locals.val[(s''.1[k]'hk).1.val]? = some (ty, v) →
      LitTerm W g F ty) →
    CtorTele (termCell ckF.en.t.scope) (CtorStep rows { W with known := k' } T Δ ckF np ps ul f inds lvls)
      s e xs s'' ef ∧ ∃ t, s''.1 = s.1 ++ t := by
  induction h with
  | stop hc hnp => exact fun _ _ _ _ => ⟨.stop hc hnp, [], by simp⟩
  | @pi s0 s1 s2 e0 a b x xs0 ef0 hc hp _ ih =>
    intro hr hF hVar hpt
    obtain ⟨re, hre, hl, hfr⟩ := hr
    obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hc hre
    obtain ⟨q, hq⟩ := CtorStep.prefix hp
    have hlen2 : s0.1.length < s2.1.length := by
      have := hVar.length_eq
      simp only [List.length_cons, List.length_drop] at this
      omega
    have hdrop : s2.1.drop s0.1.length = s2.1[s0.1.length]'hlen2 :: s2.1.drop s1.1.length := by
      rw [hq, List.length_append, List.length_singleton, List.drop_eq_getElem_cons hlen2]
    rw [hdrop] at hVar
    obtain ⟨hVx, hVrest⟩ := List.forall₂_cons.mp hVar
    obtain ⟨hT', t, ht⟩ := ih ⟨rb, hrb, fun h' => hl (.inr h'), fun i hi => hfr i (.inr hi)⟩ hF hVrest hpt
    have ha : ∀ ra', RawTermDenotes (termCell ckF.en.t.scope) a ra' →
        ¬ RawHasLit g ra' ∧ ∀ i, ¬ RawFree ra' i := by
      intro ra' hra'
      cases RawTermDenotes.functional hra' hra
      exact ⟨fun h' => hl (.inl h'), fun i hi => hfr i (.inl hi)⟩
    have hF0 : ∀ q ∈ s0.1, F q.1.val := fun q' hq' => hF q' (by rw [ht, hq]; simp [hq'])
    have hpt0 : s0.1.length < np.val → ∀ i pt o, termCell ckF.en.t.scope x.val = some (.Free i) →
        ckF.en.locals.val[i.val]? = some (pt, o) → LitTerm W g F pt := by
      intro hlt i pt o hcx hloc
      obtain ⟨ty, val, hcx', hloc', -⟩ := hVx
      rw [hcx] at hcx'
      cases expr_ast.Node.Free.inj (Option.some.inj hcx')
      rw [hloc] at hloc'
      exact hpt _ hlen2 hlt pt o hloc
    exact ⟨.pi hc (CtorStep.lit hL hn hp ha hF0 hpt0) hT', q :: t, by rw [ht, hq]; simp⟩

end

/-- The locals of an ordered run whose type terms hold no gated literal and reach only earlier locals hold no
gated literal in the table, as the evaluations of their type terms. -/
theorem litTable_of_run {W : World} {g : LitGate} {k' : nbe.Known} {T : LocalTable} {Δ : Ctx}
    {en : nbe.Engine} {qs : List (U32 × RawTerm)}
    (hK : KnownAgrees W.known k' g) (hW : LitWorld W g (fun _ => False))
    (hn : ∀ x, W.node x = termCell en.t.scope x.val)
    (hopen : ∀ lid l, T Δ.context lid = some l →
      ∃ tyE, en.locals.val[l.index]? = some (tyE, l.value) ∧ Replays W T Δ (.eval CEnv.empty tyE l.ty))
    (hloc : ∀ q ∈ qs, ∃ ty, en.locals.val[q.1.val]? = some (ty, none) ∧
      RawTermDenotes (termCell en.t.scope) ty q.2)
    (hraw : ∀ k (hk : k < qs.length), ¬ RawHasLit g (qs[k]'hk).2 ∧
      ∀ i, RawFree (qs[k]'hk).2 i → ∃ j, ∃ hj : j < k, (qs[j]'(by omega)).1.val = i) :
    LitTable W g (fun i => ∃ q ∈ qs, q.1.val = i) T Δ.context := by
  let Fk : Nat → Nat → Prop := fun k i => ∃ j, ∃ hj : j < k, ∃ hjq : j < qs.length, (qs[j]'hjq).1.val = i
  have key : ∀ k (hk : k < qs.length), ∀ lid l, T Δ.context lid = some l → l.index = (qs[k]'hk).1.val →
      LitVal W g (Fk k) l.ty ∧ l.value = none := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk lid l hl hidx
      obtain ⟨tyE, hget, hev⟩ := hopen lid l hl
      obtain ⟨ty, hty, hraw'⟩ := hloc _ (List.getElem_mem hk)
      rw [hidx, hty] at hget
      obtain ⟨hte, hval⟩ := Prod.mk.inj (Option.some.inj hget)
      subst hte
      have hT : LitTable W g (Fk k) T Δ.context := by
        intro lid' l' hl' hF'
        obtain ⟨j, hj, hjq, hji⟩ := hF'
        obtain ⟨h1, h2⟩ := ih j hj hjq lid' l' hl' hji.symm
        refine ⟨h1.mono fun i ⟨j', hj', hjq', h'⟩ => ⟨j', by omega, hjq', h'⟩, fun e he => ?_⟩
        rw [h2] at he
        cases he
      have hlt : LitTerm W g (Fk k) ty := RawTermDenotes.litTerm hn hraw' (hraw k hk).1 fun i hi => by
        obtain ⟨j, hj, hji⟩ := (hraw k hk).2 i hi
        exact ⟨j, hj, by omega, hji⟩
      have hout := (Derives.lit_transport_of hK (LitWorld.mono (fun _ h => h.elim) hW) (hev _ (oframe_of_localTable T Δ))
        (hT.ctx (oframe_of_localTable T Δ))
        (show LitInputs W g (Fk k) (.eval CEnv.empty ty l.ty) from ⟨litEnvFor_empty _ _ _ _, hlt⟩)).1
      exact ⟨hout, hval.symm⟩
  intro lid l hl hF
  obtain ⟨q, hq, hqi⟩ := hF
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  obtain ⟨h1, h2⟩ := key k hk lid l hl hqi.symm
  refine ⟨h1.mono fun i ⟨j, _, hjq, h'⟩ => ⟨_, List.getElem_mem hjq, h'⟩, fun e he => ?_⟩
  rw [h2] at he
  cases he

/-- Replacing an engine's known constants changes only the known constants of its world. -/
theorem engineWorld_with_known (en : nbe.Engine) (k : nbe.Known) :
    engineWorld { en with known := k } = { engineWorld en with known := k } := rfl

/-- The field locals a constructor walk binds over a closed, literal-free type hold literal-free types that reach
only earlier binders' locals. -/
theorem CtorTele.fieldRaws {rows : U32 → Option env.Decl} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {f : inductive.Fields}
    {inds : Slice inductive.Ind} {lvls : Slice U32} {g : LitGate}
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32}
    (h : CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δ ckF np ps ul f inds lvls) s e xs s'' ef) :
    (∃ r, RawTermDenotes (termCell ckF.en.t.scope) e r ∧ ¬ RawHasLit g r ∧ ∀ i, ¬ RawFree r i) →
    ∀ k (hk : k < s''.1.length), s.1.length ≤ k → np.val ≤ k →
      ¬ RawHasLit g (s''.1[k]'hk).2 ∧
        (∀ i, RawFree (s''.1[k]'hk).2 i → ∃ j, ∃ hj : j < k, (s''.1[j]'(by omega)).1.val = i) ∧
        ∃ a1, ckF.en.locals.val[(s''.1[k]'hk).1.val]? = some (a1, none) := by
  induction h with
  | stop _ _ => intro _ k hk hle _; omega
  | @pi s0 s1 s2 e0 a b x xs0 ef0 hc hp hrest ih =>
    intro hr k hk hle hnp
    obtain ⟨re, hre, hl, hfr⟩ := hr
    obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hc hre
    obtain ⟨ck0, q, ra', d, hs1, -, -, -, -, hra', hd, harg⟩ := hp
    cases RawTermDenotes.functional hra' hra
    have hstates : ∀ s a' x' s', CtorStep rows W T Δ ckF np ps ul f inds lvls s a' x' s' → ∃ q, s'.1 = s.1 ++ [q] :=
      fun _ _ _ _ hs => by obtain ⟨_, q', _, _, hq, -⟩ := hs; exact ⟨q', hq⟩
    obtain ⟨t, ht, -⟩ := ctorTele_states_append hstates hrest
    by_cases hk1 : k = s0.1.length
    · subst hk1
      have hkq : (s2.1[s0.1.length]'hk) = q := by
        simp only [ht, hs1, List.getElem_append_left (by simp : s0.1.length < (s0.1 ++ [q]).length)]
        simp
      rw [hkq]
      obtain ⟨-, -, hloc1, ⟨g', -, -, hUn⟩, -⟩ := harg.2 hnp
      have hU := hUn.lit (g := g)
      have hargs : ∀ y ∈ s0.1.map (fun q => RawTerm.free q.1), ¬ RawHasLit g y := RawHasLit.not_free_map (·.1) s0.1
      refine ⟨fun h' => hl (.inl (RawHasLit.substBlock hargs (hU.1 h'))), fun i hi => ?_, hloc1⟩
      rcases RawFree.substBlock (hU.2 i hi) with h' | ⟨y, hy, hfy⟩
      · exact absurd h' (fun h'' => hfr i (.inl h''))
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        simp only [RawFree] at hfy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        refine ⟨j, hj, ?_⟩
        simp only [ht, hs1, List.append_assoc]
        rw [List.getElem_append_left hj]
        exact hfy
    · have hle' : s1.1.length ≤ k := by rw [hs1]; simp; omega
      exact ih ⟨rb, hrb, fun h' => hl (.inr h'), fun i hi => hfr i (.inr hi)⟩ k hk hle' hnp

/-- A constructor walk over a closed, literal-free type whose parameter binders' locals hold literal-free types
over earlier binders moves to the known table `k'`, together with the evaluations of its locals' types, in the
frame of its own binder locals. -/
theorem ctorWalk_lit {rows : U32 → Option env.Decl} {W : World} {g : LitGate} {k' : nbe.Known} {T : LocalTable}
    {Δ : Ctx} {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {f : inductive.Fields}
    {inds : Slice inductive.Ind} {lvls : Slice U32} {e ef : U32} {xs : List U32} {sF : CtorWalkState}
    (hK : KnownAgrees W.known k' g) (hW : LitWorld W g (fun _ => False))
    (hn : ∀ y, W.node y = termCell ckF.en.t.scope y.val)
    (hopen : ∀ lid l, T Δ.context lid = some l →
      ∃ tyE, ckF.en.locals.val[l.index]? = some (tyE, l.value) ∧ Replays W T Δ (.eval CEnv.empty tyE l.ty))
    (hct : CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δ ckF np ps ul f inds lvls)
      ([], alloc.vec.Vec.new U32, alloc.vec.Vec.new (Option (U32 × Usize))) e xs sF ef)
    (hOR : OpenedRun ckF.en.t.scope ckF.en.locals xs sF.1)
    (hrc : ∃ r, RawTermDenotes (termCell ckF.en.t.scope) e r ∧ ¬ RawHasLit g r ∧ ∀ i, ¬ RawFree r i)
    (hparams : ∀ k (hk : k < sF.1.length), k < np.val → ¬ RawHasLit g (sF.1[k]'hk).2 ∧
      (∀ i, RawFree (sF.1[k]'hk).2 i → ∃ j, ∃ hj : j < k, (sF.1[j]'(by omega)).1.val = i) ∧
      ∃ ty, ckF.en.locals.val[(sF.1[k]'hk).1.val]? = some (ty, none)) :
    LitFrame W g (fun i => ∃ q ∈ sF.1, q.1.val = i) k' T Δ ∧
    CtorTele (termCell ckF.en.t.scope) (CtorStep rows { W with known := k' } T Δ ckF np ps ul f inds lvls)
      ([], alloc.vec.Vec.new U32, alloc.vec.Vec.new (Option (U32 × Usize))) e xs sF ef ∧
    ∀ lid l, T Δ.context lid = some l → (∃ q ∈ sF.1, q.1.val = l.index) →
      ∃ tyE, ckF.en.locals.val[l.index]? = some (tyE, l.value) ∧
        Replays { W with known := k' } T Δ (.eval CEnv.empty tyE l.ty) := by
  let F : Nat → Prop := fun i => ∃ q ∈ sF.1, q.1.val = i
  have hraw : ∀ k (hk : k < sF.1.length), ¬ RawHasLit g (sF.1[k]'hk).2 ∧
      (∀ i, RawFree (sF.1[k]'hk).2 i → ∃ j, ∃ hj : j < k, (sF.1[j]'(by omega)).1.val = i) ∧
      ∃ ty, ckF.en.locals.val[(sF.1[k]'hk).1.val]? = some (ty, none) := by
    intro k hk
    by_cases hkn : k < np.val
    · exact hparams k hk hkn
    · obtain ⟨h1, h2, a1, h3⟩ := CtorTele.fieldRaws hct hrc k hk (Nat.zero_le _) (by omega)
      exact ⟨h1, h2, a1, h3⟩
  have hloc : ∀ q ∈ sF.1, ∃ ty, ckF.en.locals.val[q.1.val]? = some (ty, none) ∧
      RawTermDenotes (termCell ckF.en.t.scope) ty q.2 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨-, -, ty, hty⟩ := hraw k hk
    have hkx : k < xs.length := by rw [hOR.1.length_eq]; exact hk
    obtain ⟨ty', val', -, hloc', hden⟩ := hOR.1.get hkx hk
    simp only [List.get_eq_getElem] at hloc' hden
    rw [hty] at hloc'
    cases (Prod.mk.inj (Option.some.inj hloc')).1
    exact ⟨ty, hty, hden⟩
  have hT : LitTable W g F T Δ.context := litTable_of_run hK hW hn hopen hloc
    (fun k hk => ⟨(hraw k hk).1, (hraw k hk).2.1⟩)
  have hL : LitFrame W g F k' T Δ := ⟨hK, LitWorld.mono (fun _ h => h.elim) hW, hT⟩
  have hFq : ∀ q ∈ sF.1, F q.1.val := fun q hq => ⟨q, hq, rfl⟩
  have hlitTy : ∀ q ∈ sF.1, ∀ ty v, ckF.en.locals.val[q.1.val]? = some (ty, v) → LitTerm W g F ty := by
    intro q hq ty v hl
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨ty', hty', hden⟩ := hloc _ hq
    rw [hty'] at hl
    cases (Prod.mk.inj (Option.some.inj hl)).1
    exact RawTermDenotes.litTerm hn hden (hraw k hk).1 fun i hi => by
      obtain ⟨j, hj, hji⟩ := (hraw k hk).2.1 i hi
      exact ⟨_, List.getElem_mem _, hji⟩
  refine ⟨hL, (CtorTele.lit hL hn hct hrc hFq (by simpa using hOR.1)
    (fun k hk _ ty v hl => hlitTy _ (List.getElem_mem hk) ty v hl)).1, ?_⟩
  intro lid l hl hq
  obtain ⟨tyE, hget, hev⟩ := hopen lid l hl
  obtain ⟨q, hqm, hqi⟩ := hq
  refine ⟨tyE, hget, (Replays.lit_form hL hev ⟨litEnvFor_empty _ _ _ _, ?_⟩).1⟩
  rw [← hqi] at hget
  exact hlitTy q hqm tyE l.value hget

theorem world_with_known_back (W : World) (k' : nbe.Known) : { { W with known := k' } with known := W.known } = W := by
  cases W; rfl

/-- A frame that moves `W` to `k'` moves `W` at `k'` back to `W`'s table when the tables also agree the other way. -/
theorem LitFrame.back {W : World} {g : LitGate} {F : Nat → Prop} {k' : nbe.Known} {T : LocalTable} {Δ : Ctx}
    (hL : LitFrame W g F k' T Δ) (hK' : KnownAgrees k' W.known g) :
    LitFrame { W with known := k' } g F W.known T Δ :=
  ⟨hK', fun n d hd => by
      obtain ⟨h1, h2, h3⟩ := hL.2.1 n d hd
      exact ⟨LitTerm.of_node (W₁ := W) (W₂ := { W with known := k' }) rfl h1,
        fun v hints hk => LitTerm.of_node (W₁ := W) (W₂ := { W with known := k' }) rfl (h2 v hints hk),
        fun np ni nm nmin rules k ind hk r hr =>
          LitTerm.of_node (W₁ := W) (W₂ := { W with known := k' }) rfl (h3 np ni nm nmin rules k ind hk r hr)⟩,
    fun lid l hl hF => by
      obtain ⟨h1, h2⟩ := hL.2.2 lid l hl hF
      exact ⟨LitVal.of_node (W₁ := W) (W₂ := { W with known := k' }) rfl h1,
        fun e he => LitTerm.of_node (W₁ := W) (W₂ := { W with known := k' }) rfl (h2 e he)⟩⟩

/-- A field's type inference and its sort, read at `W` with the table `k'`, replay at `W` on a literal-free domain. -/
theorem replays_infer_sort_back {W : World} {g : LitGate} {F : Nat → Prop} {k' : nbe.Known} {T : LocalTable}
    {Δ : Ctx} (hL : LitFrame W g F k' T Δ) (hK' : KnownAgrees k' W.known g) {d : U32} {τ : CVal} {u : Lvl}
    (hd : LitTerm W g F d) (hI : Replays { W with known := k' } T Δ (.infer .full CEnv.empty d τ))
    (hWh : Replays { W with known := k' } T Δ (.whnf τ (.sort u))) :
    Replays W T Δ (.infer .full CEnv.empty d τ) ∧ Replays W T Δ (.whnf τ (.sort u)) := by
  have hB := hL.back hK'
  obtain ⟨hI', hτ⟩ := Replays.lit_form hB hI
    ⟨litEnvFor_empty _ _ _ _, LitTerm.of_node (W₁ := W) (W₂ := { W with known := k' }) rfl hd⟩
  rw [world_with_known_back] at hI'
  have hWh' := (Replays.lit_form hB hWh hτ).1
  rw [world_with_known_back] at hWh'
  exact ⟨hI', hWh'⟩

/-- A constructor walk binds its parameter binders to the block's parameter handles, in order. -/
theorem CtorTele.param_handles {rows : U32 → Option env.Decl} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {f : inductive.Fields}
    {inds : Slice inductive.Ind} {lvls : Slice U32}
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32}
    (h : CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δ ckF np ps ul f inds lvls) s e xs s'' ef) :
    ∀ k (hk : k < xs.length), s.1.length + k < np.val → ps.val[s.1.length + k]? = some (xs[k]'hk) := by
  induction h with
  | stop _ _ => intro k hk; simp at hk
  | @pi s0 s1 s2 e0 a b x xs0 ef0 hc hp _ ih =>
    intro k hk hlt
    obtain ⟨ck0, q, ra, d, hs1, -, -, -, -, -, -, harg⟩ := hp
    cases k with
    | zero =>
      obtain ⟨h1, -⟩ := harg.1 (by omega)
      simpa using h1
    | succ k =>
      have hl : s1.1.length = s0.1.length + 1 := by rw [hs1]; simp
      have := ih k (by simpa using hk) (by omega)
      rw [hl] at this
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- A free variable of a raw term is a free local of it. -/
theorem RawFree.freeIn : ∀ {r : RawTerm} {i : Nat}, RawFree r i → ∃ u : U32, u.val = i ∧ FreeIn u r
  | .free fv, _, h => ⟨fv, h, rfl⟩
  | .app f a, i, h | .lam f a, i, h | .pi f a, i, h => by
    rcases h with h | h
    · obtain ⟨u, hu, hf⟩ := RawFree.freeIn (r := f) h; exact ⟨u, hu, .inl hf⟩
    · obtain ⟨u, hu, hf⟩ := RawFree.freeIn (r := a) h; exact ⟨u, hu, .inr hf⟩
  | .letE t v b, i, h => by
    rcases h with h | h | h
    · obtain ⟨u, hu, hf⟩ := RawFree.freeIn (r := t) h; exact ⟨u, hu, .inl hf⟩
    · obtain ⟨u, hu, hf⟩ := RawFree.freeIn (r := v) h; exact ⟨u, hu, .inr (.inl hf)⟩
    · obtain ⟨u, hu, hf⟩ := RawFree.freeIn (r := b) h; exact ⟨u, hu, .inr (.inr hf)⟩
  | .proj _ _ s, i, h => RawFree.freeIn (r := s) h
  | .bound _, _, h | .sort _, _, h | .const .., _, h | .natLit _, _, h | .strLit _, _, h => h.elim

end Layered.Check
