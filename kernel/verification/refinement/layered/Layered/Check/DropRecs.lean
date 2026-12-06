import Layered.Check.SuppliedRows
import Layered.Check.NameScoping

/-!
# Dropping Names from a Binding Table

`verify_recs` removes the generated recursors the stream leaves out. The logical block still has them,
but the physical correspondence no longer resolves them: the binding table forgets their names, and the
fixed spellings that name them lose their support. Readings that never mention a dropped name, and
literal expansions whose support spellings are kept, read the same under the smaller table.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Metalean Metalean.Checker.Value

namespace Layered.Check

open Classical in
/-- The binding table `B` with the names `D` unresolved and the spellings `S` unsupported. -/
noncomputable def _root_.Leap.EndStatement.BindingTable.drop {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (D : U32 → Prop) (S : Lean.Name → Prop) : BindingTable E pre :=
  { B with
    resolve := fun n => if D n then none else B.resolve n
    support := fun sp => if S sp then none else B.support sp }

/-- The spellings literal expansions read their support from. -/
def litSpellings : List Lean.Name :=
  [`Nat.zero, `Nat.succ, `List.nil, `Char, `List.cons, `Char.ofNat, `String.ofList]

section
variable {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
  {D : U32 → Prop} {S : Lean.Name → Prop}

theorem drop_resolve {n : U32} (h : ¬ D n) : (B.drop D S).resolve n = B.resolve n := by
  simp [BindingTable.drop, h]

theorem litC_drop {ℓ : Nat} {k : Lean.Name} {us : List (Level ℓ)} (h : ¬ S k) :
    litC E (B.drop D S) k us = litC E B k us := by
  simp [litC, BindingTable.drop, h]
  rfl

theorem litN_drop (hS : ∀ sp ∈ litSpellings, ¬ S sp) {ℓ : Nat} :
    ∀ k, litN E (B.drop D S) (ℓ := ℓ) k = litN E B k
  | 0 => by simp only [litN]; exact litC_drop (hS _ (by simp [litSpellings]))
  | k + 1 => by
    simp only [litN]
    rw [litC_drop (hS _ (by simp [litSpellings])), litN_drop hS k]

theorem litL_drop (hS : ∀ sp ∈ litSpellings, ¬ S sp) {ℓ : Nat} :
    ∀ cs, litL E (B.drop D S) (ℓ := ℓ) cs = litL E B cs
  | [] => by
    simp only [litL]
    rw [litC_drop (hS _ (by simp [litSpellings])), litC_drop (hS _ (by simp [litSpellings]))]
  | c :: cs => by
    simp only [litL]
    rw [litC_drop (hS _ (by simp [litSpellings])), litC_drop (hS _ (by simp [litSpellings])),
      litC_drop (hS _ (by simp [litSpellings])), litN_drop hS, litL_drop hS cs]

theorem litS_drop (hS : ∀ sp ∈ litSpellings, ¬ S sp) {ℓ : Nat} (text : String) :
    litS E (B.drop D S) (ℓ := ℓ) text = litS E B text := by
  simp only [litS]
  rw [litC_drop (hS _ (by simp [litSpellings])), litL_drop hS]

theorem denoteCoord_drop {ℓ : Nat} (rc : RoleCoord (ζ := ζ)) (ls : List (Level ℓ)) :
    denoteCoord E (B.drop D S) rc ls = denoteCoord E B rc ls := rfl

end

/-- A reading whose raw term names no dropped constant reads the same under the smaller table. -/
theorem exprDenotes_drop {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {D : U32 → Prop} {S : Lean.Name → Prop} (hS : ∀ sp ∈ litSpellings, ¬ S sp)
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : LocalTele ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {e' : Expr ζ ps.length n}
    (hd : ExprDenotes E K B nodes levels ps hnd Ξ φ e e') :
    ∀ raw, RawTermDenotes nodes e raw → (∀ c, ConstIn c raw → ¬ D c) →
      ExprDenotes E K (B.drop D S) nodes levels ps hnd Ξ φ e e' := by
  induction hd with
  | bound hlt hc => exact fun _ _ _ => .bound hlt hc
  | free hc hφ => exact fun _ _ _ => .free hc hφ
  | sort hc hu => exact fun _ _ _ => .sort hc hu
  | const hc hres hco hls hdt =>
    intro raw hr hav
    have hraw := raw_inv hc hr
    simp only [RawOfNode] at hraw
    subst hraw
    exact .const hc (by rw [drop_resolve (hav _ rfl)]; exact hres) hco hls hdt
  | app hc _ _ ihf iha =>
    intro raw hr hav
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr
    exact .app hc (ihf rf hf fun c h => hav c (.inl h)) (iha ra ha fun c h => hav c (.inr h))
  | lam hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .lam hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | pi hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .pi hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | letE hc _ _ _ iht ihv ihb =>
    intro raw hr hav
    obtain ⟨rt, rv, rb, rfl, ht, hv, hb⟩ := raw_inv hc hr
    exact .letE hc (iht rt ht fun c h => hav c (.inl h)) (ihv rv hv fun c h => hav c (.inr (.inl h)))
      (ihb rb hb fun c h => hav c (.inr (.inr h)))
  | natLit hc hlit => exact fun _ _ _ => .natLit hc (by rw [litN_drop hS]; exact hlit)
  | strLit hc hlit => exact fun _ _ _ => .strLit hc (by rw [litS_drop hS]; exact hlit)
  | proj hc hres hco hdec huniq hlt hfi _ hty hK hgp ihs =>
    intro raw hr hav
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact .proj hc (by rw [drop_resolve (hav _ (.inl rfl))]; exact hres) hco hdec huniq hlt hfi
      (ihs rs hs fun c h => hav c (.inr h)) hty hK hgp

/-- Every constant a read term mentions resolves in the binding table it is read in. -/
theorem exprDenotes_constIn_resolve {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : LocalTele ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {e' : Expr ζ ps.length n}
    (hd : ExprDenotes E K B nodes levels ps hnd Ξ φ e e') :
    ∀ raw, RawTermDenotes nodes e raw → ∀ c, ConstIn c raw → ∃ occ, B.resolve c = some occ := by
  induction hd with
  | bound _ hc =>
    intro raw hr c h
    have hraw := raw_inv hc hr
    simp only [RawOfNode] at hraw
    subst hraw
    exact (h : False).elim
  | free hc _ =>
    intro raw hr c h
    have hraw := raw_inv hc hr
    simp only [RawOfNode] at hraw
    subst hraw
    exact (h : False).elim
  | sort hc _ =>
    intro raw hr c h
    have hraw := raw_inv hc hr
    simp only [RawOfNode] at hraw
    subst hraw
    exact (h : False).elim
  | const hc hres _ _ _ =>
    intro raw hr c h
    have hraw := raw_inv hc hr
    simp only [RawOfNode] at hraw
    subst hraw
    obtain rfl : _ = c := h
    exact ⟨_, hres⟩
  | app hc _ _ ihf iha =>
    intro raw hr c h
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr
    rcases h with h | h
    · exact ihf rf hf c h
    · exact iha ra ha c h
  | lam hc _ _ iht ihb =>
    intro raw hr c h
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    rcases h with h | h
    · exact iht rt ht c h
    · exact ihb rb hb c h
  | pi hc _ _ iht ihb =>
    intro raw hr c h
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    rcases h with h | h
    · exact iht rt ht c h
    · exact ihb rb hb c h
  | letE hc _ _ _ iht ihv ihb =>
    intro raw hr c h
    obtain ⟨rt, rv, rb, rfl, ht, hv, hb⟩ := raw_inv hc hr
    rcases h with h | h | h
    · exact iht rt ht c h
    · exact ihv rv hv c h
    · exact ihb rb hb c h
  | natLit hc _ =>
    intro raw hr c h
    have hraw := raw_inv hc hr
    simp only [RawOfNode] at hraw
    subst hraw
    exact (h : False).elim
  | strLit hc _ =>
    intro raw hr c h
    have hraw := raw_inv hc hr
    simp only [RawOfNode] at hraw
    subst hraw
    exact (h : False).elim
  | proj hc hres _ _ _ _ _ _ _ _ _ ihs =>
    intro raw hr c h
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    rcases h with rfl | h
    · exact ⟨_, hres⟩
    · exact ihs rs hs c h

#print axioms exprDenotes_constIn_resolve

/-- `ExprProjTeleOK` of a term naming no dropped constant holds under the smaller table. -/
theorem exprProjTeleOK_drop {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {D : U32 → Prop} {S : Lean.Name → Prop}
    {nodes : Nat → Option expr_ast.Node} {ℓ n : Nat} {e : U32} {e' : Expr ζ ℓ n}
    (hpt : ExprProjTeleOK E B nodes e e') :
    ∀ raw, RawTermDenotes nodes e raw → (∀ c, ConstIn c raw → ¬ D c) →
      ExprProjTeleOK E (B.drop D S) nodes e e' := by
  induction hpt with
  | bound hc => exact fun _ _ _ => .bound hc
  | free hc => exact fun _ _ _ => .free hc
  | sort hc => exact fun _ _ _ => .sort hc
  | const hc => exact fun _ _ _ => .const hc
  | natLit hc => exact fun _ _ _ => .natLit hc
  | strLit hc => exact fun _ _ _ => .strLit hc
  | app hc _ _ ihf iha =>
    intro raw hr hav
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr
    exact .app hc (ihf rf hf fun c h => hav c (.inl h)) (iha ra ha fun c h => hav c (.inr h))
  | lam hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .lam hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | pi hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .pi hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | letE hc _ _ _ iht ihv ihb =>
    intro raw hr hav
    obtain ⟨rt, rv, rb, rfl, ht, hv, hb⟩ := raw_inv hc hr
    exact .letE hc (iht rt ht fun c h => hav c (.inl h)) (ihv rv hv fun c h => hav c (.inr (.inl h)))
      (ihb rb hb fun c h => hav c (.inr (.inr h)))
  | proj hc hres hco hdec huniq hlt hfi _ hpt ihs =>
    intro raw hr hav
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact .proj hc (by rw [drop_resolve (hav _ (.inl rfl))]; exact hres) hco hdec huniq hlt hfi
      (ihs rs hs fun c h => hav c (.inr h)) hpt

#print axioms exprDenotes_drop
#print axioms exprProjTeleOK_drop

/-- The logical world `L` with the names `D` unresolved and the spellings `S` unsupported. -/
noncomputable def _root_.Layered.Nbe.LogicalWorld.drop (L : LogicalWorld) (D : U32 → Prop) (S : Lean.Name → Prop) : LogicalWorld :=
  { L with B := L.B.drop D S }

/-- A row reads the same once the binding table forgets names its terms and its kind never mention. -/
theorem rowReadsAsC_drop {L : LogicalWorld} {D : U32 → Prop} {S : Lean.Name → Prop}
    (hS : ∀ sp ∈ litSpellings, ¬ S sp) {d : DeclInfo} {occ : Occurrence} (h : RowReadsAsC L d occ)
    (hty : ∃ raw, RawTermDenotes L.nodes d.ty raw ∧ ∀ c, ConstIn c raw → ¬ D c)
    (hval : ∀ val hints, d.kind = .Definition val hints →
      ∃ raw, RawTermDenotes L.nodes val raw ∧ ∀ c, ConstIn c raw → ¬ D c)
    (hind : ∀ np ni ctors rec refl nst all res idx, d.kind = .Inductive np ni ctors rec refl nst all res idx →
      ∀ c ∈ ctors.val, ¬ D c)
    (hctor : ∀ ind np nf, d.kind = .Constructor ind np nf → ¬ D ind)
    (hrec : ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
      ¬ D ind ∧ ∀ r ∈ rules.val, ¬ D r.ctor ∧
        ∃ raw, RawTermDenotes L.nodes r.rhs raw ∧ ∀ c, ConstIn c raw → ¬ D c) :
    RowReadsAsC (L.drop D S) d occ := by
  obtain ⟨rc, hnd, ty₀, u, hco, hden, hpt, htyp, hcoord, hdef, hindC, hctorC, hrecC, hquot⟩ := h
  obtain ⟨rt, hrt, hav⟩ := hty
  refine ⟨rc, hnd, ty₀, u, hco, exprDenotes_drop hS hden rt hrt hav, exprProjTeleOK_drop hpt rt hrt hav, htyp,
    hcoord, fun val hints hk hsafe => ?_, fun np ni ctors rec refl nst all res idx hk => ?_,
    fun ind np nf hk => ?_, fun np ni nm nmin rules k ind hk => ?_, hquot⟩
  · obtain ⟨v₀, hv, hvp, hvt, hvc⟩ := hdef val hints hk hsafe
    obtain ⟨rv, hrv, havv⟩ := hval val hints hk
    exact ⟨v₀, exprDenotes_drop hS hv rv hrv havv, exprProjTeleOK_drop hvp rv hrv havv, hvt, hvc⟩
  · obtain ⟨ι, η, sSort, dec, h1, h2, h3, h4, h5, ⟨hct, hcs⟩, h7⟩ := hindC np ni ctors rec refl nst all res idx hk
    refine ⟨ι, η, sSort, dec, h1, h2, h3, h4, h5, ⟨hct, fun j hj => ?_⟩, h7⟩
    obtain ⟨occC, hr, hc⟩ := hcs j hj
    exact ⟨occC, (drop_resolve (B := L.B) (S := S) (hind _ _ _ _ _ _ _ _ _ hk _ (List.getElem_mem hj))).trans hr, hc⟩
  · obtain ⟨ι, η, sSort, c, occInd, h1, h2, h3⟩ := hctorC ind np nf hk
    exact ⟨ι, η, sSort, c, occInd, h1, (drop_resolve (B := L.B) (S := S) (hctor _ _ _ hk)).trans h2, h3⟩
  · obtain ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2, h3, h4, h5, h6, h7, h8, h9, hrs⟩ :=
      hrecC np ni nm nmin rules k ind hk
    obtain ⟨hindD, hrulesD⟩ := hrec np ni nm nmin rules k ind hk
    refine ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2, (drop_resolve (B := L.B) (S := S) hindD).trans h3, h4, h5, h6, h7, h8,
      h9, ?_⟩
    dsimp only at hrs ⊢
    intro r hr
    obtain ⟨c, occC, rhs₀, hnf, hres, hco', hdenR, hptR, htyR, hdefR⟩ := hrs r hr
    obtain ⟨hcD, rr, hrr, havr⟩ := hrulesD r hr
    exact ⟨c, occC, rhs₀, hnf, (drop_resolve (B := L.B) (S := S) hcD).trans hres, hco', exprDenotes_drop hS hdenR rr hrr havr,
      exprProjTeleOK_drop hptR rr hrr havr, htyR, hdefR⟩

#print axioms rowReadsAsC_drop

/-- The fixed spellings `g` resolves to a dropped name. -/
def DroppedSpelling (g : GenContextC) (D : U32 → Prop) (sp : Lean.Name) : Prop := ∃ n, g.resolve sp = some n ∧ D n

/-- The spellings the builtin and literal clauses of `WorldAgreesC` read their support from. -/
def builtinSpellings : List Lean.Name :=
  litSpellings ++ [`Nat, `Bool, `Bool.true, `Bool.false, `String]

theorem cFootprint_sub {W W' : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    (hedge : ∀ n m, CRowEdge W' n m → CRowEdge W n m) {n : U32} (h : CFootprint W' g K n) :
    CFootprint W g K n := by
  induction h with
  | ofKey hk => exact .ofKey hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ he ih => exact .step ih (hedge _ _ he)

/-- `WorldAgreesC` survives a change of rows that drops the names `D` and replaces other rows by rows of
the same safety and class reading in the smaller table as the old rows read, with the edges of the new
rows among the old ones. -/
theorem worldAgreesC_drop {W W' : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld} {D : U32 → Prop}
    (hL : WorldAgreesC W g K L)
    (hnode : W'.node = W.node) (hsrc : W'.srcLevel = W.srcLevel) (hlev : W'.level = W.level)
    (hnatOp : W'.natOp = W.natOp) (hauth : W'.authorized = W.authorized)
    (hrel : ∀ n, (D n ∧ W'.decl n = none) ∨ (¬ D n ∧ ((W.decl n = none ∧ W'.decl n = none) ∨
      ∃ d₀ d, W.decl n = some d₀ ∧ W'.decl n = some d ∧ (d.Safe ↔ d₀.Safe) ∧
        ∀ occ, L.B.resolve n = some occ → RowReadsAsC L d₀ occ →
          RowReadsAsC (L.drop D (DroppedSpelling g D)) d occ)))
    (hcls : ∀ n, ¬ D n → W'.cls n = W.cls n)
    (hedge : ∀ n m, CRowEdge W' n m → CRowEdge W n m)
    (hknown : GenKnownMatch W' g)
    (hnative : ∀ op x y r, NativeResult W' op x y r → NativeResult W op x y r)
    (hnativeName : ∀ op x y bname cls, NativeResult W' op x y (.neutral (.const bname List.nil cls) List.nil) →
      ¬ D bname)
    (hspell : ∀ sp ∈ builtinSpellings, ¬ DroppedSpelling g D sp) :
    WorldAgreesC W' g K (L.drop D (DroppedSpelling g D)) := by
  have hS : ∀ sp ∈ litSpellings, ¬ DroppedSpelling g D sp := fun sp hsp =>
    hspell sp (List.mem_append_left _ hsp)
  have hres : ∀ n, ¬ D n → (L.drop D (DroppedSpelling g D)).B.resolve n = L.B.resolve n := fun n hn =>
    drop_resolve (B := L.B) (S := DroppedSpelling g D) hn
  have hresD : ∀ n occ, (L.drop D (DroppedSpelling g D)).B.resolve n = some occ → ¬ D n ∧ L.B.resolve n = some occ :=
    fun n occ h => by
      by_cases hd : D n
      · simp [LogicalWorld.drop, BindingTable.drop, hd] at h
      · exact ⟨hd, (hres n hd).symm.trans h⟩
  have hsup : ∀ sp, ¬ DroppedSpelling g D sp →
      (L.drop D (DroppedSpelling g D)).B.support sp = L.B.support sp := fun sp hsp => by
    simp [LogicalWorld.drop, BindingTable.drop, hsp]
  have hlitC : ∀ {ℓ : Nat} (sp : Lean.Name) (us : List (Level ℓ)), sp ∈ builtinSpellings →
      litC (L.drop D (DroppedSpelling g D)).E (L.drop D (DroppedSpelling g D)).B sp us = litC L.E L.B sp us :=
    fun sp us hsp => litC_drop (B := L.B) (D := D) (hspell sp hsp)
  refine ⟨?_, ?_, ?_, ?_, hknown, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hL.propProjMotiveOK⟩
  · intro n d occ hd hocc
    obtain ⟨hnD, hocc'⟩ := hresD n occ hocc
    rcases hrel n with ⟨hD, -⟩ | ⟨-, ⟨-, hnone⟩ | ⟨d₀, d', hd₀, hd', -, htr⟩⟩
    · exact absurd hD hnD
    · rw [hnone] at hd; cases hd
    · rw [hd'] at hd; cases hd
      exact htr occ hocc' (hL.declSound n d₀ occ hd₀ hocc')
  · intro n occ hocc
    obtain ⟨hnD, hocc'⟩ := hresD n occ hocc
    obtain ⟨d₀, hd₀, hsafe₀⟩ := hL.resolveSafe n occ hocc'
    rcases hrel n with ⟨hD, -⟩ | ⟨-, ⟨hnone, -⟩ | ⟨d₁, d', hd₁, hd', hsf, -⟩⟩
    · exact absurd hD hnD
    · rw [hnone] at hd₀; cases hd₀
    · rw [hd₁] at hd₀; cases hd₀
      exact ⟨d', hd', hsf.mpr hsafe₀⟩
  · intro n d hfoot hd hsafe
    rcases hrel n with ⟨-, hnone⟩ | ⟨hnD, ⟨-, hnone⟩ | ⟨d₀, d', hd₀, hd', hsf, -⟩⟩
    · rw [hnone] at hd; cases hd
    · rw [hnone] at hd; cases hd
    · rw [hd'] at hd; cases hd
      obtain ⟨occ, hocc⟩ := hL.resolvesSafeFoot n d₀ (cFootprint_sub hedge hfoot) hd₀ (hsf.mp hsafe)
      exact ⟨occ, (hres n hnD).trans hocc⟩
  · intro sp hsp
    have hsa := hL.spellingsAgree sp hsp
    cases hg : g.resolve sp with
    | none =>
      rw [hg] at hsa
      simp only at hsa ⊢
      rw [hsup sp (fun ⟨n, hn, _⟩ => by rw [hg] at hn; cases hn)]
      exact hsa
    | some n =>
      rw [hg] at hsa
      simp only at hsa ⊢
      rcases hrel n with ⟨hD, hnone⟩ | ⟨hnD, ⟨hnone₀, hnone⟩ | ⟨d₀, d', hd₀, hd', hsf, -⟩⟩
      · rw [hnone]
        simp [LogicalWorld.drop, BindingTable.drop, DroppedSpelling, hg, hD]
      · rw [hnone]
        rw [hnone₀] at hsa
        rw [hsup sp (fun ⟨m, hm, hmD⟩ => by rw [hg] at hm; cases hm; exact hnD hmD)]
        exact hsa
      · rw [hd']
        rw [hd₀] at hsa
        have hns : ¬ DroppedSpelling g D sp := fun ⟨m, hm, hmD⟩ => by rw [hg] at hm; cases hm; exact hnD hmD
        simp only [DeclInfo.Safe] at hsf
        dsimp only at hsa ⊢
        split
        · rename_i hsafe
          have hsafe₀ := hsf.mp hsafe
          simp only [hsafe₀, and_self, ↓reduceIte] at hsa
          obtain ⟨occ, hocc, hsp'⟩ := hsa
          exact ⟨occ, (hres n hnD).trans hocc, (hsup sp hns).trans hsp'⟩
        · rename_i hsafe
          have hsafe₀ : ¬ (d₀.unsafe_ = false ∧ d₀.partial_ = false) := fun h => hsafe (hsf.mpr h)
          simp only [hsafe₀, ↓reduceIte] at hsa
          exact (hsup sp hns).trans hsa
  · intro e nd h
    rw [hnode] at h
    exact hL.nodesAgree e nd h
  · intro e nd h
    rw [hnode]
    exact hL.nodesAgreeInv e nd h
  · intro n d occ ι η sSort c hd hocc hco
    obtain ⟨hnD, hocc'⟩ := hresD n occ hocc
    rcases hrel n with ⟨hD, -⟩ | ⟨-, ⟨-, hnone⟩ | ⟨d₀, d', hd₀, hd', -, -⟩⟩
    · exact absurd hD hnD
    · rw [hnone] at hd; cases hd
    · rw [hd'] at hd; cases hd
      obtain ⟨ind, np, nf, hk⟩ := hL.ctorCoordKind n d₀ occ η sSort c hd₀ hocc' hco
      have hc := hcls n hnD
      simp only [World.cls, classOf, hd', hd₀, hk] at hc
      cases hkd : d.kind <;> rw [hkd] at hc <;> simp at hc
      · exact ⟨_, _, _, rfl⟩
      · split at hc <;> [simp at hc; (split at hc <;> [simp at hc; (split at hc <;> simp at hc)])]
  · intro l u h
    rw [hsrc] at h
    exact hL.srcLevelsAgree l u h
  · intro l u h
    rw [hlev] at h
    exact hL.levelsAgree l u h
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hL.reservedBuiltins
    have hW : ∀ n d, W'.decl n = some d → d.Safe → ∃ d₀, W.decl n = some d₀ ∧ d₀.Safe := by
      intro n d hd hs
      rcases hrel n with ⟨-, hnone⟩ | ⟨-, ⟨-, hnone⟩ | ⟨d₀, d', hd₀, hd', hsf, -⟩⟩
      · rw [hnone] at hd; cases hd
      · rw [hnone] at hd; cases hd
      · rw [hd'] at hd; cases hd; exact ⟨d₀, hd₀, hsf.mp hs⟩
    have hmem : ∀ sp, sp ∈ [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false, `String,
        `String.ofList] → sp ∈ builtinSpellings := by
      intro sp hsp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [builtinSpellings, litSpellings]
    refine ⟨fun n d hg hd hs => ?_, fun n d hg hd hs => ?_, fun n d hg hd hs => ?_, fun n d hg hd hs => ?_,
      fun ofL hofL => ?_⟩
    · obtain ⟨d₀, hd₀, hs₀⟩ := hW n d hd hs
      obtain ⟨natT, hnat, hk⟩ := h1 n d₀ hg hd₀ hs₀
      refine ⟨natT, (hlitC `Nat List.nil (hmem _ (by simp))).trans hnat, fun k => ?_⟩
      obtain ⟨t, ht, htt⟩ := hk k
      exact ⟨t, (litN_drop hS k).trans ht, htt⟩
    · obtain ⟨d₀, hd₀, hs₀⟩ := hW n d hd hs
      obtain ⟨t, ht⟩ := h2 n d₀ hg hd₀ hs₀
      exact ⟨t, (hlitC `Nat.zero List.nil (hmem _ (by simp))).trans ht⟩
    · obtain ⟨d₀, hd₀, hs₀⟩ := hW n d hd hs
      obtain ⟨t, ht⟩ := h3 n d₀ hg hd₀ hs₀
      exact ⟨t, (hlitC `Nat.succ List.nil (hmem _ (by simp))).trans ht⟩
    · obtain ⟨d₀, hd₀, hs₀⟩ := hW n d hd hs
      obtain ⟨boolT, bt, bf, hb, htr, hfl, ht1, ht2⟩ := h4 n d₀ hg hd₀ hs₀
      exact ⟨boolT, bt, bf, (hlitC `Bool List.nil (hmem _ (by simp))).trans hb,
        (hlitC `Bool.true List.nil (hmem _ (by simp))).trans htr, (hlitC `Bool.false List.nil (hmem _ (by simp))).trans hfl,
        ht1, ht2⟩
    · obtain ⟨strT, A, hstr, hty⟩ :=
        h5 ofL ((hlitC `String.ofList List.nil (hmem _ (by simp))).symm.trans hofL)
      exact ⟨strT, A, (hlitC `String List.nil (hmem _ (by simp))).trans hstr, hty⟩
  · intro cname op x y r occ rc hcl hop hau hnr hocc hco
    obtain ⟨hnD, hocc'⟩ := hresD cname occ hocc
    have hcl' : W.ClassIs cname .Definition := by
      unfold World.ClassIs at hcl ⊢
      rw [← hcls cname hnD]
      exact hcl
    obtain ⟨h', a', b', T, r', hh, ha, hb, hz, hbn, hty⟩ :=
      hL.nativeSound cname op x y r occ rc hcl' (by rw [← hnatOp]; exact hop) (by rw [← hauth]; exact hau)
        (hnative op x y r hnr) hocc' hco
    refine ⟨h', a', b', T, r', hh, (litN_drop hS x).trans ha, (litN_drop hS y).trans hb,
      fun z hzr => (litN_drop hS z).trans (hz z hzr), fun bname cls hbr => ?_, hty⟩
    obtain ⟨bocc, brc, hbo, hbc, hbd⟩ := hbn bname cls hbr
    subst hbr
    exact ⟨bocc, brc, (hres bname (hnativeName op x y bname cls hnr)).trans hbo, hbc, hbd⟩

#print axioms worldAgreesC_drop

/-- A supplied recursor row whose type and rule right-hand sides are the generated row's with its
parameters substituted by the generated ones (`LevelSubst`, as `verify_recs` certifies), whose levels
read under its own parameters, and whose terms and rule constructors name no dropped constant, reads in
the smaller table as the generated row reads with its levels instantiated at the positional renaming. -/
theorem rowReadsAsC_supplied_drop {L : LogicalWorld} {D : U32 → Prop} {S : Lean.Name → Prop}
    (hS : ∀ sp ∈ litSpellings, ¬ S sp) {d_g d_s : DeclInfo} {occ : Occurrence}
    (hg : RowReadsAsC L d_g occ) (hlen : d_g.params.length = d_s.params.length) (hnd : d_s.params.Nodup)
    (hty : ∃ raw₁ raw₂, RawTermDenotes L.nodes d_s.ty raw₁ ∧ RawTermDenotes L.nodes d_g.ty raw₂ ∧
      RawLvlMap (LevelSubst L.srcLevels d_s.params (paramLevels d_g.params)) raw₁ raw₂ ∧
      raw₁.LevelsOK (fun l => ∃ u, UnivDenotes L.srcLevels d_s.params hnd l u) ∧ ∀ c, ConstIn c raw₁ → ¬ D c)
    (hkind : ∃ (np ni nm nmin : Usize) (rules_s rules_g : alloc.vec.Vec env.Rule) (k : Bool) (ind : U32),
      d_s.kind = .Recursor np ni nm nmin rules_s k ind ∧ d_g.kind = .Recursor np ni nm nmin rules_g k ind ∧
      ¬ D ind ∧
      List.Forall₂ (fun (r_s r_g : env.Rule) => r_s.ctor = r_g.ctor ∧ r_s.nfields = r_g.nfields ∧ ¬ D r_s.ctor ∧
        ∃ raw₁ raw₂, RawTermDenotes L.nodes r_s.rhs raw₁ ∧ RawTermDenotes L.nodes r_g.rhs raw₂ ∧
          RawLvlMap (LevelSubst L.srcLevels d_s.params (paramLevels d_g.params)) raw₁ raw₂ ∧
          raw₁.LevelsOK (fun l => ∃ u, UnivDenotes L.srcLevels d_s.params hnd l u) ∧
          ∀ c, ConstIn c raw₁ → ¬ D c)
        rules_s.val rules_g.val) :
    RowReadsAsC (L.drop D S) d_s occ := by
  obtain ⟨rt₁, rt₂, hrt₁, hrt₂, hmt, hLt, havt⟩ := hty
  obtain ⟨np, ni, nm, nmin, rules_s, rules_g, k, ind, hks, hkg, hindD, hrules⟩ := hkind
  have hs := rowReadsAsC_supplied hg hlen hnd
    (fun _ l₁ l₂ u₂ hR hu₂ ⟨u₁, hu₁⟩ => by
      have h1 : u₁ = u₂{posRename hlen} := univDenotes_rename hlen hu₁ hu₂ hR
      exact h1 ▸ hu₁)
    ⟨rt₁, rt₂, hrt₁, hrt₂, hmt, hLt⟩
    ⟨np, ni, nm, nmin, rules_s, rules_g, k, ind, hks, hkg,
      hrules.imp fun _ _ ⟨h1, h2, _, r1, r2, h3, h4, h5, h6, _⟩ => ⟨h1, h2, r1, r2, h3, h4, h5, h6⟩⟩
  refine rowReadsAsC_drop hS hs ⟨rt₁, hrt₁, havt⟩ (fun _ _ hk => by rw [hks] at hk; cases hk)
    (fun _ _ _ _ _ _ _ _ _ hk => by rw [hks] at hk; cases hk) (fun _ _ _ hk => by rw [hks] at hk; cases hk)
    (fun _ _ _ _ rules _ _ hk => ?_)
  rw [hks] at hk
  cases hk
  refine ⟨hindD, fun r hr => ?_⟩
  obtain ⟨r_g, -, _, _, hcD, raw₁, -, hr1, -, -, -, hav⟩ := forall₂_left_exists hrules r hr
  exact ⟨hcD, raw₁, hr1, hav⟩

#print axioms rowReadsAsC_supplied_drop

end Layered.Check
