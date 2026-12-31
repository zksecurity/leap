module

public import LeapRefinement.Host.BodyExpand
public import LeapRefinement.Host.Repeat

/-!
# Proved read-site bounds for bodies

`Body.ReadsWithin P b` states that every site read reachable from `b`'s entry satisfies `P`. It transfers to every
finite `BodyPrefix` (including proper prefixes of non-returning calls) and to the replies consumed by a returning
`Body.eval`, and composes structurally over `lift`, `read`, `bind`, `dite`, `mutual` and `expand`.
-/

@[expose] public section

namespace Leap.Host.Occurrence

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

/-! ### Reachability and read-site bounds -/

/-- A frame reachable from a body's entry along reductions and reads. -/
inductive Body.Reaches {σ : Signature} {α : Type} (b : Body σ α) : b.Frame → Prop where
  | entry : Body.Reaches b b.entry
  | reduce {f g} : Body.Reaches b f → b.next f = .reduce g → Body.Reaches b g
  | read {f k a res} (v : σ.Reply k) : Body.Reaches b f → b.next f = .read k a res → Body.Reaches b (res v)

/-- Every read that `b` can perform from any reachable frame satisfies `P`. -/
def Body.ReadsWithin {σ : Signature} {α : Type} (P : σ.Site → Prop) (b : Body σ α) : Prop :=
  ∀ f k a res, Body.Reaches b f → b.next f = .read k a res → P k

/-- A frame reachable from a local member's entry along reductions, reads, and recursive calls. -/
inductive MBody.Reaches {σ : Signature} {I : Type} {In Out : I → Type} {α : Type}
    (m : MBody σ I In Out α) : m.Frame → Prop where
  | entry : MBody.Reaches m m.entry
  | reduce {f g} : MBody.Reaches m f → m.next f = .reduce g → MBody.Reaches m g
  | read {f k a res} (v : σ.Reply k) : MBody.Reaches m f → m.next f = .read k a res → MBody.Reaches m (res v)
  | call {f j a res} (v : Out j) : MBody.Reaches m f → m.next f = .call j a res → MBody.Reaches m (res v)

/-- Every read that a local member `m` can perform from any reachable frame satisfies `P`. -/
def MBody.ReadsWithin {σ : Signature} {I : Type} {In Out : I → Type} {α : Type}
    (P : σ.Site → Prop) (m : MBody σ I In Out α) : Prop :=
  ∀ f k a res, MBody.Reaches m f → m.next f = .read k a res → P k

/-! ### List conjunction for generated core tables -/

/-- Conjunction of `P` across a concrete list of sites. -/
def AllP {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: l => P a ∧ AllP P l

theorem AllP.iff {α : Type} {P : α → Prop} {l : List α} : AllP P l ↔ ∀ x ∈ l, P x := by
  induction l with
  | nil => simp [AllP]
  | cons a l ih =>
    simp only [AllP, List.mem_cons, forall_eq_or_imp, ih]

theorem AllP.of_forall {α : Type} {P : α → Prop} {l : List α} (h : ∀ x ∈ l, P x) : AllP P l :=
  AllP.iff.mpr h

theorem AllP.to_forall {α : Type} {P : α → Prop} {l : List α} (h : AllP P l) : ∀ x ∈ l, P x :=
  AllP.iff.mp h

theorem AllP.nil {α : Type} {P : α → Prop} : AllP P [] := trivial

theorem AllP.cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : AllP P l) :
    AllP P (a :: l) := ⟨ha, hl⟩

theorem AllP.head {α : Type} {P : α → Prop} {a : α} {l : List α} (h : AllP P (a :: l)) : P a := h.1

theorem AllP.tail {α : Type} {P : α → Prop} {a : α} {l : List α} (h : AllP P (a :: l)) : AllP P l := h.2

/-! ### Bridges to prefixes and evaluations -/

/-- A bound on the actual argument of each request, including requests without replies. -/
def Body.RequestsWithin {σ : Signature} {α : Type}
    (P : (k : σ.Site) → σ.Arg k → Prop) (b : Body σ α) : Prop :=
  ∀ f k a res, Body.Reaches b f → b.next f = .read k a res → P k a

private theorem BodyPrefix.reaches_and_within {α : Type} {P : (k : Generated.Site) → Generated.Arg k → Prop}
    {b : Body Generated.signature α} (hb : b.RequestsWithin P) {i j : CursorState b.Frame} {evs : List BindEvent}
    (hp : BodyPrefix b i evs j) (hi : b.Reaches i.frame) :
    b.Reaches j.frame ∧ (∀ t k a, .enter t k a ∈ evs → P k a) ∧ (∀ r, .leave r ∈ evs → P r.site r.arg) := by
  induction hp with
  | stop => exact ⟨hi, fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | reduce atBind _ ih =>
    exact ih (Body.Reaches.reduce hi atBind)
  | @enter f k a res t xs final atBind _ ih =>
    have hk : P k a := hb f k a res hi atBind
    obtain ⟨hj, hent, hlv⟩ := ih hi
    refine ⟨hj, ?_, ?_⟩
    · intro t' k' a' hm
      rcases List.mem_cons.mp hm with h | h
      · cases h; exact hk
      · exact hent t' k' a' h
    · intro r hm
      rcases List.mem_cons.mp hm with h | h
      · cases h
      · exact hlv r h
  | @leave f k a res t v xs final atBind _ ih =>
    have hk : P k a := hb f k a res hi atBind
    obtain ⟨hj, hent, hlv⟩ := ih (Body.Reaches.read v hi atBind)
    refine ⟨hj, ?_, ?_⟩
    · intro t' k' a' hm
      rcases List.mem_cons.mp hm with h | h
      · cases h
      · exact hent t' k' a' h
    · intro r hm
      rcases List.mem_cons.mp hm with h | h
      · cases h; exact hk
      · exact hlv r h

theorem Body.RequestsWithin.enters {α : Type} {P : (k : Generated.Site) → Generated.Arg k → Prop}
    {b : Body Generated.signature α} (h : b.RequestsWithin P)
    {evs : List BindEvent} {final : CursorState b.Frame}
    (hp : BodyPrefix b (.running b.entry) evs final) :
    ∀ t k a, .enter t k a ∈ evs → P k a :=
  (BodyPrefix.reaches_and_within h hp .entry).2.1

/-- Every event in a finite prefix from `b.entry` (including unfinished calls) has its site accepted by `P`. -/
theorem Body.ReadsWithin.prefix {α : Type} {P : Generated.Site → Prop}
    {b : Body Generated.signature α} (h : b.ReadsWithin P)
    {evs : List BindEvent} {final : CursorState b.Frame}
    (hp : BodyPrefix b (.running b.entry) evs final) :
    (∀ t k a, .enter t k a ∈ evs → P k) ∧ (∀ r, .leave r ∈ evs → P r.site) :=
  (BodyPrefix.reaches_and_within (P := fun k _ => P k) h hp .entry).2

private theorem Body.eval_consumed_from {σ : Signature} {α : Type} {P : σ.Site → Prop}
    {b : Body σ α} (hb : b.ReadsWithin P) :
    ∀ f q v mid, b.eval f q = ok (v, mid) → b.Reaches f →
      ∃ pre, q = pre ++ mid ∧ ∀ r ∈ pre, P r.site := by
  have key : ∀ f q v mid, repeatCore b.step f q = ok (v, mid) → b.Reaches f →
      ∃ pre, q = pre ++ mid ∧ ∀ r ∈ pre, P r.site := by
    partial_induct repeatCore
    intro loop ih f q v mid run hreach
    obtain ⟨⟨op, q₁⟩, hstep, rest⟩ := bind_eq_ok run
    unfold Body.step at hstep
    cases hnx : b.next f with
    | reduce f' =>
      rw [hnx] at hstep
      simp only [pureCore, Result.ok_injective.eq_iff, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      exact ih f' q v mid rest (Body.Reaches.reduce hreach hnx)
    | read k a res =>
      rw [hnx] at hstep
      obtain ⟨reply, htake, hok⟩ := bind_eq_ok hstep
      obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).mp htake
      have hok := Result.ok_injective hok
      cases hok
      obtain ⟨pre, hq, hpre⟩ := ih (res reply.1) reply.2 v mid rest (Body.Reaches.read reply.1 hreach hnx)
      refine ⟨⟨k, a, reply.1, t⟩ :: pre, by rw [hq]; rfl, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hb f k a res hreach hnx
      · exact hpre r hr
    | done out =>
      rw [hnx] at hstep
      simp only [pureCore, Result.ok_injective.eq_iff, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have := Result.ok_injective rest
      cases this
      exact ⟨[], rfl, fun _ h => nomatch h⟩
    | fail e => rw [hnx] at hstep; simp at hstep
    | diverge => rw [hnx] at hstep; simp at hstep
    | unwind e => rw [hnx] at hstep; simp at hstep
    | abort e => rw [hnx] at hstep; simp at hstep
  exact key

/-- Every reply consumed by a returning `Body.eval` satisfies `P`. -/
theorem Body.ReadsWithin.eval_consumed {σ : Signature} {α : Type} {P : σ.Site → Prop}
    {b : Body σ α} (h : b.ReadsWithin P) {q mid : Cursor σ} {v : α}
    (heval : b.eval b.entry q = ok (v, mid)) :
    ∃ pre, q = pre ++ mid ∧ ∀ r ∈ pre, P r.site :=
  Body.eval_consumed_from h b.entry q v mid heval .entry

/-! ### Composition rules for `Body.ReadsWithin` -/

section BodyRules

variable {σ τ : Signature} {α β : Type}

theorem Body.ReadsWithin.mono {P Q : σ.Site → Prop} {b : Body σ α}
    (hPQ : ∀ s, P s → Q s) (hb : b.ReadsWithin P) : b.ReadsWithin Q :=
  fun f k a res hr hn => hPQ k (hb f k a res hr hn)

theorem Body.ReadsWithin.lift {P : σ.Site → Prop} (v : Result α) :
    (Body.lift (σ := σ) v).ReadsWithin P := by
  intro f k a res _ hn
  cases v using Result.cases with
  | ret out => simp [Body.lift, Result.match.ok] at hn
  | vis i _ => cases i; simp [Body.lift, Result.match.vis] at hn
  | div => simp [Body.lift, Result.match.div] at hn

theorem Body.ReadsWithin.read {P : σ.Site → Prop} {k : σ.Site} (hk : P k) (a : σ.Arg k) :
    (Body.read k a).ReadsWithin P := by
  intro f k' a' res _ hn
  cases f with
  | none =>
    simp only [Body.read, Next.read.injEq] at hn
    obtain ⟨rfl, -⟩ := hn
    exact hk
  | some _ => simp [Body.read] at hn

theorem Body.ReadsWithin.done_const {P : σ.Site → Prop} (v : α) :
    (Body.mk (σ := σ) Unit () fun _ => .done v).ReadsWithin P := by
  intro _ _ _ _ _ hn
  cases hn

theorem Body.ReadsWithin.bool_read {P : σ.Site → Prop} {k : σ.Site} (hk : P k) (a : σ.Arg k) (v : α) :
    (Body.mk (σ := σ) Bool false fun f => if f then .done v else .read k a fun _ => true).ReadsWithin P := by
  intro f k' a' res _ hn
  cases f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Next.read.injEq] at hn
    obtain ⟨rfl, -⟩ := hn
    exact hk
  | true => simp at hn

private theorem Body.Reaches.bind_inv {b₁ : Body σ α} {b₂ : α → Body σ β} {f : (b₁.bind b₂).Frame}
    (h : (b₁.bind b₂).Reaches f) :
    match f with
    | .inl f₁ => b₁.Reaches f₁
    | .inr ⟨v, f₂⟩ => (∃ g, b₁.next g = .done v) ∧ (b₂ v).Reaches f₂ := by
  induction h with
  | entry => exact .entry
  | @reduce f g _ hnx ih =>
    cases f with
    | inl f₁ =>
      change (b₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (b₂ v).entry⟩)) = .reduce g at hnx
      cases h₁ : b₁.next f₁ with
      | reduce f₁' => rw [h₁] at hnx; cases hnx; exact Body.Reaches.reduce ih h₁
      | done v => rw [h₁] at hnx; cases hnx; exact ⟨⟨f₁, h₁⟩, .entry⟩
      | _ => rw [h₁] at hnx; cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((b₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .reduce g at hnx
      cases h₂ : (b₂ v).next f₂ with
      | reduce f₂' => rw [h₂] at hnx; cases hnx; exact ⟨ih.1, Body.Reaches.reduce ih.2 h₂⟩
      | _ => rw [h₂] at hnx; cases hnx
  | @read f k a res w _ hnx ih =>
    cases f with
    | inl f₁ =>
      change (b₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (b₂ v).entry⟩)) = .read k a res at hnx
      cases h₁ : b₁.next f₁ with
      | read k' a' res' => rw [h₁] at hnx; cases hnx; exact Body.Reaches.read w ih h₁
      | _ => rw [h₁] at hnx; cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((b₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .read k a res at hnx
      cases h₂ : (b₂ v).next f₂ with
      | read k' a' res' => rw [h₂] at hnx; cases hnx; exact ⟨ih.1, Body.Reaches.read w ih.2 h₂⟩
      | _ => rw [h₂] at hnx; cases hnx

theorem Body.RequestsWithin.bind_done {P : (k : σ.Site) → σ.Arg k → Prop} {b₁ : Body σ α} {b₂ : α → Body σ β}
    (h₁ : b₁.RequestsWithin P) (h₂ : ∀ v, (∃ g, b₁.next g = .done v) → (b₂ v).RequestsWithin P) : (b₁.bind b₂).RequestsWithin P := by
  intro f k a res hreach hnx
  have hinv := Body.Reaches.bind_inv hreach
  cases f with
  | inl f₁ =>
    change (b₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (b₂ v).entry⟩)) = .read k a res at hnx
    cases hn₁ : b₁.next f₁ with
    | read k' a' res' => rw [hn₁] at hnx; cases hnx; exact h₁ f₁ k a res' hinv hn₁
    | _ => rw [hn₁] at hnx; cases hnx
  | inr p =>
    obtain ⟨v, f₂⟩ := p
    change ((b₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .read k a res at hnx
    cases hn₂ : (b₂ v).next f₂ with
    | read k' a' res' => rw [hn₂] at hnx; cases hnx; exact h₂ v hinv.1 f₂ k a res' hinv.2 hn₂
    | _ => rw [hn₂] at hnx; cases hnx

theorem Body.ReadsWithin.bind_done {P : σ.Site → Prop} {b₁ : Body σ α} {b₂ : α → Body σ β}
    (h₁ : b₁.ReadsWithin P) (h₂ : ∀ v, (∃ g, b₁.next g = .done v) → (b₂ v).ReadsWithin P) : (b₁.bind b₂).ReadsWithin P :=
  Body.RequestsWithin.bind_done (P := fun k _ => P k) h₁ h₂

theorem Body.ReadsWithin.bind {P : σ.Site → Prop} {b₁ : Body σ α} {b₂ : α → Body σ β}
    (h₁ : b₁.ReadsWithin P) (h₂ : ∀ v, (b₂ v).ReadsWithin P) : (b₁.bind b₂).ReadsWithin P :=
  h₁.bind_done fun v _ => h₂ v

/-- Only the actual value of a lifted success can select a continuation, including on an unfinished prefix. -/
theorem Body.ReadsWithin.bind_lift_ok {P : σ.Site → Prop} {v : α} {b : α → Body σ β}
    (h : (b v).ReadsWithin P) : ((Body.lift (ok v)).bind b).ReadsWithin P := by
  refine Body.ReadsWithin.bind_done (Body.ReadsWithin.lift (ok v)) ?_
  rintro w ⟨g, hw⟩
  simp only [Body.lift, Result.match.ok, Next.done.injEq] at hw
  subst w
  exact h

theorem Body.ReadsWithin.dite {P : σ.Site → Prop} {c : Prop} [Decidable c]
    {t : c → Body σ α} {e : ¬c → Body σ α}
    (ht : ∀ h, (t h).ReadsWithin P) (he : ∀ h, (e h).ReadsWithin P) :
    (_root_.dite c t e).ReadsWithin P := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]; exact ht h
  · simp only [h, ↓reduceDIte]; exact he h

theorem Body.Reaches.expand_inv {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)} {f : (b.expand op).Frame}
    (h : (b.expand op).Reaches f) :
    match f with
    | .caller f₀ => b.Reaches f₀
    | .inOp k a res g => (∃ f₀, b.Reaches f₀ ∧ b.next f₀ = .read k a res) ∧ (op k a).Reaches g := by
  induction h with
  | entry => exact .entry
  | @reduce f g _ hnx ih =>
    cases f with
    | caller f₀ =>
      simp only [Body.expand] at hnx
      cases h₀ : b.next f₀ with
      | reduce f' => rw [h₀] at hnx; cases hnx; exact Body.Reaches.reduce ih h₀
      | read k a res => rw [h₀] at hnx; cases hnx; exact ⟨⟨f₀, ih, h₀⟩, .entry⟩
      | _ => simp [h₀] at hnx
    | inOp k a res g₀ =>
      simp only [Body.expand] at hnx
      cases h₁ : (op k a).next g₀ with
      | reduce g' => rw [h₁] at hnx; cases hnx; exact ⟨ih.1, Body.Reaches.reduce ih.2 h₁⟩
      | done v =>
        rw [h₁] at hnx; cases hnx
        obtain ⟨f₀, hf₀, hr₀⟩ := ih.1
        exact Body.Reaches.read v hf₀ hr₀
      | _ => simp [h₁] at hnx
  | @read f k' a' res' w _ hnx ih =>
    cases f with
    | caller f₀ =>
      simp only [Body.expand] at hnx
      cases h₀ : b.next f₀ <;> simp [h₀] at hnx
    | inOp k a res g₀ =>
      simp only [Body.expand] at hnx
      cases h₁ : (op k a).next g₀ with
      | read k'' a'' res'' =>
        rw [h₁] at hnx; cases hnx
        exact ⟨ih.1, Body.Reaches.read w ih.2 h₁⟩
      | _ => simp [h₁] at hnx

theorem Body.ReadsWithin.expand {Q : σ.Site → Prop} {P : τ.Site → Prop}
    {b : Body σ α} {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    (hb : b.ReadsWithin Q) (hop : ∀ k a, Q k → (op k a).ReadsWithin P) :
    (b.expand op).ReadsWithin P := by
  intro f k' a' res' hreach hnx
  have hinv := Body.Reaches.expand_inv hreach
  cases f with
  | caller f₀ =>
    simp only [Body.expand] at hnx
    cases h₀ : b.next f₀ <;> simp [h₀] at hnx
  | inOp k a res g₀ =>
    simp only [Body.expand] at hnx
    cases h₁ : (op k a).next g₀ with
    | read k'' a'' res'' =>
      rw [h₁] at hnx; cases hnx
      obtain ⟨⟨f₀, hf₀, hr₀⟩, hg₀⟩ := hinv
      exact hop k a (hb f₀ k a res hf₀ hr₀) g₀ k' a' res'' hg₀ h₁
    | _ => simp [h₁] at hnx

end BodyRules

/-! ### Composition rules for `MBody.ReadsWithin` and `Body.mutual` -/

section MBodyRules

variable {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}

theorem MBody.ReadsWithin.mono {P Q : σ.Site → Prop} {m : MBody σ I In Out α}
    (hPQ : ∀ s, P s → Q s) (hm : m.ReadsWithin P) : m.ReadsWithin Q :=
  fun f k a res hr hn => hPQ k (hm f k a res hr hn)

private theorem MBody.Reaches.ofBody_inv {b : Body σ α} {f : (MBody.ofBody (I := I) (In := In) (Out := Out) b).Frame}
    (h : (MBody.ofBody (I := I) (In := In) (Out := Out) b).Reaches f) : b.Reaches f := by
  induction h with
  | entry => exact .entry
  | @reduce f g _ hnx ih =>
    change (b.next f).toMNext = .reduce g at hnx
    cases h₀ : b.next f with
    | reduce f' => rw [h₀] at hnx; cases hnx; exact Body.Reaches.reduce ih h₀
    | _ => rw [h₀] at hnx; cases hnx
  | @read f k a res v _ hnx ih =>
    change (b.next f).toMNext = .read k a res at hnx
    cases h₀ : b.next f with
    | read k' a' res' => rw [h₀] at hnx; cases hnx; exact Body.Reaches.read v ih h₀
    | _ => rw [h₀] at hnx; cases hnx
  | @call f j a res v _ hnx _ =>
    change (b.next f).toMNext = .call j a res at hnx
    cases h₀ : b.next f <;> rw [h₀] at hnx <;> cases hnx

theorem MBody.ReadsWithin.ofBody {P : σ.Site → Prop} {b : Body σ α} (hb : b.ReadsWithin P) :
    (MBody.ofBody (I := I) (In := In) (Out := Out) b).ReadsWithin P := by
  intro f k a res hr hn
  change (b.next f).toMNext = .read k a res at hn
  cases h₀ : b.next f with
  | read k' a' res' =>
    rw [h₀] at hn; cases hn
    exact hb f k a res (MBody.Reaches.ofBody_inv hr) h₀
  | _ => rw [h₀] at hn; cases hn

theorem MBody.ReadsWithin.lift {P : σ.Site → Prop} (v : Result α) :
    (MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) v).ReadsWithin P :=
  MBody.ReadsWithin.ofBody (Body.ReadsWithin.lift v)

theorem MBody.ReadsWithin.read {P : σ.Site → Prop} {k : σ.Site} (hk : P k) (a : σ.Arg k) :
    (MBody.read (I := I) (In := In) (Out := Out) k a).ReadsWithin P :=
  MBody.ReadsWithin.ofBody (Body.ReadsWithin.read hk a)

theorem MBody.ReadsWithin.call {P : σ.Site → Prop} (j : I) (a : In j) :
    (MBody.call (σ := σ) (Out := Out) j a).ReadsWithin P := by
  intro f k arg res _ hn
  cases f <;> simp [MBody.call] at hn

private theorem MBody.Reaches.bind_inv {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β}
    {f : (m₁.bind m₂).Frame} (h : (m₁.bind m₂).Reaches f) :
    match f with
    | .inl f₁ => m₁.Reaches f₁
    | .inr ⟨v, f₂⟩ => (m₂ v).Reaches f₂ := by
  induction h with
  | entry => exact .entry
  | @reduce f g _ hnx ih =>
    cases f with
    | inl f₁ =>
      change (m₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (m₂ v).entry⟩)) = .reduce g at hnx
      cases h₁ : m₁.next f₁ with
      | reduce f₁' => rw [h₁] at hnx; cases hnx; exact MBody.Reaches.reduce ih h₁
      | done v => rw [h₁] at hnx; cases hnx; exact .entry
      | _ => rw [h₁] at hnx; cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((m₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .reduce g at hnx
      cases h₂ : (m₂ v).next f₂ with
      | reduce f₂' => rw [h₂] at hnx; cases hnx; exact MBody.Reaches.reduce ih h₂
      | _ => rw [h₂] at hnx; cases hnx
  | @read f k a res w _ hnx ih =>
    cases f with
    | inl f₁ =>
      change (m₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (m₂ v).entry⟩)) = .read k a res at hnx
      cases h₁ : m₁.next f₁ with
      | read k' a' res' => rw [h₁] at hnx; cases hnx; exact MBody.Reaches.read w ih h₁
      | _ => rw [h₁] at hnx; cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((m₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .read k a res at hnx
      cases h₂ : (m₂ v).next f₂ with
      | read k' a' res' => rw [h₂] at hnx; cases hnx; exact MBody.Reaches.read w ih h₂
      | _ => rw [h₂] at hnx; cases hnx
  | @call f j a res w _ hnx ih =>
    cases f with
    | inl f₁ =>
      change (m₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (m₂ v).entry⟩)) = .call j a res at hnx
      cases h₁ : m₁.next f₁ with
      | call j' a' res' => rw [h₁] at hnx; cases hnx; exact MBody.Reaches.call w ih h₁
      | _ => rw [h₁] at hnx; cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((m₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .call j a res at hnx
      cases h₂ : (m₂ v).next f₂ with
      | call j' a' res' => rw [h₂] at hnx; cases hnx; exact MBody.Reaches.call w ih h₂
      | _ => rw [h₂] at hnx; cases hnx

theorem MBody.ReadsWithin.bind {P : σ.Site → Prop} {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β}
    (h₁ : m₁.ReadsWithin P) (h₂ : ∀ v, (m₂ v).ReadsWithin P) : (m₁.bind m₂).ReadsWithin P := by
  intro f k a res hreach hnx
  have hinv := MBody.Reaches.bind_inv hreach
  cases f with
  | inl f₁ =>
    change (m₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (m₂ v).entry⟩)) = .read k a res at hnx
    cases hn₁ : m₁.next f₁ with
    | read k' a' res' => rw [hn₁] at hnx; cases hnx; exact h₁ f₁ k a res' hinv hn₁
    | _ => rw [hn₁] at hnx; cases hnx
  | inr p =>
    obtain ⟨v, f₂⟩ := p
    change ((m₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .read k a res at hnx
    cases hn₂ : (m₂ v).next f₂ with
    | read k' a' res' => rw [hn₂] at hnx; cases hnx; exact h₂ v f₂ k a res' hinv hn₂
    | _ => rw [hn₂] at hnx; cases hnx

theorem MBody.ReadsWithin.dite {P : σ.Site → Prop} {c : Prop} [Decidable c]
    {t : c → MBody σ I In Out α} {e : ¬c → MBody σ I In Out α}
    (ht : ∀ h, (t h).ReadsWithin P) (he : ∀ h, (e h).ReadsWithin P) :
    (_root_.dite c t e).ReadsWithin P := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]; exact ht h
  · simp only [h, ↓reduceDIte]; exact he h

private def Cont.Reaches {M : ∀ i, In i → MBody σ I In Out (Out i)} {i₀ : I} :
    ∀ {c : I}, Cont M i₀ c → Prop
  | _, .nil => True
  | _, .cons (caller := caller) (arg := arg) res tail =>
    (∀ v, (M caller arg).Reaches (res v)) ∧ Cont.Reaches tail

private theorem Body.Reaches.mutual_inv {M : ∀ i, In i → MBody σ I In Out (Out i)} {i₀ : I} {x₀ : In i₀}
    {f : (Body.mutual M i₀ x₀).Frame} (h : (Body.mutual M i₀ x₀).Reaches f) :
    (M f.cur f.arg).Reaches f.frame ∧ Cont.Reaches f.cont := by
  induction h with
  | entry => exact ⟨.entry, trivial⟩
  | @reduce f g _ hnx ih =>
    obtain ⟨cur, arg, fr, cont⟩ := f
    obtain ⟨hfr, hcont⟩ := ih
    simp only [Body.mutual] at hnx
    cases h₀ : (M cur arg).next fr with
    | reduce f' => rw [h₀] at hnx; cases hnx; exact ⟨MBody.Reaches.reduce hfr h₀, hcont⟩
    | call j a' res =>
      rw [h₀] at hnx; cases hnx
      exact ⟨.entry, ⟨fun v => MBody.Reaches.call v hfr h₀, hcont⟩⟩
    | done v =>
      rw [h₀] at hnx
      cases cont with
      | nil => simp at hnx
      | cons res tail =>
        cases hnx
        exact ⟨hcont.1 v, hcont.2⟩
    | _ => simp [h₀] at hnx
  | @read f k a res w _ hnx ih =>
    obtain ⟨cur, arg, fr, cont⟩ := f
    obtain ⟨hfr, hcont⟩ := ih
    simp only [Body.mutual] at hnx
    cases h₀ : (M cur arg).next fr with
    | read s a' res' =>
      rw [h₀] at hnx; cases hnx
      exact ⟨MBody.Reaches.read w hfr h₀, hcont⟩
    | done v =>
      simp only [h₀] at hnx
      cases cont <;> simp at hnx
    | _ => simp [h₀] at hnx

theorem Body.ReadsWithin.block {P : σ.Site → Prop}
    {M : ∀ i, In i → MBody σ I In Out (Out i)}
    (h : ∀ i x, (M i x).ReadsWithin P) (i₀ : I) (x₀ : In i₀) :
    (Body.mutual M i₀ x₀).ReadsWithin P := by
  intro f k a res hreach hnx
  obtain ⟨cur, arg, fr, cont⟩ := f
  obtain ⟨hfr, _⟩ := Body.Reaches.mutual_inv hreach
  simp only [Body.mutual] at hnx
  cases h₀ : (M cur arg).next fr with
  | read s a' res' =>
    rw [h₀] at hnx; cases hnx
    exact h cur arg fr k a res' hfr h₀
  | done v =>
    simp only [h₀] at hnx
    cases cont <;> simp at hnx
  | _ => simp [h₀] at hnx

end MBodyRules

end Leap.Host.Occurrence
