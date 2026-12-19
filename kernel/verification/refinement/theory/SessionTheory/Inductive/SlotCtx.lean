module

public import SessionTheory.Inductive.HeadRules

@[expose] public section

/-!
# A Slot Context for a Finite Set of Roles (L0)

Over a well-formed predecessor and block, every finite set of roles closed under the roles its heads
depend on (`depClosure`) has a slot context: the roles listed by rank (`slotList`), each a variable of the
slot context (`slotAt`) typed at the reading of its head type behind the earlier ones (`slotCtx`). The
context is well formed and types every role of the set (`slotCtx_ok`, `slotOK_slotCtx`).
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value Leap.EndStatement

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}

noncomputable local instance : DecidableEq (Slot ι ℓ) := Classical.decEq _

/-- A context of the extension well formed at a rule set with only formation rules at the new head reads as
a well-formed extension of any slot context that types a finite set of permitted roles. -/
theorem ctx_slots_sound {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    (hK : ∀ k, K.allow .here k → k = .indDF ∨ k = .ctorDF ∨ k = .recrDF)
    {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) :
    ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, Permitted K I x) ∧
      ∀ {N : Nat} (Ω : Ctx ζ₀ ℓ 0 N) (sl : Slot ι ℓ → Expr ζ₀ ℓ N), E₀[Ω] ⊢ ok →
        (∀ x ∈ S, SlotOK E₀ I Ω sl x) → E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ ok := by
  induction Γ with
  | nil => exact ⟨∅, by simp, fun Ω sl hΩ _ => by simpa [slotInterpCtx] using hΩ⟩
  | snoc Γ t ih =>
    obtain ⟨S₁, hP₁, hR₁⟩ := ih h.init
    obtain ⟨u, ht⟩ := h.last
    obtain ⟨S₂, hP₂, hB₂⟩ := slots_sound hK ht
    refine ⟨S₁ ∪ S₂, fun x hx => ?_, fun Ω sl hΩ hsl => ?_⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact hP₁ x hx
      · exact hP₂ x hx
    have hΓ := hR₁ Ω sl hΩ fun x hx => hsl x (Finset.mem_union_left _ hx)
    have ht' := hB₂ Ω sl hΓ fun x hx => hsl x (Finset.mem_union_right _ hx)
    rw [slotInterp_sort] at ht'
    exact hΓ.snoc ⟨_, ht'⟩

/-- The η-closed head type of a role. -/
def headPi (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (x : Slot ι ℓ) : Expr (ζ₀.snoc (.inductive ι)) ℓ 0 :=
  (slotSpec E₀ I x).tele.pi (slotSpec E₀ I x).ret

/-- The reading of a role's head telescope and return type behind any slot context typing `D`. -/
def HeadReads (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (D : Finset (Slot ι ℓ)) (x : Slot ι ℓ) : Prop :=
  ∀ {N : Nat} (Ω : Ctx ζ₀ ℓ 0 N) (sl : Slot ι ℓ → Expr ζ₀ ℓ N), E₀[Ω] ⊢ ok →
    (∀ y ∈ D, SlotOK E₀ I Ω sl y) →
    E₀[Ω ++ slotInterpCtx Level.param sl (slotSpec E₀ I x).tele] ⊢ ok ∧
    E₀[Ω ++ slotInterpCtx Level.param sl (slotSpec E₀ I x).tele] ⊢
      slotInterp Level.param sl (slotSpec E₀ I x).ret typ

/-- A role's head type reads behind a finite set of roles of lower rank, which contains its occurring roles. -/
theorem exists_deps (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) (x : Slot ι ℓ) :
    ∃ D : Finset (Slot ι ℓ), (∀ y ∈ D, Permitted (headRules (ζ₀ := ζ₀) x) I y) ∧ HeadReads E₀ I D x ∧
      (headPi E₀ I x).SlotsIn (· ∈ D) := by
  obtain ⟨htele, u, hret⟩ := headType_wf hE₀ hI x
  obtain ⟨S₁, hP₁, hR₁⟩ := ctx_slots_sound (headRules_formation x) htele
  obtain ⟨S₂, hP₂, hB₂⟩ := slots_sound (headRules_formation x) hret
  have hpi : (headPi E₀ I x).SlotsIn (Permitted (headRules (ζ₀ := ζ₀) x) I) :=
    Expr.SlotsIn.pi (ctx_slotsIn_permitted htele) (slotsIn_permitted hret).1
  obtain ⟨S₃, hP₃, hS₃⟩ := hpi.finite
  refine ⟨S₁ ∪ S₂ ∪ S₃, fun y hy => ?_, fun Ω sl hΩ hsl => ?_, hS₃.mono fun y hy => by simp [hy]⟩
  · simp only [Finset.mem_union] at hy
    rcases hy with (hy | hy) | hy
    · exact hP₁ y hy
    · exact hP₂ y hy
    · exact hP₃ y hy
  have hctx := hR₁ Ω sl hΩ fun y hy => hsl y (by simp [hy])
  refine ⟨hctx, ⟨u, ?_⟩⟩
  have hret' := hB₂ Ω sl hctx fun y hy => hsl y (by simp [hy])
  rwa [slotInterp_sort] at hret'

/-- The chosen roles a role's head type depends on. -/
noncomputable def deps (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) (x : Slot ι ℓ) : Finset (Slot ι ℓ) :=
  (exists_deps hE₀ hI x).choose

section Deps

variable (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I)

theorem deps_permitted {x y : Slot ι ℓ} (hy : y ∈ deps hE₀ hI x) : Permitted (headRules (ζ₀ := ζ₀) x) I y :=
  (exists_deps hE₀ hI x).choose_spec.1 y hy

theorem deps_rank {x y : Slot ι ℓ} (hy : y ∈ deps hE₀ hI x) : y.rank < x.rank :=
  permitted_headRules_rank (deps_permitted hE₀ hI hy)

theorem deps_reads (x : Slot ι ℓ) : HeadReads E₀ I (deps hE₀ hI x) x :=
  (exists_deps hE₀ hI x).choose_spec.2.1

theorem deps_slotsIn (x : Slot ι ℓ) : (headPi E₀ I x).SlotsIn (· ∈ deps hE₀ hI x) :=
  (exists_deps hE₀ hI x).choose_spec.2.2

/-- A set of roles with the roles their heads depend on, twice over. -/
noncomputable def depClosure (S : Finset (Slot ι ℓ)) : Finset (Slot ι ℓ) :=
  S ∪ S.biUnion (deps hE₀ hI) ∪ (S.biUnion (deps hE₀ hI)).biUnion (deps hE₀ hI)

theorem subset_depClosure (S : Finset (Slot ι ℓ)) : S ⊆ depClosure hE₀ hI S := by
  intro x hx; simp [depClosure, hx]

theorem Slot.rank_le_two (x : Slot ι ℓ) : x.rank ≤ 2 := by
  cases x <;> simp [Slot.rank]

theorem deps_subset_depClosure (S : Finset (Slot ι ℓ)) {x : Slot ι ℓ} (hx : x ∈ depClosure hE₀ hI S) :
    deps hE₀ hI x ⊆ depClosure hE₀ hI S := by
  intro y hy
  simp only [depClosure, Finset.mem_union, Finset.mem_biUnion] at hx ⊢
  rcases hx with (hx | ⟨w, hw, hx⟩) | ⟨z, ⟨w, hw, hz⟩, hx⟩
  · exact .inl (.inr ⟨x, hx, hy⟩)
  · exact .inr ⟨x, ⟨w, hw, hx⟩, hy⟩
  · have h₁ := deps_rank hE₀ hI hy
    have h₂ := deps_rank hE₀ hI hx
    have h₃ := deps_rank hE₀ hI hz
    have h₄ := Slot.rank_le_two w
    omega

/-- Roles a permitted role's head depends on are permitted at a rule set containing the family rule and
allowing constructors wherever it allows the recursor. -/
theorem permitted_of_deps {K : HeadRuleSet (ζ₀.snoc (.inductive ι))} (hKle : HeadRuleSet.noRec.Le K)
    (hRC : K.allow .here .recrDF → K.allow .here .ctorDF) {x y : Slot ι ℓ} (hx : Permitted K I x)
    (hy : y ∈ deps hE₀ hI x) : Permitted K I y := by
  have h := deps_permitted hE₀ hI hy
  cases x <;> cases y <;> simp only [Permitted, headRules, olderRules, HeadRuleSet.noRec, stageCRules] at h hx ⊢
  all_goals first
    | exact hKle .here .indDF rfl
    | exact hRC hx.1
    | simp_all

theorem permitted_depClosure {K : HeadRuleSet (ζ₀.snoc (.inductive ι))} (hKle : HeadRuleSet.noRec.Le K)
    (hRC : K.allow .here .recrDF → K.allow .here .ctorDF) {S : Finset (Slot ι ℓ)}
    (hS : ∀ x ∈ S, Permitted K I x) : ∀ x ∈ depClosure hE₀ hI S, Permitted K I x := by
  intro y hy
  simp only [depClosure, Finset.mem_union, Finset.mem_biUnion] at hy
  rcases hy with (hy | ⟨w, hw, hy⟩) | ⟨z, ⟨w, hw, hz⟩, hy⟩
  · exact hS y hy
  · exact permitted_of_deps hE₀ hI hKle hRC (hS w hw) hy
  · exact permitted_of_deps hE₀ hI hKle hRC (permitted_of_deps hE₀ hI hKle hRC (hS w hw) hz) hy

end Deps

/-- The roles of a finite set listed by rank. -/
noncomputable def slotList (S : Finset (Slot ι ℓ)) : List (Slot ι ℓ) :=
  S.toList.filter (·.rank = 0) ++ (S.toList.filter (·.rank = 1) ++ S.toList.filter (·.rank = 2))

section SlotList

variable (S : Finset (Slot ι ℓ))

theorem mem_slotList {x : Slot ι ℓ} : x ∈ slotList S ↔ x ∈ S := by
  have := Slot.rank_le_two x
  simp only [slotList, List.mem_append, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
  constructor
  · rintro ((⟨h, -⟩) | (⟨h, -⟩) | (⟨h, -⟩)) <;> exact h
  · intro h
    rcases (by omega : x.rank = 0 ∨ x.rank = 1 ∨ x.rank = 2) with h' | h' | h' <;> simp [h, h']

theorem slotList_nodup : (slotList S).Nodup := by
  have hn := S.nodup_toList
  refine List.Nodup.append (hn.filter _) (List.Nodup.append (hn.filter _) (hn.filter _) ?_) ?_
  · intro x hx₁ hx₂
    simp only [List.mem_filter, decide_eq_true_eq] at hx₁ hx₂
    omega
  · intro x hx₁ hx₂
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hx₁ hx₂
    omega

theorem idxOf_slotList_lt {x : Slot ι ℓ} (hx : x ∈ S) : (slotList S).idxOf x < (slotList S).length :=
  List.idxOf_lt_length_of_mem ((mem_slotList S).mpr hx)

theorem idxOf_slotList_lt_of_rank {x y : Slot ι ℓ} (hy : y ∈ S) (h : y.rank < x.rank) :
    (slotList S).idxOf y < (slotList S).idxOf x := by
  have hx2 := Slot.rank_le_two x
  set A := S.toList.filter (·.rank = 0)
  set B := S.toList.filter (·.rank = 1)
  set C := S.toList.filter (·.rank = 2)
  have hmA : ∀ z, z ∈ A ↔ z ∈ S ∧ z.rank = 0 := by intro z; simp [A]
  have hmB : ∀ z, z ∈ B ↔ z ∈ S ∧ z.rank = 1 := by intro z; simp [B]
  have hmC : ∀ z, z ∈ C ↔ z ∈ S ∧ z.rank = 2 := by intro z; simp [C]
  change (A ++ (B ++ C)).idxOf y < (A ++ (B ++ C)).idxOf x
  have hxA : x ∉ A := fun h' => by have := ((hmA x).mp h').2; omega
  rw [List.idxOf_append_of_notMem hxA]
  by_cases hyA : y ∈ A
  · rw [List.idxOf_append_of_mem hyA]
    have := List.idxOf_lt_length_of_mem hyA
    omega
  · have hy1 : y.rank = 1 := by
      have : ¬ y.rank = 0 := fun h' => hyA ((hmA y).mpr ⟨hy, h'⟩)
      omega
    rw [List.idxOf_append_of_notMem hyA, List.idxOf_append_of_mem ((hmB y).mpr ⟨hy, hy1⟩)]
    have hxB : x ∉ B := fun h' => by have := ((hmB x).mp h').2; omega
    rw [List.idxOf_append_of_notMem hxB]
    have := List.idxOf_lt_length_of_mem ((hmB y).mpr ⟨hy, hy1⟩)
    omega

theorem getElem_slotList_idxOf {x : Slot ι ℓ} (hx : x ∈ S) :
    (slotList S)[(slotList S).idxOf x]'(idxOf_slotList_lt S hx) = x :=
  List.getElem_idxOf (idxOf_slotList_lt S hx)

theorem idxOf_slotList_getElem (k : Nat) (hk : k < (slotList S).length) :
    (slotList S).idxOf (slotList S)[k] = k :=
  (slotList_nodup S).idxOf_getElem k hk

theorem getElem_slotList_mem (k : Nat) (hk : k < (slotList S).length) : (slotList S)[k] ∈ S :=
  (mem_slotList S).mp (List.getElem_mem hk)

end SlotList

/-- The slot variable of a listed role behind the first `k` entries, and a closed sort otherwise. -/
noncomputable def slotAt (L : List (Slot ι ℓ)) (k : Nat) (y : Slot ι ℓ) : Expr ζ₀ ℓ k :=
  if h : L.idxOf y < k then .var ⟨L.idxOf y, h⟩ else .sort .zero

/-- The `k`-th entry of the slot context: the reading of the `k`-th role's head type behind the earlier ones. -/
noncomputable def slotEntry (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (L : List (Slot ι ℓ)) (k : Nat) : Expr ζ₀ ℓ k :=
  match L[k]? with
  | some x => slotInterp Level.param (slotAt L k) (headPi E₀ I x)
  | none => .sort .zero

/-- The slot context of the first `k` listed roles. -/
noncomputable def slotCtx (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (L : List (Slot ι ℓ)) : (k : Nat) → Ctx ζ₀ ℓ 0 k
  | 0 => .nil
  | k + 1 => (slotCtx E₀ I L k).snoc (slotEntry E₀ I L k)

theorem slotCtx_entry (L : List (Slot ι ℓ)) {k p : Nat} (hp : p < k) :
    (slotCtx E₀ I L k).entry (Nat.zero_le p) hp = slotEntry E₀ I L p := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : p = k
    · subst h; simp [slotCtx]
    · simp only [slotCtx]
      rw [Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]
      exact ih (by omega)

theorem slotEntry_of_getElem (L : List (Slot ι ℓ)) {k : Nat} (hk : k < L.length) :
    slotEntry E₀ I L k = slotInterp Level.param (slotAt L k) (headPi E₀ I L[k]) := by
  simp [slotEntry, List.getElem?_eq_getElem hk]

theorem prefRen_zero {N₁ N₂ : Nat} (ρ : Ren N₁ N₂) : prefRen ρ 0 = ρ := by
  funext v
  apply Fin.ext
  simp [prefRen]

section Build

variable (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) (S : Finset (Slot ι ℓ))

/-- In a set closed under head dependencies, the reading of a listed role's head type behind the slot
context agrees with the slot context's entry for it. -/
theorem slotCtx_get (hS : ∀ x ∈ S, deps hE₀ hI x ⊆ S) {k : Nat} {x : Slot ι ℓ} (hx : x ∈ S)
    (hk : (slotList S).idxOf x < k) :
    (slotCtx E₀ I (slotList S) k).get ⟨(slotList S).idxOf x, hk⟩ =
      slotInterp Level.param (slotAt (slotList S) k) (headPi E₀ I x) := by
  set p := (slotList S).idxOf x
  have hpL : p < (slotList S).length := idxOf_slotList_lt S hx
  rw [Ctx.get_eq_entry_rename _ _ p hk rfl, slotCtx_entry _ hk, slotEntry_of_getElem _ hpL]
  have hget : (slotList S)[p] = x := getElem_slotList_idxOf S hx
  rw [hget]
  have hagree := slotInterp_agree_on Level.param (fun v : Var p => v.castLE hk.le) (slotAt (slotList S) p)
    (slotAt (slotList S) k) (P := (· ∈ deps hE₀ hI x)) (fun z hz => ?_) (deps_slotsIn hE₀ hI x)
  · rw [hagree, prefRen_zero]
  · have hzS := hS x hx hz
    have hlt := idxOf_slotList_lt_of_rank S hzS (deps_rank hE₀ hI hz)
    simp only [Slot.instL_param, slotAt, show (slotList S).idxOf z < p from hlt,
      show (slotList S).idxOf z < k by omega, dite_true]
    rfl

/-- Over a well formed slot context of the first `k` listed roles, every listed role among them is typed. -/
theorem slotOK_slotCtx_of (hS : ∀ x ∈ S, deps hE₀ hI x ⊆ S) {k : Nat}
    (hΩ : E₀[slotCtx E₀ I (slotList S) k] ⊢ ok) :
    ∀ x ∈ S, (slotList S).idxOf x < k → SlotOK E₀ I (slotCtx E₀ I (slotList S) k) (slotAt (slotList S) k) x := by
  intro x
  induction hr : x.rank using Nat.strong_induction_on generalizing x with
  | _ r ih =>
    intro hx hk
    have hdeps : ∀ y ∈ deps hE₀ hI x, SlotOK E₀ I (slotCtx E₀ I (slotList S) k) (slotAt (slotList S) k) y := by
      intro y hy
      have hyS := hS x hx hy
      have hlt := idxOf_slotList_lt_of_rank S hyS (deps_rank hE₀ hI hy)
      exact ih y.rank (hr ▸ deps_rank hE₀ hI hy) y rfl hyS (by omega)
    obtain ⟨hctx, hret⟩ := deps_reads hE₀ hI x _ _ hΩ hdeps
    refine ⟨hctx, hret, ?_⟩
    have hv := hΩ.var ⟨(slotList S).idxOf x, hk⟩
    rw [slotCtx_get hE₀ hI S hS hx hk, headPi, slotInterp_pi] at hv
    simpa [slotAt, hk] using hv

/-- The slot context of a set closed under head dependencies is well formed. -/
theorem slotCtx_ok (hS : ∀ x ∈ S, deps hE₀ hI x ⊆ S) :
    ∀ k ≤ (slotList S).length, E₀[slotCtx E₀ I (slotList S) k] ⊢ ok := by
  intro k
  induction k with
  | zero => intro _; exact Tele.Forall.nil
  | succ k ih =>
    intro hk
    have hΩ := ih (by omega)
    have hkL : k < (slotList S).length := by omega
    set x := (slotList S)[k]
    have hxS : x ∈ S := getElem_slotList_mem S k hkL
    have hpos : (slotList S).idxOf x = k := idxOf_slotList_getElem S k hkL
    have hdeps : ∀ y ∈ deps hE₀ hI x, SlotOK E₀ I (slotCtx E₀ I (slotList S) k) (slotAt (slotList S) k) y := by
      intro y hy
      have hyS := hS x hxS hy
      have hlt := idxOf_slotList_lt_of_rank S hyS (deps_rank hE₀ hI hy)
      exact slotOK_slotCtx_of hE₀ hI S hS hΩ y hyS (by omega)
    obtain ⟨hctx, u, hret⟩ := deps_reads hE₀ hI x _ _ hΩ hdeps
    obtain ⟨l₁, hpi⟩ := Ctx.pi_isType hctx hret
    refine hΩ.snoc ⟨l₁, ?_⟩
    rw [slotEntry_of_getElem _ hkL, headPi, slotInterp_pi]
    exact hpi

/-- The slot context of a set closed under head dependencies types every role of the set. -/
theorem slotOK_slotCtx (hS : ∀ x ∈ S, deps hE₀ hI x ⊆ S) :
    ∀ x ∈ S, SlotOK E₀ I (slotCtx E₀ I (slotList S) (slotList S).length)
      (slotAt (slotList S) (slotList S).length) x :=
  fun x hx => slotOK_slotCtx_of hE₀ hI S hS (slotCtx_ok hE₀ hI S hS _ le_rfl) x hx (idxOf_slotList_lt S hx)

end Build

end Leap.SessionTheory
