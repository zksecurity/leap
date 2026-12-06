module

public import LeapRefinement.Levels.Compare
import all Init.Data.List.Control

/-!
# Universe comparison, positivity, scope, and substitution loop refinement

Pin-independent and `EndStatement`-independent proofs connecting `Kernel.verified_universe`,
`Kernel.term.Universes.level_eq`, `Kernel.verified_level_scope.allowed`, and
`Kernel.verified_level_subst.{lookup,identity}` directly to `Leap.Refinement.Terms.{RawUnivDenotes,
UnivDenotes, SafeScopedUniv}` and `Metalean.Level` (`Level.eval`, `≤`, `=`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result Metalean Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Leap.Refinement.Levels

/-! ### Valuation bridge for `RawUnivDenotes` and `UnivDenotes` -/

/-- Lift a `Metalean.Level` parameter valuation `ν : Fin ps.length → Nat` to a handle-indexed
valuation `U32 → Nat` over a duplicate-free parameter list `ps`. -/
def paramVal (ps : List U32) (ν : Fin ps.length → Nat) (p : U32) : Nat :=
  match ps.idxOf? p with
  | none => 0
  | some k => if hk : k < ps.length then ν ⟨k, hk⟩ else 0

theorem paramVal_getElem {ps : List U32} (hnodup : ps.Nodup) (ν : Fin ps.length → Nat)
    (i : Fin ps.length) : paramVal ps ν ps[i] = ν i := by
  unfold paramVal
  have hidx : ps.idxOf? ps[i] = some i.val := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨i.isLt, rfl, ?_⟩
    intro j hj heq
    have h1 := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
  rw [hidx]
  simp [i.isLt]

/-- `RawUnivDenotes` agrees with `ValueReads` at every `Metalean.Level` valuation `ν`. -/
theorem RawUnivDenotes.value {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {a : U32} {r : RawLevel ps.length}
    (h : RawUnivDenotes (arenaCell source) ps hnodup a r) (ν : Fin ps.length → Nat) :
    ValueReads source (paramVal ps ν) a (r.eval ν) := by
  induction h with
  | zero hi => exact .zero hi
  | @param l p i hi hp =>
    rw [RawLevel.eval_param, ← paramVal_getElem hnodup ν i, hp]
    exact .param hi
  | succ hi _ ih => exact .succ hi ih
  | max hi _ _ ih₁ ih₂ => exact .max hi ih₁ ih₂
  | imax hi _ _ ih₁ ih₂ =>
    simpa only [RawLevel.eval_imax, Nat.imax] using ValueReads.imax hi ih₁ ih₂

/-- `UnivDenotes` agrees with `ValueReads` at every `Metalean.Level` valuation `ν`. -/
theorem UnivDenotes.value {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {a : U32} {u : Level ps.length}
    (h : UnivDenotes (arenaCell source) ps hnodup a u) (ν : Fin ps.length → Nat) :
    ValueReads source (paramVal ps ν) a (u.eval ν) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact RawUnivDenotes.value hr ν

/-! ### Comparison, inequality, and equality soundness (`EntryPoints.lean`) -/

/-- Ordered natural readings under a normalization branch assignment. -/
def CompareValid (source : Kernel.verified_arena.Arena Kernel.level_ast.Univ) (a b : U32)
    (cs : List (U32 × Bool)) : Prop :=
  ∀ ρ n m, ValueReads source (assignment cs ρ) a n →
    ValueReads source (assignment cs ρ) b m → n ≤ m

private theorem compare_split {source a b cs p}
    (f : Slice (U32 × Bool) → Result Bool)
    (ih : ∀ cs, f cs = ok true → CompareValid source a b cs.val)
    (hp : decision cs.val p = none)
    (h : (do
      let z ← Kernel.verified_universe.extend cs p false
      match z with
      | none => ok false
      | some zero => do
        let r ← f (alloc.vec.Vec.deref zero)
        if r then do
          let s ← Kernel.verified_universe.extend cs p true
          match s with
          | none => ok false
          | some pos => f (alloc.vec.Vec.deref pos)
        else ok false) = ok true) : CompareValid source a b cs.val := by
  obtain ⟨zero, hz, h⟩ := bind_eq_ok h
  cases zero with
  | none => simp at h
  | some zero =>
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | false => simp at h
    | true =>
      obtain ⟨pos, hp', h⟩ := bind_eq_ok h
      cases pos with
      | none => simp at h
      | some pos =>
        have hzero := ih _ hr
        have hpos := ih _ h
        have hz' := extend_spec hz
        have hp'' := extend_spec hp'
        simp only [alloc.vec.Vec.deref, Slice.from_val, hz', hp''] at hzero hpos
        intro ρ n m hn hm
        rcases assignment_cases hp ρ with ⟨ψ, he⟩ | ⟨ψ, he⟩
        · exact hzero ψ n m (he.symm ▸ hn) (he.symm ▸ hm)
        · exact hpos ψ n m (he.symm ▸ hn) (he.symm ▸ hm)

/-- Returning `true` from `verified_universe.compare` is sound at every natural branch valuation. -/
theorem compare_sound (source : Kernel.verified_arena.Arena Kernel.level_ast.Univ) (a b : U32)
    (hw : InMemoryArenaWF source) :
    ∀ cs, Kernel.verified_universe.compare source a b cs = ok true →
      CompareValid source a b cs.val := by
  partial_induct Kernel.verified_universe.compare
  intro f ih cs h
  dsimp only at h
  split at h
  · next he =>
    subst b
    intro ρ n m hn hm
    exact Nat.le_of_eq (hn.functional hm)
  · obtain ⟨left, hl, h⟩ := bind_eq_ok h
    have hl' := normalize_spec source cs hw a left hl
    cases left with
    | none => simp at h
    | some left =>
      obtain ⟨right, hr, h⟩ := bind_eq_ok h
      have hr' := normalize_spec source cs hw b right hr
      cases right with
      | none => simp at h
      | some right =>
        cases left with
        | Err p =>
          simp only [bind_ok] at h
          exact compare_split f ih hl' h
        | Ok lhs =>
          cases right with
          | Err p =>
            simp only [bind_ok] at h
            exact compare_split f ih hr' h
          | Ok rhs =>
            simp only [Aeneas.Std.bind_assoc, bind_ok] at h
            obtain ⟨answer, ha, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            intro ρ n m hn hm
            have hv := polynomial_le_sound ha ρ
            rw [hl'.2.2 ρ n hn, hr'.2.2 ρ m hm] at hv
            exact hv

/-- `verified_universe.less_or_equal` returning `true` implies `u ≤ v` in `Metalean.Level`. -/
theorem less_or_equal_sound {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {a b : U32} {u v : Level ps.length}
    (hw : InMemoryArenaWF source)
    (hu : UnivDenotes (arenaCell source) ps hnodup a u)
    (hv : UnivDenotes (arenaCell source) ps hnodup b v)
    (h : Kernel.verified_universe.less_or_equal source a b = ok true) :
    u ≤ v := by
  have hc := compare_sound source a b hw _ h
  intro ν
  have hempty : assignment [] (paramVal ps ν) = paramVal ps ν := by funext p; rfl
  apply hc (paramVal ps ν) _ _
  · simpa [alloc.vec.Vec.deref, hempty] using UnivDenotes.value hu ν
  · simpa [alloc.vec.Vec.deref, hempty] using UnivDenotes.value hv ν

/-- `verified_universe.equivalent` returning `true` implies exact equality `u = v` in `Metalean.Level`. -/
theorem equivalent_sound {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {a b : U32} {u v : Level ps.length}
    (hw : InMemoryArenaWF source)
    (hu : UnivDenotes (arenaCell source) ps hnodup a u)
    (hv : UnivDenotes (arenaCell source) ps hnodup b v)
    (h : Kernel.verified_universe.equivalent source a b = ok true) :
    u = v := by
  unfold Kernel.verified_universe.equivalent at h
  obtain ⟨answer, ha, h⟩ := bind_eq_ok h
  cases answer with
  | false => simp at h
  | true =>
    exact le_antisymm (less_or_equal_sound hw hu hv ha) (less_or_equal_sound hw hv hu h)

/-- `universe.Terms.level_eq` returning `true` implies `u = v` in `Metalean.Level`. -/
theorem terms_level_eq_sound {t : Kernel.term.Terms}
    {ps : List U32} {hnodup : ps.Nodup} {a b : U32} {u v : Level ps.length}
    (hw : InMemoryArenaWF t.u.levels)
    (hu : UnivDenotes (arenaCell t.u.levels) ps hnodup a u)
    (hv : UnivDenotes (arenaCell t.u.levels) ps hnodup b v)
    (h : Kernel.universe.Terms.level_eq t a b = ok true) :
    u = v :=
  equivalent_sound hw hu hv h

/-! ### Positivity and zero characterization (`Positive.lean`, `PositiveDecision.lean`, `Zero.lean`) -/

/-- Topological child-before-parent ordering for a universe arena. -/
def UnivNodeEarlier (node : Kernel.level_ast.Univ) (i : Nat) : Prop :=
  match node with
  | .Succ a => a.val < i
  | .Max a b | .IMax a b => a.val < i ∧ b.val < i
  | _ => True

/-- Every occupied universe node only references strictly earlier arena indices. -/
def LevelArenaEarlier (source : Kernel.verified_arena.Arena Kernel.level_ast.Univ) : Prop :=
  ∀ i node, arenaCell source i = some node → UnivNodeEarlier node i

/-- `verified_universe.definitely_positive` returning `true` implies `0 < u.eval ν` at every valuation. -/
theorem definitely_positive_sound {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {a : U32} {u : Level ps.length}
    (hw : InMemoryArenaWF source)
    (hu : UnivDenotes (arenaCell source) ps hnodup a u)
    (h : Kernel.verified_universe.definitely_positive source a = ok true) :
    ∀ ν, 0 < u.eval ν := by
  obtain ⟨r, hr, rfl⟩ := hu
  induction hr with
  | zero hi =>
    rw [Kernel.verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    simp at h
  | param hi _ =>
    rw [Kernel.verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    simp at h
  | succ _ _ _ =>
    intro ν
    exact Nat.succ_pos _
  | @max l a b ra rb hi _ _ ih₁ ih₂ =>
    rw [Kernel.verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    dsimp only at h
    split at h <;> try (simp at h)
    split at h <;> try (simp at h)
    obtain ⟨left, hl, h⟩ := bind_eq_ok h
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨right, hh, h⟩ := bind_eq_ok h
      have he := Result.ok_injective h
      subst right
      intro ν
      have hpos : 0 < rb.eval ν := ih₂ hh ν
      change 0 < max (ra.eval ν) (rb.eval ν)
      omega
    · intro ν
      have hpos : 0 < ra.eval ν := ih₁ hl ν
      change 0 < max (ra.eval ν) (rb.eval ν)
      omega
  | @imax l a b ra rb hi _ _ _ ih₂ =>
    rw [Kernel.verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    dsimp only at h
    split at h <;> try (simp at h)
    split at h <;> try (simp at h)
    intro ν
    have hp : 0 < rb.eval ν := ih₂ h ν
    change 0 < Nat.imax (ra.eval ν) (rb.eval ν)
    simp only [Nat.imax]
    split
    · omega
    · change 0 < max (ra.eval ν) (rb.eval ν); omega

/-- In a topologically ordered universe arena, `definitely_positive = ok false` implies `u` vanishes
at the all-zero valuation, refuting universal positivity. -/
theorem definitely_not_positive_zero {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {a : U32} {u : Level ps.length}
    (hw : InMemoryArenaWF source) (hearl : LevelArenaEarlier source)
    (hu : UnivDenotes (arenaCell source) ps hnodup a u)
    (h : Kernel.verified_universe.definitely_positive source a = ok false) :
    u.eval (fun _ => 0) = 0 := by
  obtain ⟨r, hr, rfl⟩ := hu
  induction hr with
  | zero _ => rfl
  | param _ _ => rfl
  | @succ parent child _ hi _ _ =>
    have hearlier := hearl _ _ hi
    dsimp only [UnivNodeEarlier] at hearlier
    have hfwd : ¬ child ≥ parent := by scalar_tac
    rw [Kernel.verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    simp [hfwd] at h
  | @max l a b ra rb hi _ _ ih₁ ih₂ =>
    have hearlier := hearl _ _ hi
    dsimp only [UnivNodeEarlier] at hearlier
    rw [Kernel.verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    dsimp only at h
    split at h
    · scalar_tac
    · split at h
      · scalar_tac
      · obtain ⟨ans, hl, h⟩ := bind_eq_ok h
        cases ans with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨ans', hr', h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have h1 : ra.eval (fun _ => 0) = 0 := ih₁ hl
          have h2 : rb.eval (fun _ => 0) = 0 := ih₂ hr'
          change max (ra.eval (fun _ => 0)) (rb.eval (fun _ => 0)) = 0
          omega
        | true => simp at h
  | @imax l a b ra rb hi _ _ _ ih₂ =>
    have hearlier := hearl _ _ hi
    dsimp only [UnivNodeEarlier] at hearlier
    rw [Kernel.verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    dsimp only at h
    split at h
    · scalar_tac
    · split at h
      · scalar_tac
      · obtain ⟨ans, hr', h⟩ := bind_eq_ok h
        cases ans with
        | false =>
          have h2 : rb.eval (fun _ => 0) = 0 := ih₂ hr'
          change Nat.imax (ra.eval (fun _ => 0)) (rb.eval (fun _ => 0)) = 0
          simp [Nat.imax, h2]
        | true => simp at h

/-- A `Metalean.Level` is `.zero` iff it evaluates to `0` at the all-one valuation. -/
theorem level_eq_zero_iff_eval_one {ℓ : Nat} (u : Level ℓ) :
    u = .zero ↔ u.eval (fun _ => 1) = 0 := by
  constructor
  · rintro rfl; rfl
  · obtain ⟨r⟩ := u
    intro h1
    apply Level.ext
    intro ν
    simp only [Level.eval_zero]
    change r.eval ν = 0
    change r.eval (fun _ => 1) = 0 at h1
    induction r with
    | zero => rfl
    | param p => simp at h1
    | succ _ _ => simp at h1
    | max a b ih₁ ih₂ =>
      simp only [RawLevel.eval_max] at h1 ⊢
      have h1' : max (a.eval (fun _ => 1)) (b.eval (fun _ => 1)) = 0 := h1
      have ha : a.eval (fun _ => 1) = 0 := by omega
      have hb : b.eval (fun _ => 1) = 0 := by omega
      rw [ih₁ ha, ih₂ hb]
      rfl
    | imax a b ih₁ ih₂ =>
      simp only [RawLevel.eval_imax, Nat.imax] at h1 ⊢
      split at h1
      · next hb0 =>
        rw [ih₂ hb0]
        simp
      · next hbne =>
        have h1' : max (a.eval (fun _ => 1)) (b.eval (fun _ => 1)) = 0 := h1
        omega

/-! ### Scope check (`verified_level_scope.allowed`) and substitution helpers -/

private theorem contains_list_u32 (xs : List U32) (p : U32) :
    List.anyM (core.cmp.PartialEqU32.eq p) xs = ok (decide (p ∈ xs)) := by
  induction xs with
  | nil => simp [List.anyM, Pure.pure]
  | cons x xs ih =>
    simp [List.anyM, core.cmp.impls.PartialEqU32.eq, Pure.pure]
    split <;> simp_all

@[simp] theorem slice_contains_u32_spec (ps : Slice U32) (p : U32) :
    core.slice.Slice.contains core.cmp.PartialEqU32 ps p = ok (decide (p ∈ ps.val)) :=
  contains_list_u32 ps.val p

/-- `verified_level_scope.allowed` returning `true` certifies `SafeScopedUniv` directly
(no preexisting reading hypothesis required). -/
theorem allowed_safe_scoped (source : Kernel.verified_arena.Arena Kernel.level_ast.Univ)
    (ps : Slice U32) (hw : InMemoryArenaWF source) :
    ∀ index, Kernel.verified_level_scope.allowed source index ps = ok true →
      SafeScopedUniv (arenaCell source) ps.val index := by
  partial_induct Kernel.verified_level_scope.allowed
  intro f ih index h
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have he := arena_try_get ho hw
  simp only [U32.cast_Usize_val_eq] at he
  cases o with
  | none => simp at h
  | some level =>
    cases level with
    | Zero => exact .zero he.symm
    | Param nm =>
      simp only [slice_contains_u32_spec, bind_ok] at h
      have hmem := of_decide_eq_true (Result.ok_injective h)
      exact .param he.symm hmem
    | Succ a =>
      simp only at h
      split at h
      · simp only [Aeneas.Std.bind_assoc, bind_ok] at h
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        have hbt := Result.ok_injective h
        subst b
        exact .succ he.symm (ih a hb)
      · simp at h
    | Max a b =>
      simp only [bind_ok] at h
      change (if a < index then if b < index then do let b1 ← f a; if b1 = true then f b else ok false else ok false else ok false) = ok true at h
      split at h <;> try (simp at h)
      split at h <;> try (simp at h)
      obtain ⟨b₁, hb₁, h⟩ := bind_eq_ok h
      cases b₁
      · simp at h
      · exact .max he.symm (ih a hb₁) (ih b h)
    | IMax a b =>
      simp only [bind_ok] at h
      change (if a < index then if b < index then do let b1 ← f a; if b1 = true then f b else ok false else ok false else ok false) = ok true at h
      split at h <;> try (simp at h)
      split at h <;> try (simp at h)
      obtain ⟨b₁, hb₁, h⟩ := bind_eq_ok h
      cases b₁
      · simp at h
      · exact .imax he.symm (ih a hb₁) (ih b h)

/-- Every `SafeScopedUniv` handle under a duplicate-free parameter list has a unique `RawUnivDenotes`
and `UnivDenotes` reading. -/
theorem SafeScopedUniv.toRawUnivDenotes {levels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} (hnodup : ps.Nodup) {l : U32}
    (h : SafeScopedUniv levels ps l) :
    ∃ r : RawLevel ps.length, RawUnivDenotes levels ps hnodup l r := by
  induction h with
  | zero hl => exact ⟨.zero, .zero hl⟩
  | param hl hmem =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨.param ⟨i, hi⟩, .param hl rfl⟩
  | succ hl _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨.succ r, .succ hl hr⟩
  | max hl _ _ ih₁ ih₂ =>
    obtain ⟨r₁, hr₁⟩ := ih₁
    obtain ⟨r₂, hr₂⟩ := ih₂
    exact ⟨.max r₁ r₂, .max hl hr₁ hr₂⟩
  | imax hl _ _ ih₁ ih₂ =>
    obtain ⟨r₁, hr₁⟩ := ih₁
    obtain ⟨r₂, hr₂⟩ := ih₂
    exact ⟨.imax r₁ r₂, .imax hl hr₁ hr₂⟩

/-- `verified_level_scope.allowed` returning `true` under `ps.val.Nodup` yields `UnivDenotes`. -/
theorem allowed_univ_denotes {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {ps : Slice U32} (hw : InMemoryArenaWF source) (hnodup : ps.val.Nodup) {index : U32}
    (h : Kernel.verified_level_scope.allowed source index ps = ok true) :
    ∃ u : Level ps.val.length, UnivDenotes (arenaCell source) ps.val hnodup index u := by
  obtain ⟨r, hr⟩ := SafeScopedUniv.toRawUnivDenotes hnodup (allowed_safe_scoped source ps hw index h)
  exact ⟨⟦r⟧, r, hr, rfl⟩

/-! ### First-match parameter lookup and identity check (`verified_level_subst`) -/

/-- First-match parameter replacement list lookup. -/
def selected : List U32 → List U32 → U32 → Option U32
  | p :: ps, a :: args, n => if p = n then some a else selected ps args n
  | _, _, _ => none

theorem selected_getElem {ps args : List U32} (hnodup : ps.Nodup) (hlen : ps.length = args.length)
    (i : Fin ps.length) : selected ps args ps[i] = some (args[i.val]'(by omega)) := by
  induction ps generalizing args with
  | nil => exact i.elim0
  | cons p ps ih =>
    cases args with
    | nil => simp at hlen
    | cons a args =>
      rcases List.nodup_cons.mp hnodup with ⟨hnotmem, hnd⟩
      cases i using Fin.cases with
      | zero => simp [selected]
      | succ j =>
        simp only [Fin.val_succ, List.getElem_cons_succ, selected]
        have helem : (p :: ps)[j.succ] = ps[j.val] := rfl
        have hne : p ≠ ps[j.val] := fun heq => hnotmem (heq ▸ List.getElem_mem j.isLt)
        simp only [helem, hne, ↓reduceIte]
        exact ih hnd (by simpa using hlen) j

/-- `verified_level_subst.lookup_loop` implements first-match replacement in its remaining suffix. -/
theorem lookup_loop_spec (ps args : Slice U32) (n : U32)
    (hlen : ps.val.length = args.val.length) :
    ∀ i out, Kernel.verified_level_subst.lookup_loop ps args n i = ok out →
      out = selected (ps.val.drop i.val) (args.val.drop i.val) n := by
  partial_induct Kernel.verified_level_subst.lookup_loop
  intro loop ih i out h
  dsimp only at h
  split at h
  · obtain ⟨p, hp, h⟩ := bind_eq_ok h
    have hp' := slice_index_val hp
    split at h
    · obtain ⟨a, ha, h⟩ := bind_eq_ok h
      have ha' := slice_index_val ha
      cases Result.ok_injective h
      obtain ⟨hi, hpe⟩ := List.getElem?_eq_some_iff.mp hp'
      obtain ⟨hai, hae⟩ := List.getElem?_eq_some_iff.mp ha'
      rw [List.drop_eq_getElem_cons hi, hpe, List.drop_eq_getElem_cons hai, hae, selected]
      simp_all
    · obtain ⟨j, hj, h⟩ := bind_eq_ok h
      have hs := UScalar.add_equiv i 1#usize
      rw [hj] at hs
      simp only [Result.match.ok] at hs
      have hi := ih j out h
      obtain ⟨hpi, hpe⟩ := List.getElem?_eq_some_iff.mp hp'
      have hai : i.val < args.val.length := by omega
      rw [List.drop_eq_getElem_cons hpi, hpe, List.drop_eq_getElem_cons hai, selected]
      split
      · simp_all
      · simpa [hs.2.1] using hi
  · cases Result.ok_injective h
    have hi : ps.val.length ≤ i.val := by scalar_tac
    have hi' : args.val.length ≤ i.val := by omega
    simp [List.drop_eq_nil_iff.mpr hi, List.drop_eq_nil_iff.mpr hi', selected]

theorem lookup_spec {ps args n out}
    (hlen : ps.val.length = args.val.length)
    (h : Kernel.verified_level_subst.lookup ps args n = ok out) :
    out = selected ps.val args.val n := by
  simpa using lookup_loop_spec ps args n hlen 0#usize out h

/-- `verified_level_subst.identity_loop` returning `Sum.inr ()` certifies that every remaining
argument slot decodes to `.Param params[k]` in `source`. -/
theorem identity_loop_spec (params args : Slice U32)
    (source : Kernel.verified_arena.Arena Kernel.level_ast.Univ)
    (hw : InMemoryArenaWF source) (hlen : params.val.length = args.val.length) :
    ∀ i, Kernel.verified_level_subst.identity_loop params args source i = ok (Sum.inr ()) →
      ∀ (k : Nat) (hk : k < params.val.length), i.val ≤ k →
        arenaCell source (args.val[k]'(by omega)).val = some (.Param (params.val[k]'hk)) := by
  partial_induct Kernel.verified_level_subst.identity_loop
  intro loop ih i h
  dsimp only at h
  split at h
  · obtain ⟨argId, harg, h⟩ := bind_eq_ok h
    have harg' := slice_index_val harg
    simp only [lift, bind_ok] at h
    obtain ⟨len, hlenA, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inl _ => simp at h
    | inr p =>
      obtain ⟨a', j⟩ := p
      split at hs
      · simp at hs
      · obtain ⟨u, hu, hs⟩ := bind_eq_ok hs
        have hu' := arena_get hu hw
        simp only [U32.cast_Usize_val_eq] at hu'
        cases u with
        | Param nm =>
          dsimp only at hs
          simp only [Aeneas.Std.bind_assoc] at hs
          obtain ⟨pId, hpId, hs⟩ := bind_eq_ok hs
          have hpId' := slice_index_val hpId
          split at hs
          · simp at hs
          · simp only [Aeneas.Std.bind_assoc, bind_ok] at hs
            obtain ⟨next, hnext, hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
            have hadd := UScalar.add_equiv i 1#usize
            rw [hnext] at hadd
            simp only [Result.match.ok] at hadd
            have hrest := ih j h
            intro k hk hik
            by_cases hki : k = i.val
            · subst k
              have haeq : args.val[i.val]'(by omega) = argId := by
                simpa [List.getElem?_eq_getElem (by omega : i.val < args.val.length)] using harg'
              have hpeq : params.val[i.val]'hk = pId := by
                simpa [List.getElem?_eq_getElem hk] using hpId'
              have hne : nm = pId := by
                have hnotne : ¬ (nm != pId) = true := ‹_›
                exact UScalar.eq_of_val_eq (by simpa using hnotne)
              rw [haeq, hpeq, ← hne]
              exact hu'
            · exact hrest k hk (by scalar_tac)
        | Zero | Succ _ | Max _ _ | IMax _ _ => simp at hs
  · intro k hk hik
    have hge : params.val.length ≤ i.val := by scalar_tac
    omega

/-- `verified_level_subst.identity` returning `true` certifies exact length match and that every
argument handle `args[i]` reads as `RawLevel.param i` (and `Level.param i`). -/
theorem identity_sound {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {params args : Slice U32} (hw : InMemoryArenaWF source)
    (h : Kernel.verified_level_subst.identity source params args = ok true) :
    ∃ (hlen : params.val.length = args.val.length),
      ∀ (i : Fin params.val.length),
        arenaCell source (args.val[i.val]'(by omega)).val = some (.Param params.val[i]) := by
  unfold Kernel.verified_level_subst.identity at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inl _ => simp at h
    | inr u =>
      cases u
      have hlen : params.val.length = args.val.length := by
        have hnotne : ¬ (Slice.len params != Slice.len args) = true := ‹_›
        simp only [bne_iff_ne, ne_eq, not_not] at hnotne
        simpa [Slice.len] using congrArg UScalar.val hnotne
      refine ⟨hlen, fun i => ?_⟩
      exact identity_loop_spec params args source hw hlen 0#usize hs i.val i.isLt (Nat.zero_le _)

end Leap.Refinement.Levels
