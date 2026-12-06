import Layered.Terms.MetaExact

/-!
# Monomorphic Levels (`verified_level_scope.rs`, `verified_leaf_scope.rs`)

A level handle is closed when its level DAG mentions no universe parameter. `Storage::construct`
marks a `Sort`/`Const` leaf polymorphic unless every level it mentions is closed; the metadata of a
term is non-polymorphic only if every level in it is closed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- The level DAG at `l` mentions no universe parameter. -/
inductive LevelClosedA (levels : Nat → Option level_ast.Univ) : U32 → Prop where
  | zero {l} : levels l.val = some .Zero → LevelClosedA levels l
  | succ {l a} : levels l.val = some (.Succ a) → LevelClosedA levels a → LevelClosedA levels l
  | max {l a b} : levels l.val = some (.Max a b) → LevelClosedA levels a → LevelClosedA levels b →
      LevelClosedA levels l
  | imax {l a b} : levels l.val = some (.IMax a b) → LevelClosedA levels a → LevelClosedA levels b →
      LevelClosedA levels l

theorem LevelClosedA.mono {a b : verified_arena.Arena level_ast.Univ} (hx : ArenaExtends a b)
    {l : U32} (h : LevelClosedA (arenaCell a) l) : LevelClosedA (arenaCell b) l := by
  induction h with
  | zero hc => exact .zero (hx _ _ hc)
  | succ hc _ ih => exact .succ (hx _ _ hc) ih
  | max hc _ _ iha ihb => exact .max (hx _ _ hc) iha ihb
  | imax hc _ _ iha ihb => exact .imax (hx _ _ hc) iha ihb

/-- Every level a raw term mentions satisfies `P`. -/
def _root_.Leap.Refinement.Terms.RawTerm.LevelsOK (P : U32 → Prop) : RawTerm → Prop
  | .sort l => P l
  | .const _ ls => ∀ l ∈ ls, P l
  | .app f a | .lam f a | .pi f a => f.LevelsOK P ∧ a.LevelsOK P
  | .letE t v b => t.LevelsOK P ∧ v.LevelsOK P ∧ b.LevelsOK P
  | .proj _ _ s => s.LevelsOK P
  | _ => True

theorem RawTerm.LevelsOK.mono {P Q : U32 → Prop} (hPQ : ∀ l, P l → Q l) :
    ∀ (t : RawTerm), t.LevelsOK P → t.LevelsOK Q
  | .sort _, h => hPQ _ h
  | .const _ _, h => fun l hl => hPQ l (h l hl)
  | .app f a, h => ⟨mono hPQ f h.1, mono hPQ a h.2⟩
  | .lam f a, h => ⟨mono hPQ f h.1, mono hPQ a h.2⟩
  | .pi f a, h => ⟨mono hPQ f h.1, mono hPQ a h.2⟩
  | .letE t v b, h => ⟨mono hPQ t h.1, mono hPQ v h.2.1, mono hPQ b h.2.2⟩
  | .proj _ _ s, h => mono hPQ s h
  | .bound _, h => h
  | .free _, h => h
  | .natLit _, h => h
  | .strLit _, h => h

/-- Every level a node itself mentions satisfies `P`. -/
def NodeLevelsOK (P : U32 → Prop) : expr_ast.Node → Prop
  | .«Sort» l => P l
  | .Const _ us => ∀ l ∈ UniverseArgs.toList us, P l
  | _ => True

private theorem contains_empty {s : Slice U32} {x : U32} {b : Bool} (hs : s.val = [])
    (h : core.slice.Slice.contains core.cmp.PartialEqU32 s x = ok b) : b = false := by
  unfold core.slice.Slice.contains at h
  rw [hs] at h
  unfold List.anyM at h
  exact (Result.ok_injective h).symm

/-- `verified_level_scope::allowed` with no parameters accepts only closed levels. -/
theorem allowed_closed (source : verified_arena.Arena level_ast.Univ) (params : Slice U32)
    (hw : InMemoryArenaWF source) (hp : params.val = []) :
    ∀ {idx : U32}, verified_level_scope.allowed source idx params = ok true →
      LevelClosedA (arenaCell source) idx := by
  partial_induct verified_level_scope.allowed
  intro loop ih idx h
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hoEq : o = arenaCell source idx.val := by
    have h1 := arena_try_get ho hw
    rw [cast_usize_val] at h1
    exact h1
  subst hoEq
  cases hcell : arenaCell source idx.val with
  | none =>
    rw [hcell] at h; cases Result.ok_injective h
  | some node =>
    rw [hcell] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases node with
    | Zero => exact .zero hcell
    | Param nm =>
      obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      have := contains_empty hp hb
      subst this
      cases Result.ok_injective h
    | Succ a =>
      by_cases hlt : a < idx
      · simp only [hlt, ↓reduceIte] at hs
        obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        have hbT : b = true := Result.ok_injective h
        subst hbT
        exact .succ hcell (ih hb)
      · simp only [hlt, ↓reduceIte] at hs
        cases Result.ok_injective hs
        cases Result.ok_injective h
    | Max a b =>
      cases Result.ok_injective hs
      change (if a < idx then if b < idx then (do let b1 ← loop a; if b1 = true then loop b else ok false)
        else ok false else ok false) = ok true at h
      by_cases ha : a < idx
      · simp only [ha, ↓reduceIte] at h
        by_cases hb : b < idx
        · simp only [hb, ↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
          cases b1 with
          | false => simp at h
          | true =>
            simp only [↓reduceIte] at h
            exact .max hcell (ih hb1) (ih h)
        · simp only [hb, ↓reduceIte] at h; cases Result.ok_injective h
      · simp only [ha, ↓reduceIte] at h; cases Result.ok_injective h
    | IMax a b =>
      cases Result.ok_injective hs
      change (if a < idx then if b < idx then (do let b1 ← loop a; if b1 = true then loop b else ok false)
        else ok false else ok false) = ok true at h
      by_cases ha : a < idx
      · simp only [ha, ↓reduceIte] at h
        by_cases hb : b < idx
        · simp only [hb, ↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
          cases b1 with
          | false => simp at h
          | true =>
            simp only [↓reduceIte] at h
            exact .imax hcell (ih hb1) (ih h)
        · simp only [hb, ↓reduceIte] at h; cases Result.ok_injective h
      · simp only [ha, ↓reduceIte] at h; cases Result.ok_injective h

private theorem slice_index_eq {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases hg : s[i]? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some y =>
    rw [hg] at h
    cases Result.ok_injective h
    rfl

theorem parameters_loop_closed (source : verified_arena.Arena level_ast.Univ) (params : Slice U32)
    (levels : Slice U32) (hw : InMemoryArenaWF source) (hp : params.val = []) :
    ∀ (index : Usize), verified_leaf_scope.parameters_loop source params levels index = ok (.inr ()) →
      ∀ l ∈ levels.val.drop index.val, LevelClosedA (arenaCell source) l := by
  partial_induct verified_leaf_scope.parameters_loop
  intro loop ih index h
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : index.val < levels.val.length := by simpa [Slice.len] using hlt
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    split at h
    · rename_i hbt
      obtain ⟨index1, hidx1, h⟩ := bind_eq_ok h
      have hv1 : index1.val = index.val + 1 := by
        have := UScalar.add_equiv index 1#usize
        rw [hidx1] at this
        exact this.2.1
      have ih' := ih index1 h
      have hget := slice_index_eq hi1
      intro l hl
      rw [List.drop_eq_getElem_cons hlt'] at hl
      rcases List.mem_cons.mp hl with rfl | hl
      · rw [List.getElem?_eq_getElem hlt'] at hget
        cases Option.some.inj hget
        exact allowed_closed source params hw hp (by rw [← hbt]; exact hb)
      · exact ih' l (by rw [hv1]; exact hl)
    · cases Result.ok_injective h
  · rename_i hge
    cases Result.ok_injective h
    intro l hl
    rw [List.drop_eq_nil_of_le (by simp [Slice.len] at hge; omega)] at hl
    cases hl

private theorem empty_slice_val :
    (Array.to_slice (Std.Array.empty U32)).val = [] := by
  rw [Array.val_to_slice]; rfl

/-- `verified_leaf_scope::parameters` (`verified_leaf_scope.rs:37-71`): a leaf it reports as not
polymorphic mentions only closed levels. -/
theorem parameters_false {node : expr_ast.Node} {source : verified_arena.Arena level_ast.Univ}
    (hw : InMemoryArenaWF source)
    (h : verified_leaf_scope.parameters node source = ok false) :
    NodeLevelsOK (LevelClosedA (arenaCell source)) node := by
  unfold verified_leaf_scope.parameters at h
  simp only [lift, bind_ok] at h
  cases node with
  | «Sort» index =>
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hbT : b = true := by
      have := Result.ok_injective h
      simpa using this
    subst hbT
    exact allowed_closed source _ hw empty_slice_val hb
  | Const n indices =>
    obtain ⟨levels, hl, h⟩ := bind_eq_ok h
    obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
    cases sm with
    | inl _ => cases Result.ok_injective h
    | inr u =>
      cases u
      have hall := parameters_loop_closed source _ levels hw empty_slice_val 0#usize hsm
      have hlv : levels.val = UniverseArgs.toList indices := by
        unfold expr_ast.universe_args.UniverseArgs.as_slice at hl
        cases indices with
        | none => cases Result.ok_injective hl; exact empty_slice_val
        | some v =>
          simp only [lift, bind_ok] at hl
          unfold alloc.vec.Vec.as_slice at hl
          cases Result.ok_injective hl
          rfl
      intro l hl'
      rw [← hlv] at hl'
      exact hall l (by simpa using hl')
  | _ => trivial

theorem levels_before_loop_lt (length : Usize) (levels : Slice U32) :
    ∀ (i : Usize), verified_leaf_scope.levels_before_loop length levels i = ok (.inr ()) →
      ∀ l ∈ levels.val.drop i.val, l.val < length.val := by
  partial_induct verified_leaf_scope.levels_before_loop
  intro loop ih i h
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : i.val < levels.val.length := by simpa [Slice.len] using hlt
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    split at h
    · cases Result.ok_injective h
    · rename_i hge
      have hi2lt : i2.val < length.val := by
        have : ¬ (UScalar.cast .Usize i2).val ≥ length.val := hge
        rw [cast_usize_val] at this
        omega
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      have hv4 : i4.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize
        rw [hi4] at this
        exact this.2.1
      have hget := slice_index_eq hi2
      intro l hl
      rw [List.drop_eq_getElem_cons hlt'] at hl
      rcases List.mem_cons.mp hl with rfl | hl
      · rw [List.getElem?_eq_getElem hlt'] at hget
        cases Option.some.inj hget
        exact hi2lt
      · exact ih i4 h l (by rw [hv4]; exact hl)
  · rename_i hge
    cases Result.ok_injective h
    intro l hl
    rw [List.drop_eq_nil_of_le (by simp [Slice.len] at hge; omega)] at hl
    cases hl

/-- `verified_leaf_scope::levels_before` (`verified_leaf_scope.rs:7-36`): every level of an
accepted leaf is below `length`. -/
theorem levels_before_true {node : expr_ast.Node} {length : Usize}
    (h : verified_leaf_scope.levels_before node length = ok true) :
    NodeLevelsOK (fun l => l.val < length.val) node := by
  unfold verified_leaf_scope.levels_before at h
  cases node with
  | «Sort» index =>
    simp only [lift, bind_ok] at h
    have := Result.ok_injective h
    simp only [decide_eq_true_eq] at this
    change index.val < length.val
    rw [← cast_usize_val index]; exact this
  | Const n indices =>
    obtain ⟨levels, hl, h⟩ := bind_eq_ok h
    obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
    cases sm with
    | inl _ => cases Result.ok_injective h
    | inr u =>
      cases u
      have hall := levels_before_loop_lt length levels 0#usize hsm
      have hlv : levels.val = UniverseArgs.toList indices := by
        unfold expr_ast.universe_args.UniverseArgs.as_slice at hl
        cases indices with
        | none => cases Result.ok_injective hl; exact empty_slice_val
        | some v =>
          simp only [lift, bind_ok] at hl
          unfold alloc.vec.Vec.as_slice at hl
          cases Result.ok_injective hl
          rfl
      intro l hl'
      rw [← hlv] at hl'
      exact hall l (by simpa using hl')
  | _ => trivial

end Layered.Terms
