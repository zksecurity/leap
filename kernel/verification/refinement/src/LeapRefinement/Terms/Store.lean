module

public import LeapRefinement.Terms.ArenaWF
public import LeapRefinement.Terms.Arena
public import LeapRefinement.Terms.Unpack

/-!
# The packed term store

`scope_backend::Storage` keeps a term in eight arenas: the packed cells, and the side arenas for
`Let`/`Proj` payloads, pooled universe arguments, wide masks, natural, string and byte-array literals, and
free bounds. `termCell` (`LeapRefinement.Decode`) reads the node at a handle. This file states
the store's length, in-memory well-formedness and cell-wise extension:
- `termLen`, `TermStoreWF` (in memory, with the bounds `Storage` keeps), `termCell_none_of_ge`,
  `termCell_some_lt`, `TermCellsDecode` (every handle below `termLen` reads a node);
- `TermCellsExtend` (every node read at a handle survives) and `TermArenasExtend` (every cell of
  each of the seven arenas tracked by this relation survives), with `TermArenasExtend.cells`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement

namespace Leap.Refinement.Terms

/-- The number of term handles: the length of the packed arena. -/
def termLen (sc : scope_backend.Storage) : Nat := arenaLen sc.packed

/-- Each of the eight term arenas is in memory, and the arenas keep the bounds `Storage` enforces
when it writes: a handle fits in `u32`, the `Let`/`Proj` payloads and literals grow only with a
packed cell, and pooled universe arguments and wide masks stay below `WIDE_BIT`. -/
structure TermStoreWF (sc : scope_backend.Storage) : Prop where
  packed : ArenaWF sc.packed
  extra : ArenaWF sc.extra
  level_args : ArenaWF sc.level_args
  wide_masks : ArenaWF sc.wide_masks
  nats : ArenaWF sc.nats
  strs : ArenaWF sc.strs
  byte_arrays : ArenaWF sc.byte_arrays
  free_bounds : ArenaWF sc.free_bounds
  packedBound : arenaLen sc.packed ≤ U32.max
  extraLe : arenaLen sc.extra ≤ arenaLen sc.packed
  natsLe : arenaLen sc.nats ≤ arenaLen sc.packed
  strsLe : arenaLen sc.strs ≤ arenaLen sc.packed
  byteArraysLe : arenaLen sc.byte_arrays ≤ arenaLen sc.packed
  levelArgsBound : arenaLen sc.level_args < 2 ^ 31
  wideMasksBound : arenaLen sc.wide_masks < 2 ^ 31

theorem termCell_none_of_ge {sc : scope_backend.Storage} (hwf : ArenaWF sc.packed) {i : Nat}
    (hge : termLen sc ≤ i) : termCell sc i = none := by
  unfold termCell
  rw [hwf.past i hge]
  rfl

theorem termCell_some_lt {sc : scope_backend.Storage} (hwf : ArenaWF sc.packed) {i : Nat}
    {x : expr_ast.Node} (h : termCell sc i = some x) : i < termLen sc := by
  unfold termCell at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, -⟩ := h
  exact hwf.some_lt hp

/-- Every term cell decodes: each handle below `termLen` reads a node. -/
def TermCellsDecode (sc : scope_backend.Storage) : Prop :=
  ∀ k, k < termLen sc → ∃ x, termCell sc k = some x

/-- Every node `s` reads at a handle, `t` reads at the same handle. -/
def TermCellsExtend (s t : scope_backend.Storage) : Prop :=
  ∀ i x, termCell s i = some x → termCell t i = some x

theorem TermCellsExtend.refl (s : scope_backend.Storage) : TermCellsExtend s s :=
  fun _ _ h => h

theorem TermCellsExtend.trans {a b c : scope_backend.Storage}
    (h₁ : TermCellsExtend a b) (h₂ : TermCellsExtend b c) : TermCellsExtend a c :=
  fun i x h => h₂ i x (h₁ i x h)

/-- Every occupied cell of the seven arenas tracked by `TermArenasExtend` keeps its value in `t`. -/
structure TermArenasExtend (s t : scope_backend.Storage) : Prop where
  packed : ArenaExtends s.packed t.packed
  extra : ArenaExtends s.extra t.extra
  level_args : ArenaExtends s.level_args t.level_args
  wide_masks : ArenaExtends s.wide_masks t.wide_masks
  nats : ArenaExtends s.nats t.nats
  strs : ArenaExtends s.strs t.strs
  byte_arrays : ArenaExtends s.byte_arrays t.byte_arrays

theorem TermArenasExtend.refl (s : scope_backend.Storage) : TermArenasExtend s s :=
  ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩

theorem TermArenasExtend.trans {a b c : scope_backend.Storage}
    (h₁ : TermArenasExtend a b) (h₂ : TermArenasExtend b c) : TermArenasExtend a c :=
  ⟨h₁.packed.trans h₂.packed, h₁.extra.trans h₂.extra, h₁.level_args.trans h₂.level_args,
    h₁.wide_masks.trans h₂.wide_masks, h₁.nats.trans h₂.nats, h₁.strs.trans h₂.strs,
    h₁.byte_arrays.trans h₂.byte_arrays⟩

private theorem list_mapM_option_mono {α β : Type} {f g : α → Option β}
    (hfg : ∀ a b, f a = some b → g a = some b) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → l.mapM g = some ys := by
  intro l
  induction l with
  | nil => intro ys h; simpa using h
  | cons a rest ih =>
    intro ys h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact ⟨b, hfg a b hb, bs, ih bs hbs, rfl⟩

private theorem constLevels_mono {s t : scope_backend.Storage}
    (h : ArenaExtends s.level_args t.level_args)
    {p : scope_backend.PackedNode} {ls : List U32} (hl : constLevels s p = some ls) :
    constLevels t p = some ls := by
  unfold constLevels at hl ⊢
  split_ifs at hl ⊢
  · exact hl
  · exact hl
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl ⊢
    obtain ⟨len, hlen, hrest⟩ := hl
    exact ⟨len, h _ _ hlen, list_mapM_option_mono (fun _ _ hx => h _ _ hx) _ _ hrest⟩

/-- Extending every term arena keeps every node read. -/
theorem TermArenasExtend.cells {s t : scope_backend.Storage} (h : TermArenasExtend s t) :
    TermCellsExtend s t := by
  intro i x hx
  unfold termCell at hx ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
  obtain ⟨p, hp₀, hrest⟩ := hx
  rw [h.packed _ _ hp₀, Option.bind_eq_bind, Option.bind_some]
  cases hk : p.kind <;> simp only [hk, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrest ⊢
  all_goals first
    | exact hrest
    | (obtain ⟨ls, hls, hr⟩ := hrest; exact ⟨ls, constLevels_mono h.level_args hls, hr⟩)
    | (obtain ⟨y, hy, hr⟩ := hrest; exact ⟨y, h.extra _ _ hy, hr⟩)
    | (obtain ⟨y, hy, hr⟩ := hrest; exact ⟨y, h.nats _ _ hy, hr⟩)
    | (obtain ⟨y, hy, hr⟩ := hrest; exact ⟨y, h.strs _ _ hy, hr⟩)
    | (obtain ⟨y, hy, hr⟩ := hrest; exact ⟨y, h.byte_arrays _ _ hy, hr⟩)

end Leap.Refinement.Terms
