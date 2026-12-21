module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionFreezeBacking
public import LeapRefinement.Reader.SessionSnapshotBacking

/-!
# Image Arena Backing Through `from_image` and `load_bootstrap_mapped`

Establishes `SessionArenaBackingWF`, `SessionBaseSealedWF`, empty arena tails, unleased
non-private state, equal `env.names` / `env.name_keys` lengths, native-width bounds
(`< 2 ^ System.Platform.numBits`), and `compact_name_intern = none` / `written = none` across:

- `Kernel.storage.Base.from_packed` (`storage_base_from_packed_spec`)
- `Kernel.snapshot.thaw.base` (`snapshot_thaw_base_spec`)
- `Kernel.snapshot.thaw.from_image` (`snapshot_thaw_from_image_backing_wf`)
- `Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry` (`decode_bootstrap_registry_env_eq`)
- `Kernel.snapshot.load_bootstrap_mapped` (`snapshot_load_bootstrap_mapped_backing_wf`)
- `Kernel.snapshot.load_bootstrap_mapped_root` (`snapshot_load_bootstrap_mapped_root_backing_wf`)

Scope and non-claims:
- Supplies upper-bound backing invariants for successful lookups (such as `env_name_key_ok_lt`,
  `parse_views_has_copy_component_ok_lt`, and `declaration_valid_name_ok_lt`) without image-format
  premises or `System.Platform.numBits = 64`.
- Does not claim `SessionArenaWF` (lookup existence or page-cache decoding soundness),
  `SessionCoreWF`, `SessionArenaFlatOK`, backing invariants on term/level arenas or maps, or
  termination.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Private helpers -/

private theorem if_eq_ok_sib {P : Prop} [Decidable P] {α : Type _} {t e : Result α} {r : α}
    (h : (if P then t else e) = .ok r) :
    (P ∧ t = .ok r) ∨ (¬ P ∧ e = .ok r) := by
  by_cases hp : P
  · left; simp only [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · right; simp only [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem usize_val_lt_numBits_sib (u : Std.Usize) :
    u.val < 2 ^ System.Platform.numBits := by
  have hb := u.hBounds
  simpa [UScalarTy.Usize_numBits_eq] using hb

/-! ## `storage.Base.from_packed` and `snapshot.thaw.base` -/

/-- `storage.Base.from_packed` produces a sealed flat base of length `len`, satisfying both
`SessionBaseSealedWF` and `SessionBaseBackingWF`. -/
theorem storage_base_from_packed_spec {T : Type _}
    {inst : Kernel.storage.PageRecord T} {len : Std.Usize}
    {pages : Kernel.storage.page_cache.Pages T} {b : Kernel.storage.Base T}
    (h : Kernel.storage.Base.from_packed inst len pages = .ok b) :
    b.len = len ∧
    SessionBaseSealedWF b ∧
    SessionBaseBackingWF b := by
  unfold Kernel.storage.Base.from_packed at h
  cases Result.ok_injective h
  have hs : SessionBaseSealedWF
      { values := alloc.vec.Vec.new T
        len := len
        flat := some
          { prefix_len := len
            chunks := alloc.vec.Vec.new (Kernel.storage.Chunk T)
            sealed_len := len
            tail := alloc.vec.Vec.new T
            pages := some pages } } := by
    refine ⟨by simp [alloc.vec.Vec.new], _, rfl, by simp [alloc.vec.Vec.new], Nat.le_refl _⟩
  exact ⟨rfl, hs, sessionBaseSealedWF_to_backing hs⟩

/-- `snapshot.thaw.base` builds a sealed flat base of length `len` over `image`, satisfying both
`SessionBaseSealedWF` and `SessionBaseBackingWF`. -/
theorem snapshot_thaw_base_spec {T : Type _}
    {inst : Kernel.storage.PageRecord T}
    {image : alloc.sync.Arc Kernel.flat.Image} {len : Std.Usize}
    {b : Kernel.storage.Base T}
    (h : Kernel.snapshot.thaw.base inst image len = .ok b) :
    b.len = len ∧
    SessionBaseSealedWF b ∧
    SessionBaseBackingWF b := by
  unfold Kernel.snapshot.thaw.base at h
  rcases bind_eq_ok h with ⟨_, _, hfp⟩
  exact storage_base_from_packed_spec hfp

/-! ## `snapshot.thaw.from_image` -/

/-- On an `Ok` return, `snapshot.thaw.from_image` constructs a `parse.Input` whose `env.names` and
`env.name_keys` arenas satisfy `SessionArenaBackingWF` and `SessionBaseSealedWF`, have empty tails,
`private = false`, `leases = 0#usize`, equal lengths matching `flat.Image.records image.deref
flat.NAMES` and strictly below `2 ^ System.Platform.numBits`, with `compact_name_intern = none` and
`written = none`. -/
theorem snapshot_thaw_from_image_backing_wf
    {image : alloc.sync.Arc Kernel.flat.Image}
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {input' : Kernel.parse.Input}
    (h : Kernel.snapshot.thaw.from_image image threads = .ok (.Ok input')) :
    SessionArenaBackingWF input'.env.names ∧
    SessionArenaBackingWF input'.env.name_keys ∧
    SessionBaseSealedWF input'.env.names.base.deref ∧
    input'.env.names.tail.val = [] ∧
    SessionBaseSealedWF input'.env.name_keys.base.deref ∧
    input'.env.name_keys.tail.val = [] ∧
    input'.env.names.private = false ∧
    input'.env.names.leases = 0#usize ∧
    input'.env.name_keys.private = false ∧
    input'.env.name_keys.leases = 0#usize ∧
    sessionArenaLen input'.env.name_keys = sessionArenaLen input'.env.names ∧
    sessionArenaLen input'.env.names < 2 ^ System.Platform.numBits ∧
    sessionArenaLen input'.env.name_keys < 2 ^ System.Platform.numBits ∧
    input'.env.compact_name_intern = none ∧
    input'.env.written = none ∧
    ∃ n : Std.Usize,
      Kernel.flat.Image.records image.deref Kernel.flat.NAMES = .ok n ∧
      sessionArenaLen input'.env.names = n.val := by
  unfold Kernel.snapshot.thaw.from_image at h
  iterate 50 rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  swap
  · cases Result.ok_injective h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨i20, ei20, h⟩
  simp only [lift] at ei20
  cases Result.ok_injective ei20
  rcases bind_eq_ok h with ⟨i21, hrecN, h⟩
  rcases bind_eq_ok h with ⟨b8, hb8, h⟩
  rcases bind_eq_ok h with ⟨names, ea1, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨i22, ei22, h⟩
  simp only [lift] at ei22
  cases Result.ok_injective ei22
  rcases bind_eq_ok h with ⟨i23, hrecK, h⟩
  rcases bind_eq_ok h with ⟨b9, hb9, h⟩
  rcases bind_eq_ok h with ⟨name_keys, ea2, h⟩
  iterate 21 rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨e, ee, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨input1, hrc, h⟩
  have hin := Result.ok_injective h
  cases hin
  have hrecEq : i21 = i23 := Result.ok_injective (hrecN.symm.trans hrecK)
  rcases snapshot_thaw_base_spec hb8 with ⟨hlenB1, hsB1, _⟩
  rcases snapshot_thaw_base_spec hb9 with ⟨hlenB2, hsB2, _⟩
  rcases verified_arena_from_base_spec ea1 with
    ⟨_, htail1, hpriv1, hleas1, hlenA1, _, hsealA1⟩
  rcases verified_arena_from_base_spec ea2 with
    ⟨_, htail2, hpriv2, hleas2, hlenA2, _, hsealA2⟩
  rcases hsealA1 hsB1 with ⟨hbA1, hsA1⟩
  rcases hsealA2 hsB2 with ⟨hbA2, hsA2⟩
  rcases env_from_loaded_spec ee with ⟨hEN, hEK, _, _, _, hcni, hwr⟩
  have henv' : input'.env = e := (parse_views_refresh_context_views_env_eq hrc).2.1
  have hlenN : sessionArenaLen input'.env.names = i21.val := by
    rw [henv', hEN, hlenA1, hlenB1]
  have hlenK : sessionArenaLen input'.env.name_keys = i21.val := by
    rw [henv', hEK, hlenA2, hlenB2, hrecEq]
  have hbound : i21.val < 2 ^ System.Platform.numBits := usize_val_lt_numBits_sib i21
  refine ⟨by rw [henv', hEN]; exact hbA1, by rw [henv', hEK]; exact hbA2,
    by rw [henv', hEN]; exact hsA1, by rw [henv', hEN]; exact htail1,
    by rw [henv', hEK]; exact hsA2, by rw [henv', hEK]; exact htail2,
    by rw [henv', hEN]; exact hpriv1, by rw [henv', hEN]; exact hleas1,
    by rw [henv', hEK]; exact hpriv2, by rw [henv', hEK]; exact hleas2,
    by rw [hlenK, hlenN], by rw [hlenN]; exact hbound, by rw [hlenK]; exact hbound,
    by rw [henv']; exact hcni, by rw [henv']; exact hwr,
    ⟨i21, hrecN, hlenN⟩⟩

/-! ## `parse.artifact.io.bootstrap.decode_bootstrap_registry` -/

private theorem finish_bootstrap_declarations_env_eq_sib
    {self self' : Kernel.parse.Input} {owners : Kernel.storage.packed.OwnerMap}
    (h : Kernel.parse.views.bootstrap.Input.finish_bootstrap_declarations self owners = .ok self') :
    self'.env = self.env := by
  unfold Kernel.parse.views.bootstrap.Input.finish_bootstrap_declarations at h
  rcases bind_eq_ok h with ⟨self1, hff, hrc⟩
  unfold Kernel.declaration.identical.Input.forget_fingerprints at hff
  rcases bind_eq_ok hff with ⟨_, _, hff⟩
  cases Result.ok_injective hff
  exact (parse_views_refresh_context_views_env_eq hrc).2.1

private theorem name_native_module_env_eq_sib
    {self self' : Kernel.parse.Input} {module : Std.U32} {nm : Str}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.views.Input.name_native_module self module nm = .ok (r, self')) :
    self'.env = self.env := by
  unfold Kernel.parse.views.Input.name_native_module at h
  rcases bind_eq_ok h with ⟨rt, _, h⟩
  cases rt with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
  | Ok _ =>
    rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
    · rcases bind_eq_ok h with ⟨b1, _, h⟩
      rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
      · rcases bind_eq_ok h with ⟨b2, _, h⟩
        rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
        · rcases bind_eq_ok h with ⟨b3, _, h⟩
          rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
          · rcases bind_eq_ok h with ⟨b4, _, h⟩
            rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
            · rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
            · iterate 4 rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl

private theorem restore_bootstrap_module_env_eq_sib
    {self self' : Kernel.parse.Input} {module : Std.U32} {nm : Str} {direct : Slice Std.U32}
    {r : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.views.bootstrap.Input.restore_bootstrap_module self module nm direct =
        .ok (r, self')) :
    self'.env = self.env := by
  unfold Kernel.parse.views.bootstrap.Input.restore_bootstrap_module at h
  rcases bind_eq_ok h with ⟨⟨r0, self1⟩, hnm, h⟩
  have he1 := name_native_module_env_eq_sib hnm
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact he1
  | Ok _ =>
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact he1

private theorem restore_bootstrap_copy_env_eq_sib
    {self self' : Kernel.parse.Input} {nm display : Std.U32} {seen_display : Bool}
    (h : Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy self nm display seen_display =
        .ok self') :
    self'.env = self.env := by
  unfold Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy at h
  rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨o, _, h⟩
    cases o with
    | none =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
      · iterate 4 rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h; rfl
      · iterate 3 rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h; rfl
    | some _ =>
      iterate 4 rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h; rfl
  · rcases bind_eq_ok h with ⟨o, _, h⟩
    cases o with
    | none => cases Result.ok_injective h; rfl
    | some _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨b, _, h⟩
      rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
      · cases Result.ok_injective h; rfl
      · iterate 2 rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h; rfl

private theorem read_module_loop0_loop0_env_eq_sib (mapped_owners : Slice Std.U32) :
    ∀ (iter : core.ops.range.Range Std.Usize) (input : Kernel.parse.Input)
      (image : Kernel.flat.Image) (reader : Kernel.parse.artifact.wire.Reader)
      (seen : Slice Std.U64) (seen_count : Std.Usize) (module : Std.U32)
      (hash toolchain : Array Std.U8 32#usize)
      (provenance : Kernel.parse.artifact.manifest.Provenance)
      (nm : alloc.sync.Arc Str) (count : Std.Usize) (direct : alloc.vec.Vec Std.U32)
      (ordinal : Std.U32) (length : Std.Usize)
      (names levels terms : core.ops.range.Range Std.Usize)
      (name_bound count1 start : Std.Usize) (declaration_index : Slice Std.U32)
      (i i1 : Std.Usize) (s s1 s2 s3 s4 s5 : Slice Std.U8)
      (out : _root_.Sum
        (Kernel.parse.artifact.Installed × Kernel.parse.Input ×
          Kernel.parse.artifact.wire.Reader × Slice Std.U64 × Std.Usize)
        (core.result.Result Kernel.parse.artifact.Installed
          (Kernel.error_ast.Error Kernel.error.Diagnostic) × Kernel.parse.Input ×
          Kernel.parse.artifact.wire.Reader × Slice Std.U64 × Std.Usize)),
      Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0 mapped_owners iter input image
        reader seen seen_count module hash toolchain provenance nm count direct ordinal length
        names levels terms name_bound count1 start declaration_index i i1 s s1 s2 s3 s4 s5 =
        .ok out →
      Sum.elim (fun t => t.2.1.env = input.env) (fun t => t.2.1.env = input.env) out := by
  partial_induct Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0
  intro loop ih iter input image reader seen seen_count module hash toolchain provenance nm
    count direct ordinal length names levels terms name_bound count1 start declaration_index
    i i1 s s1 s2 s3 s4 s5 out h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    iterate 5 rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    rfl
  | some row =>
    rcases bind_eq_ok h with ⟨⟨r, reader1⟩, _, h⟩
    rcases bind_eq_ok h with ⟨s6, hs6, h⟩
    have hs6_env :
        Sum.elim (fun t => t.2.1.env = input.env) (fun t => t.1.env = input.env) s6 := by
      clear h ih
      cases r with
      | Err _ =>
        cases Result.ok_injective hs6
        rfl
      | Ok val =>
        rcases bind_eq_ok hs6 with ⟨⟨r1, reader2⟩, _, hs6a⟩
        rcases bind_eq_ok hs6a with ⟨s7, hs7, hs6b⟩
        have hs7_env :
            Sum.elim (fun t => t.2.1.env = input.env) (fun t => t.1.env = input.env) s7 := by
          clear hs6b
          cases r1 with
          | Err _ =>
            cases Result.ok_injective hs7
            rfl
          | Ok val1 =>
            rcases bind_eq_ok hs7 with ⟨_, _, hs7a⟩
            rcases bind_eq_ok hs7a with ⟨_, _, hs7b⟩
            rcases bind_eq_ok hs7b with ⟨o1, _, hs7c⟩
            cases o1 with
            | none =>
              rcases bind_eq_ok hs7c with ⟨_, _, hs7d⟩
              cases Result.ok_injective hs7d
              rfl
            | some record =>
              rcases bind_eq_ok hs7c with ⟨_, _, hs7d⟩
              rcases bind_eq_ok hs7d with ⟨b, _, hs7e⟩
              rcases if_eq_ok_sib hs7e with ⟨_, hs7f⟩ | ⟨_, hs7f⟩
              · rcases bind_eq_ok hs7f with ⟨_, _, hs7g⟩
                cases Result.ok_injective hs7g
                rfl
              · rcases bind_eq_ok hs7f with ⟨r2, _, hs7g⟩
                rcases bind_eq_ok hs7g with ⟨s8, hs8, hs7h⟩
                have hs8_env :
                    Sum.elim (fun t => t.2.1.env = input.env) (fun t => t.1.env = input.env) s8 := by
                  clear hs7h
                  cases r2 with
                  | Err _ =>
                    cases Result.ok_injective hs8
                    rfl
                  | Ok val2 =>
                    iterate 2 rcases bind_eq_ok hs8 with ⟨_, _, hs8⟩
                    rcases bind_eq_ok hs8 with ⟨s9, hs9, hs8a⟩
                    have hs9_env :
                        Sum.elim (fun _ => True)
                          (Sum.elim (fun t => t.1.env = input.env)
                            (fun t => t.2.1.env = input.env)) s9 := by
                      clear hs8a
                      rcases if_eq_ok_sib hs9 with ⟨_, hs9a⟩ | ⟨_, hs9a⟩
                      · cases Result.ok_injective hs9a
                        trivial
                      · iterate 3 rcases bind_eq_ok hs9a with ⟨_, _, hs9a⟩
                        rcases if_eq_ok_sib hs9a with ⟨_, hs9b⟩ | ⟨_, hs9b⟩
                        · cases Result.ok_injective hs9b
                          trivial
                        · iterate 12 rcases bind_eq_ok hs9b with ⟨_, _, hs9b⟩
                          rcases bind_eq_ok hs9b with ⟨input1, hrcp, hs9c⟩
                          have he1 := restore_bootstrap_copy_env_eq_sib hrcp
                          rcases bind_eq_ok hs9c with ⟨⟨r3, _⟩, _, hs9d⟩
                          cases r3 with
                          | Ok _ =>
                            cases Result.ok_injective hs9d
                            exact he1
                          | Err _ =>
                            cases Result.ok_injective hs9d
                            exact he1
                    cases s9 with
                    | inl _ =>
                      rcases bind_eq_ok hs8a with ⟨_, _, hs8b⟩
                      cases Result.ok_injective hs8b
                      rfl
                    | inr s10 =>
                      cases s10 with
                      | inl _ => cases Result.ok_injective hs8a; exact hs9_env
                      | inr _ => cases Result.ok_injective hs8a; exact hs9_env
                cases s8 with
                | inl _ => cases Result.ok_injective hs7h; exact hs8_env
                | inr _ => cases Result.ok_injective hs7h; exact hs8_env
        cases s7 with
        | inl _ => cases Result.ok_injective hs6b; exact hs7_env
        | inr _ => cases Result.ok_injective hs6b; exact hs7_env
    cases s6 with
    | inl t =>
      cases Result.ok_injective h
      exact hs6_env
    | inr t =>
      rcases t with ⟨i2, i3, r1, s7, i4, i5, a, a1, p, a2, i6, v, i7, i8, r2, r3, r4, i9,
        i10, i11, s8, r5, i12, i13, s9, s10, s11, s12, s13, s14⟩
      have hrec := ih r5 i2 i3 r1 s7 i4 i5 a a1 p a2 i6 v i7 i8 r2 r3 r4 i9 i10 i11 s8
        i12 i13 s9 s10 s11 s12 s13 s14 out h
      dsimp only [Sum.elim] at hs6_env
      cases out with
      | inl _ => exact hrec.trans hs6_env
      | inr _ => exact hrec.trans hs6_env

private theorem read_module_loop0_env_eq_sib (mapped_owners : Slice Std.U32) :
    ∀ (input : Kernel.parse.Input) (image : Kernel.flat.Image)
      (reader : Kernel.parse.artifact.wire.Reader) (seen : Slice Std.U64)
      (seen_count : Std.Usize) (module : Std.U32) (hash toolchain : Array Std.U8 32#usize)
      (provenance : Kernel.parse.artifact.manifest.Provenance)
      (nm : alloc.sync.Arc Str) (count : Std.Usize) (direct : alloc.vec.Vec Std.U32)
      (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U8)
      (out : _root_.Sum
        (core.result.Result Kernel.parse.artifact.Installed
          (Kernel.error_ast.Error Kernel.error.Diagnostic) × Kernel.parse.Input ×
          Kernel.parse.artifact.wire.Reader × Slice Std.U64 × Std.Usize)
        (Kernel.parse.artifact.Installed × Kernel.parse.Input ×
          Kernel.parse.artifact.wire.Reader × Slice Std.U64 × Std.Usize)),
      Kernel.parse.artifact.io.bootstrap.read_module_loop0 mapped_owners input image reader
        seen seen_count module hash toolchain provenance nm count direct iter s = .ok out →
      Sum.elim (fun t => t.2.1.env = input.env) (fun t => t.2.1.env = input.env) out := by
  partial_induct Kernel.parse.artifact.io.bootstrap.read_module_loop0
  intro loop ih input image reader seen seen_count module hash toolchain provenance nm count
    direct iter s out h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  rcases bind_eq_ok h with ⟨s1, hs1, h⟩
  have hs1_env :
      Sum.elim (fun t => t.2.1.env = input.env)
        (Sum.elim (fun t => t.1.env = input.env) (fun t => t.2.1.env = input.env)) s1 := by
    clear h ih
    cases o with
    | none =>
      rcases bind_eq_ok hs1 with ⟨_, _, hs1a⟩
      rcases bind_eq_ok hs1a with ⟨⟨r, input1⟩, hrm, hs1b⟩
      have he1 := restore_bootstrap_module_env_eq_sib hrm
      rcases bind_eq_ok hs1b with ⟨s4, hs4, hs1c⟩
      have hs4_env :
          Sum.elim (fun t => t.2.1.env = input.env) (fun t => t.2.1.env = input.env) s4 := by
        clear hs1c
        cases r with
        | Err _ =>
          cases Result.ok_injective hs4
          exact he1
        | Ok _ =>
          rcases bind_eq_ok hs4 with ⟨_, _, hs4a⟩
          rcases bind_eq_ok hs4a with ⟨⟨r1, _⟩, _, hs4b⟩
          rcases bind_eq_ok hs4b with ⟨s6, hs6, hs4c⟩
          have hs6_env :
              Sum.elim (fun t => t.2.1.env = input.env) (fun t => t.2.1.env = input.env) s6 := by
            clear hs4c
            cases r1 with
            | Err _ => cases Result.ok_injective hs6; exact he1
            | Ok _ =>
              rcases bind_eq_ok hs6 with ⟨⟨r2, _⟩, _, hs6a⟩
              rcases bind_eq_ok hs6a with ⟨s7, hs7, hs6b⟩
              have hs7_env :
                  Sum.elim (fun t => t.2.1.env = input.env) (fun t => t.2.1.env = input.env) s7 := by
                clear hs6b
                cases r2 with
                | Err _ => cases Result.ok_injective hs7; exact he1
                | Ok _ =>
                  rcases bind_eq_ok hs7 with ⟨⟨r3, _⟩, _, hs7a⟩
                  rcases bind_eq_ok hs7a with ⟨s8, hs8, hs7b⟩
                  have hs8_env :
                      Sum.elim (fun t => t.2.1.env = input.env) (fun t => t.2.1.env = input.env) s8 := by
                    clear hs7b
                    cases r3 with
                    | Err _ => cases Result.ok_injective hs8; exact he1
                    | Ok _ =>
                      rcases bind_eq_ok hs8 with ⟨_, _, hs8a⟩
                      rcases bind_eq_ok hs8a with ⟨⟨r4, _⟩, _, hs8b⟩
                      rcases bind_eq_ok hs8b with ⟨s9, hs9, hs8c⟩
                      have hs9_env :
                          Sum.elim (fun t => t.2.1.env = input.env) (fun t => t.2.1.env = input.env) s9 := by
                        clear hs8c
                        cases r4 with
                        | Err _ => cases Result.ok_injective hs9; exact he1
                        | Ok _ =>
                          iterate 3 rcases bind_eq_ok hs9 with ⟨_, _, hs9⟩
                          rcases bind_eq_ok hs9 with ⟨s10, hs10, hs9a⟩
                          have he10 := read_module_loop0_loop0_env_eq_sib mapped_owners
                            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs10
                          cases s10 with
                          | inl t =>
                            rcases t with ⟨i1, i2, r5, s11, i3⟩
                            cases Result.ok_injective hs9a
                            exact he10.trans he1
                          | inr _ =>
                            cases Result.ok_injective hs9a
                            exact he10.trans he1
                      cases s9 with
                      | inl _ => cases Result.ok_injective hs8c; exact hs9_env
                      | inr _ => cases Result.ok_injective hs8c; exact hs9_env
                  cases s8 with
                  | inl _ => cases Result.ok_injective hs7b; exact hs8_env
                  | inr _ => cases Result.ok_injective hs7b; exact hs8_env
              cases s7 with
              | inl _ => cases Result.ok_injective hs6b; exact hs7_env
              | inr _ => cases Result.ok_injective hs6b; exact hs7_env
          cases s6 with
          | inl _ => cases Result.ok_injective hs4c; exact hs6_env
          | inr _ => cases Result.ok_injective hs4c; exact hs6_env
      cases s4 with
      | inl _ => cases Result.ok_injective hs1c; exact hs4_env
      | inr _ => cases Result.ok_injective hs1c; exact hs4_env
    | some _ =>
      rcases bind_eq_ok hs1 with ⟨⟨r, _⟩, _, hs1a⟩
      cases r with
      | Err _ => cases Result.ok_injective hs1a; rfl
      | Ok _ =>
        rcases bind_eq_ok hs1a with ⟨_, _, hs1b⟩
        cases Result.ok_injective hs1b
        rfl
  cases s1 with
  | inl _ => cases Result.ok_injective h; exact hs1_env
  | inr s2 =>
    cases s2 with
    | inl t =>
      rcases t with ⟨i, i1, r, s3, i2, i3, a, a1, p, a2, i4, v, r1, s4⟩
      have hrec := ih i i1 r s3 i2 i3 a a1 p a2 i4 v r1 s4 out h
      dsimp only [Sum.elim] at hs1_env
      cases out with
      | inl _ => exact hrec.trans hs1_env
      | inr _ => exact hrec.trans hs1_env
    | inr _ => cases Result.ok_injective h; exact hs1_env

private theorem read_module_env_eq_sib
    {input input' : Kernel.parse.Input} {image : Kernel.flat.Image}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {mapped_owners : Slice Std.U32} {seen seen' : Slice Std.U64}
    {seen_count seen_count' : Std.Usize} {module : Std.U32}
    {hash toolchain : Array Std.U8 32#usize}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {r : core.result.Result Kernel.parse.artifact.Installed
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.artifact.io.bootstrap.read_module input image reader mapped_owners seen
        seen_count module hash toolchain provenance =
        .ok (r, input', reader', seen', seen_count')) :
    input'.env = input.env := by
  unfold Kernel.parse.artifact.io.bootstrap.read_module at h
  rcases bind_eq_ok h with ⟨⟨r0, _⟩, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, h⟩
    rcases Prod.mk.inj h with ⟨rfl, -⟩; rfl
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r1, _⟩, _, h⟩
    cases r1 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, h⟩
      rcases Prod.mk.inj h with ⟨rfl, -⟩; rfl
    | Ok _ =>
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      have hes := read_module_loop0_env_eq_sib mapped_owners
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
      cases s with
      | inl _ =>
        cases Result.ok_injective h
        exact hes
      | inr t =>
        rcases t with ⟨i, inp1, r2, seen1, sc1⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, h⟩
        rcases Prod.mk.inj h with ⟨rfl, -⟩
        exact hes

private theorem decode_bootstrap_registry_loop0_loop0_env_eq_sib
    (sections : Slice (Std.U32 × (Array Std.U8 32#usize))) :
    ∀ (iter : core.slice.iter.Iter (Std.U32 × (Array Std.U8 32#usize)))
      (input : Kernel.parse.Input) (image : Kernel.flat.Image)
      (toolchain : Array Std.U8 32#usize) (bootstrap : Slice Std.U8) (length : Std.Usize)
      (reader : Kernel.parse.artifact.wire.Reader) (val : Std.Usize)
      (r : Kernel.parse.artifact.wire.Reader) (pad val1 owners_start : Std.Usize)
      (val2 : Slice Std.U8) (r1 : core.ops.range.Range Std.Usize)
      (mapped_owners : Slice Std.U32)
      (declaration_records : core.iter.adapters.enumerate.Enumerate
        (core.slice.iter.ChunksExact Std.U32))
      (seen : alloc.vec.Vec Std.U64) (seen_count : Std.Usize)
      (s s1 : Slice Std.U8) (i i1 i2 i3 i4 : Std.Usize)
      (s2 s3 s4 s5 s6 val3 s7 s8 s9 : Slice Std.U8) (s10 : Slice Std.U32) (s11 : Slice Std.U8)
      (out : _root_.Sum
        (core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic) × Kernel.parse.Input)
        (_root_.Sum
          (core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic) × Kernel.parse.Input)
          (Kernel.error_ast.Error Kernel.error.Diagnostic × Kernel.parse.Input))),
      Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0 sections iter input
        image toolchain bootstrap length reader val r pad val1 owners_start val2 r1 mapped_owners
        declaration_records seen seen_count s s1 i i1 i2 i3 i4 s2 s3 s4 s5 s6 val3 s7 s8 s9 s10
        s11 = .ok out →
      Sum.elim (fun p => p.2.env = input.env)
        (Sum.elim (fun p => p.2.env = input.env) (fun p => p.2.env = input.env)) out := by
  partial_induct Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0
  intro loop ih iter input image toolchain bootstrap length reader val r pad val1 owners_start
    val2 r1 mapped_owners declaration_records seen seen_count s s1 i i1 i2 i3 i4 s2 s3 s4 s5 s6
    val3 s7 s8 s9 s10 s11 out h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      rfl
    · iterate 3 rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨input1, hfin, h⟩
      have he1 := finish_bootstrap_declarations_env_eq_sib hfin
      rcases bind_eq_ok h with ⟨b, _, h⟩
      rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h
        exact he1
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h
        exact he1
  | some p =>
    rcases p with ⟨module, hash⟩
    rcases bind_eq_ok h with ⟨⟨r2, identities⟩, _, h⟩
    rcases bind_eq_ok h with ⟨s12, hs12, h⟩
    have hs12_env :
        Sum.elim (fun _ => True)
          (Sum.elim (fun t => t.1.env = input.env) (fun p => p.2.env = input.env)) s12 := by
      clear h ih
      cases r2 with
      | Err _ => cases Result.ok_injective hs12; trivial
      | Ok val4 =>
        rcases bind_eq_ok hs12 with ⟨s13, hs13, hs12_cont⟩
        have hs13_env :
            Sum.elim (fun _ => True)
              (Sum.elim (fun t => t.1.env = input.env)
                (Sum.elim (fun _ => True) (fun p => p.2.env = input.env))) s13 := by
          clear hs12_cont
          rcases if_eq_ok_sib hs13 with ⟨_, hs13a⟩ | ⟨_, hs13a⟩
          · cases Result.ok_injective hs13a; trivial
          · rcases bind_eq_ok hs13a with ⟨⟨r3, identities1⟩, _, hs13b⟩
            cases r3 with
            | Err _ => cases Result.ok_injective hs13b; trivial
            | Ok val5 =>
              rcases bind_eq_ok hs13b with ⟨b, _, hs13c⟩
              rcases if_eq_ok_sib hs13c with ⟨_, hs13d⟩ | ⟨_, hs13d⟩
              · cases Result.ok_injective hs13d; trivial
              · rcases bind_eq_ok hs13d with ⟨⟨r4, identities2⟩, _, hs13e⟩
                rcases bind_eq_ok hs13e with ⟨s14, hs14, hs13f⟩
                have hs14_env :
                    Sum.elim (fun _ => True)
                      (Sum.elim (fun t => t.1.env = input.env)
                        (fun t => t.2.1.env = input.env)) s14 := by
                  clear hs13f
                  cases r4 with
                  | Err _ => cases Result.ok_injective hs14; trivial
                  | Ok val6 =>
                    rcases bind_eq_ok hs14 with ⟨s15, _, hs14a⟩
                    cases s15 with
                    | inr _ => cases Result.ok_injective hs14a; trivial
                    | inl t =>
                      rcases t with ⟨identities3, iter2, provenance⟩
                      rcases bind_eq_ok hs14a with ⟨⟨s16, deref_mut_back⟩, _, hs14b⟩
                      rcases bind_eq_ok hs14b with ⟨⟨r5, input1, reader1, s17, sc1⟩, hrm, hs14c⟩
                      have he1 := read_module_env_eq_sib hrm
                      cases r5 with
                      | Err _ => cases Result.ok_injective hs14c; exact he1
                      | Ok _ =>
                        iterate 2 rcases bind_eq_ok hs14c with ⟨_, _, hs14c⟩
                        cases Result.ok_injective hs14c
                        exact he1
                rcases bind_eq_ok hs13f with ⟨s15, hs15, hs13g⟩
                have hs15_env :
                    Sum.elim (fun t => t.2.1.env = input.env) (fun t => t.1.env = input.env) s15 := by
                  clear hs13g
                  cases s14 with
                  | inl p1 =>
                    rcases p1 with ⟨_, _⟩
                    cases Result.ok_injective hs15
                    rfl
                  | inr s16 =>
                    cases s16 with
                    | inl _ => cases Result.ok_injective hs15; exact hs14_env
                    | inr _ => cases Result.ok_injective hs15; exact hs14_env
                cases s15 with
                | inl t =>
                  rcases t with ⟨_, _, _⟩
                  cases Result.ok_injective hs13g
                  exact hs15_env
                | inr _ =>
                  cases Result.ok_injective hs13g
                  exact hs15_env
        rcases bind_eq_ok hs12_cont with ⟨s14b, hs14b, hs12_fin⟩
        have hs14b_env :
            Sum.elim (fun _ => True)
              (Sum.elim (fun t => t.1.env = input.env) (fun p => p.2.env = input.env)) s14b := by
          clear hs12_fin
          cases s13 with
          | inl _ =>
            rcases bind_eq_ok hs14b with ⟨_, _, hs14c⟩
            cases Result.ok_injective hs14c
            trivial
          | inr s15 =>
            cases s15 with
            | inl _ => cases Result.ok_injective hs14b; exact hs13_env
            | inr s16 =>
              cases s16 with
              | inl _ => cases Result.ok_injective hs14b; trivial
              | inr _ => cases Result.ok_injective hs14b; exact hs13_env
        cases s14b with
        | inl _ => cases Result.ok_injective hs12_fin; exact hs14b_env
        | inr _ => cases Result.ok_injective hs12_fin; exact hs14b_env
    rcases bind_eq_ok h with ⟨s13, hs13, h⟩
    have hs13_env :
        Sum.elim (fun p => p.2.env = input.env) (fun t => t.1.env = input.env) s13 := by
      clear h ih
      cases s12 with
      | inl p1 =>
        rcases p1 with ⟨_, _⟩
        cases Result.ok_injective hs13
        rfl
      | inr s14 =>
        cases s14 with
        | inl _ => cases Result.ok_injective hs13; exact hs12_env
        | inr _ => cases Result.ok_injective hs13; exact hs12_env
    cases s13 with
    | inl _ => cases Result.ok_injective h; exact hs13_env
    | inr t =>
      rcases t with ⟨i5, i6, a, s14, i7, r3, i8, r4, i9, i10, i11, s15, r5, s16, e, v, i12,
        i13, s17, s18, i14, i15, i16, i17, i18, s19, s20, s21, s22, s23, s24, s25, s26, s27,
        s28, s29⟩
      have hrec := ih i13 i5 i6 a s14 i7 r3 i8 r4 i9 i10 i11 s15 r5 s16 e v i12 s17 s18 i14
        i15 i16 i17 i18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 out h
      dsimp only [Sum.elim] at hs13_env
      cases out with
      | inl _ => exact hrec.trans hs13_env
      | inr s_out =>
        cases s_out with
        | inl _ => exact hrec.trans hs13_env
        | inr _ => exact hrec.trans hs13_env

private theorem decode_bootstrap_registry_loop0_env_eq_sib
    (sections : Slice (Std.U32 × (Array Std.U8 32#usize)))
    (input : Kernel.parse.Input) (image : Kernel.flat.Image)
    (toolchain : Array Std.U8 32#usize) (bootstrap : Slice Std.U8) (length : Std.Usize)
    (reader : Kernel.parse.artifact.wire.Reader) (val : Std.Usize)
    (r : Kernel.parse.artifact.wire.Reader) (pad val1 owners_start : Std.Usize)
    (val2 : Slice Std.U8) (r1 : core.ops.range.Range Std.Usize)
    (mapped_owners : Slice Std.U32)
    (s s1 : Slice Std.U8) (i i1 i2 i3 i4 : Std.Usize)
    (s2 s3 s4 s5 s6 val3 s7 s8 : Slice Std.U8) (s9 : Slice Std.U32) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U32))
      (declaration_records : core.iter.adapters.enumerate.Enumerate
        (core.slice.iter.ChunksExact Std.U32))
      (out : _root_.Sum (Kernel.error_ast.Error Kernel.error.Diagnostic)
        (_root_.Sum
          (core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic) × Kernel.parse.Input)
          (core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic) × Kernel.parse.Input))),
      Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0 sections iter input image
        toolchain bootstrap length reader val r pad val1 owners_start val2 r1 mapped_owners
        declaration_records s s1 i i1 i2 i3 i4 s2 s3 s4 s5 s6 val3 s7 s8 s9 = .ok out →
      Sum.elim (fun _ => True)
        (Sum.elim (fun p => p.2.env = input.env) (fun p => p.2.env = input.env)) out := by
  partial_induct Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0
  intro loop ih iter declaration_records out h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases bind_eq_ok h with ⟨⟨o1, decl_rec1⟩, _, h⟩
    rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      trivial
    · iterate 3 rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨s10, hs10, h⟩
      have he10 := decode_bootstrap_registry_loop0_loop0_env_eq_sib sections
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs10
      cases s10 with
      | inl _ => cases Result.ok_injective h; exact he10
      | inr s11 =>
        cases s11 with
        | inl _ => cases Result.ok_injective h; exact he10
        | inr p =>
          rcases p with ⟨_, _⟩
          cases Result.ok_injective h
          exact he10
  | some p =>
    rcases p with ⟨nm, slot⟩
    rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
    · exact ih iter1 declaration_records out h
    · rcases bind_eq_ok h with ⟨⟨o1, decl_rec1⟩, _, h⟩
      rcases bind_eq_ok h with ⟨b, _, h⟩
      rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
      · exact ih iter1 decl_rec1 out h
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h
        trivial

/-- `parse.artifact.io.bootstrap.decode_bootstrap_registry` preserves `input.env` on every return
(`Ok` and `Err`). -/
theorem decode_bootstrap_registry_env_eq
    {input input' : Kernel.parse.Input}
    {image : Kernel.flat.Image}
    {sections : Slice (Std.U32 × (Array Std.U8 32#usize))}
    {toolchain : Array Std.U8 32#usize}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry
        input image sections toolchain = .ok (r, input')) :
    input'.env = input.env := by
  unfold Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry at h
  iterate 2 rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨r0, _⟩, _, h⟩
  cases r0 with
  | Err _ => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
  | Ok _ =>
    rcases bind_eq_ok h with ⟨b, _, h⟩
    rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
    · rcases bind_eq_ok h with ⟨⟨r1, _⟩, _, h⟩
      cases r1 with
      | Err _ => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
      | Ok _ =>
        rcases bind_eq_ok h with ⟨b1, _, h⟩
        rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨⟨r2, _⟩, _, h⟩
          cases r2 with
          | Err _ => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
          | Ok _ =>
            rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
            · rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
            · iterate 2 rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨⟨r3, _⟩, _, h⟩
              cases r3 with
              | Err _ => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
              | Ok _ =>
                iterate 6 rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨⟨r4, _⟩, _, h⟩
                cases r4 with
                | Err _ => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
                | Ok _ =>
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases bind_eq_ok h with ⟨⟨b2, _⟩, _, h⟩
                  rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
                  · rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
                  · rcases bind_eq_ok h with ⟨⟨r5, _⟩, _, h⟩
                    cases r5 with
                    | Err _ => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
                    | Ok _ =>
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
                      · rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
                      · iterate 3 rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases bind_eq_ok h with ⟨⟨r6, _⟩, _, h⟩
                        cases r6 with
                        | Err _ => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
                        | Ok _ =>
                          iterate 8 rcases bind_eq_ok h with ⟨_, _, h⟩
                          rcases bind_eq_ok h with ⟨s2, hs2, h⟩
                          have he2 := decode_bootstrap_registry_loop0_env_eq_sib sections
                            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs2
                          cases s2 with
                          | inl _ =>
                            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
                          | inr s3 =>
                            cases s3 with
                            | inl p =>
                              cases Result.ok_injective h
                              exact he2
                            | inr p =>
                              cases Result.ok_injective h
                              exact he2

/-! ## `snapshot.load_bootstrap_mapped` and `snapshot.load_bootstrap_mapped_root` -/

/-- On an `Ok` return, `snapshot.load_bootstrap_mapped` produces a `parse.Input` whose `env.names`
and `env.name_keys` arenas satisfy `SessionArenaBackingWF` and `SessionBaseSealedWF`, have empty
tails, `private = false`, `leases = 0#usize`, equal lengths strictly below
`2 ^ System.Platform.numBits`, `compact_name_intern = none`, and `written = none`. -/
theorem snapshot_load_bootstrap_mapped_backing_wf
    {backing : alloc.sync.Arc (Dyn (fun (_dyn : Type) => core.convert.AsRef _dyn (Slice Std.U8)))}
    {sections : Slice (Std.U32 × (Array Std.U8 32#usize))}
    {toolchain : Array Std.U8 32#usize}
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {input' : Kernel.parse.Input}
    (h : Kernel.snapshot.load_bootstrap_mapped backing sections toolchain threads =
        .ok (.Ok input')) :
    SessionArenaBackingWF input'.env.names ∧
    SessionArenaBackingWF input'.env.name_keys ∧
    SessionBaseSealedWF input'.env.names.base.deref ∧
    input'.env.names.tail.val = [] ∧
    SessionBaseSealedWF input'.env.name_keys.base.deref ∧
    input'.env.name_keys.tail.val = [] ∧
    input'.env.names.private = false ∧
    input'.env.names.leases = 0#usize ∧
    input'.env.name_keys.private = false ∧
    input'.env.name_keys.leases = 0#usize ∧
    sessionArenaLen input'.env.name_keys = sessionArenaLen input'.env.names ∧
    sessionArenaLen input'.env.names < 2 ^ System.Platform.numBits ∧
    sessionArenaLen input'.env.name_keys < 2 ^ System.Platform.numBits ∧
    input'.env.compact_name_intern = none ∧
    input'.env.written = none := by
  unfold Kernel.snapshot.load_bootstrap_mapped at h
  rcases bind_eq_ok h with ⟨r, _, h⟩
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok val =>
    rcases bind_eq_ok h with ⟨a, _, h⟩
    rcases bind_eq_ok h with ⟨r1, hfi, h⟩
    cases r1 with
    | Err _ => cases Result.ok_injective h
    | Ok val1 =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨r2, val2⟩, hdec, h⟩
      cases r2 with
      | Err _ =>
        iterate 3 rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h
      | Ok _ =>
        rcases bind_eq_ok h with ⟨r3, _, h⟩
        cases r3 with
        | Err _ =>
          iterate 3 rcases bind_eq_ok h with ⟨_, _, h⟩
          cases Result.ok_injective h
        | Ok _ =>
          cases Result.ok_injective h
          have henv : input'.env = val1.env := decode_bootstrap_registry_env_eq hdec
          rcases snapshot_thaw_from_image_backing_wf hfi with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩
          rw [henv]
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- On an `Ok` return, `snapshot.load_bootstrap_mapped_root` produces a `parse.Input` whose
`env.names` and `env.name_keys` arenas satisfy `SessionArenaBackingWF` and `SessionBaseSealedWF`,
have empty tails, `private = false`, `leases = 0#usize`, equal lengths strictly below
`2 ^ System.Platform.numBits`, `compact_name_intern = none`, and `written = none`. -/
theorem snapshot_load_bootstrap_mapped_root_backing_wf
    {backing : alloc.sync.Arc (Dyn (fun (_dyn : Type) => core.convert.AsRef _dyn (Slice Std.U8)))}
    {sections : Slice (Std.U32 × (Array Std.U8 32#usize))}
    {toolchain : Array Std.U8 32#usize}
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {input' : Kernel.parse.Input}
    (h : Kernel.snapshot.load_bootstrap_mapped_root backing sections toolchain threads =
        .ok (.Ok input')) :
    SessionArenaBackingWF input'.env.names ∧
    SessionArenaBackingWF input'.env.name_keys ∧
    SessionBaseSealedWF input'.env.names.base.deref ∧
    input'.env.names.tail.val = [] ∧
    SessionBaseSealedWF input'.env.name_keys.base.deref ∧
    input'.env.name_keys.tail.val = [] ∧
    input'.env.names.private = false ∧
    input'.env.names.leases = 0#usize ∧
    input'.env.name_keys.private = false ∧
    input'.env.name_keys.leases = 0#usize ∧
    sessionArenaLen input'.env.name_keys = sessionArenaLen input'.env.names ∧
    sessionArenaLen input'.env.names < 2 ^ System.Platform.numBits ∧
    sessionArenaLen input'.env.name_keys < 2 ^ System.Platform.numBits ∧
    input'.env.compact_name_intern = none ∧
    input'.env.written = none := by
  unfold Kernel.snapshot.load_bootstrap_mapped_root at h
  rcases bind_eq_ok h with ⟨r, hload, hmap⟩
  cases r with
  | Err _ =>
    simp only [core.result.Result.map] at hmap
    cases Result.ok_injective hmap
  | Ok val =>
    simp only [core.result.Result.map,
      Kernel.parse.Input.into_root.Insts.CoreOpsFunctionFnOnceTupleInputInput.call_once] at hmap
    rcases bind_eq_ok hmap with ⟨y, hy, hok⟩
    cases Result.ok_injective hok
    unfold Kernel.parse.Input.into_root at hy
    cases Result.ok_injective hy
    simpa using snapshot_load_bootstrap_mapped_backing_wf hload

end LeapRefinement.Reader
