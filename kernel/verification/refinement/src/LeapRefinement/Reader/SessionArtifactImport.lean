module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionLifecycle
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionNameIntern
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionInputBacking
public import LeapRefinement.Reader.SessionIndexRollback
public import LeapRefinement.Reader.SessionArtifactArena
public import LeapRefinement.Reader.SessionArtifactLifecycle

/-!
# Artifact Import Composition (`import_hashed_artifact`, `import_module_artifact`)

Composes the outer artifact lifecycle (`open_module_artifact`, `rollback_module_artifact`,
`commit_artifact_checkpoint`) with `parse.artifact.replay` and `InstalledRows.from_owned_loop`:

- `parse_artifact_installed_rows_from_owned_loop_bounded`: bounds every display name produced by
  `InstalledRows.from_owned_loop` below `bound` and determines its exact length.
- `parse_artifact_import_source_bounds_through_commits`: transports all three source handle vectors
  (`rows.declarations`, `rows.names`, `display_names`) through module and publication commits without
  making any claim about packed entries stored in `views.artifacts`.
- `parse_artifact_import_hashed_artifact_inv` and `parse_artifact_io_import_module_artifact_inv`:
  preserve `SessionArtifactInv`, arena-length monotonicity, and `env.written = none` across all
  normal returns of `import_hashed_artifact` and `import_module_artifact`, tracking the exact
  residual checkpoint stack depth (`0`, `1`, or `2` extra frames) on every error return.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint
open LeapRefinement.Reader.SessionIndexRollback
open LeapRefinement.Reader.IndexBounds
open LeapRefinement.Reader.IndexRollback

/-! ## Section 1: Private Helpers -/

private theorem vec_index_mem_sai {T : Type _} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok x) :
    x ∈ v.val := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index Slice.index_usize at h
  cases hget : v.slice.val[i.val]? with
  | none => simp [hget] at h
  | some y =>
    simp [hget] at h
    subst h
    obtain ⟨hlt, hy⟩ := List.getElem?_eq_some_iff.mp hget
    rw [← hy]
    exact List.getElem_mem hlt

private theorem commit_artifact_checkpoint_ok_inner_sai
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    (h : Kernel.parse.artifact.Input.commit_artifact_checkpoint self cp = .ok (.Ok (), self')) :
    Kernel.parse.transaction.Input.commit_checkpoint self cp = .ok (.Ok (), self') := by
  unfold Kernel.parse.artifact.Input.commit_artifact_checkpoint at h
  rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hcc, h⟩
  cases r1 with
  | Ok u =>
    cases u
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact hcc
  | Err e1 =>
    rcases bind_eq_ok h with ⟨⟨r2, self2⟩, _, h⟩
    cases r2 with
    | Ok _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨hEq, -⟩
      cases hEq
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨hEq, -⟩
      cases hEq

/-! ## Section 2: Display-Name Loop and Source Bounds Through Both Commits -/

/-- `parse.artifact.InstalledRows.from_owned_loop` preserves handle boundedness below `bound` on
`display_names` whenever every declaration in `r.declarations` is `< bound` and
`input.views.copy_of` values are bounded by `bound`, and appends exactly
`r.declarations.val.length - i.val` display names. -/
theorem parse_artifact_installed_rows_from_owned_loop_bounded
    {input : Kernel.parse.Input} {r : Kernel.parse.artifact.arena.Rows}
    {display_names display_names' : alloc.vec.Vec Std.U32} {i : Std.Usize} {bound : Nat}
    (hcopy : SessionMapValuesBounded input.views.copy_of bound)
    (hinit : ∀ d ∈ display_names.val, d.val < bound)
    (hdecls : ∀ d ∈ r.declarations.val, d.val < bound)
    (h : Kernel.parse.artifact.InstalledRows.from_owned_loop input r display_names i =
      .ok display_names') :
    (∀ d ∈ display_names'.val, d.val < bound) ∧
    display_names'.val.length = display_names.val.length + (r.declarations.val.length - i.val) := by
  suffices ∀ k (dn : alloc.vec.Vec Std.U32) (idx : Std.Usize),
      r.declarations.val.length - idx.val = k →
      (∀ d ∈ dn.val, d.val < bound) →
      Kernel.parse.artifact.InstalledRows.from_owned_loop input r dn idx = .ok display_names' →
      (∀ d ∈ display_names'.val, d.val < bound) ∧
      display_names'.val.length = dn.val.length + k by
    exact this (r.declarations.val.length - i.val) display_names i rfl hinit h
  intro k
  induction k with
  | zero =>
    intro dn idx hk hcur hstep
    rw [Kernel.parse.artifact.InstalledRows.from_owned_loop.eq_def] at hstep
    have hnot : ¬ (idx < alloc.vec.Vec.len r.declarations) := by
      change ¬ (idx.val < (alloc.vec.Vec.len r.declarations).val)
      have hlen : (alloc.vec.Vec.len r.declarations).val = r.declarations.val.length := rfl
      omega
    simp only [hnot, ↓reduceIte] at hstep
    cases Result.ok_injective hstep
    exact ⟨hcur, by omega⟩
  | succ k ih =>
    intro dn idx hk hcur hstep
    rw [Kernel.parse.artifact.InstalledRows.from_owned_loop.eq_def] at hstep
    have hlen : (alloc.vec.Vec.len r.declarations).val = r.declarations.val.length := rfl
    have hlt : idx < alloc.vec.Vec.len r.declarations := by
      change idx.val < (alloc.vec.Vec.len r.declarations).val
      omega
    simp only [hlt, ↓reduceIte] at hstep
    rcases bind_eq_ok hstep with ⟨i2, hidx, hstep⟩
    rcases bind_eq_ok hstep with ⟨i3, hdn, hstep⟩
    rcases bind_eq_ok hstep with ⟨dn1, hpush, hstep⟩
    rcases bind_eq_ok hstep with ⟨i4, hi4, hstep⟩
    have hi2_bnd : i2.val < bound := hdecls i2 (vec_index_mem_sai hidx)
    have hi3_bnd : i3.val < bound := parse_views_committed_display_name_bounded hcopy hi2_bnd hdn
    have hpush_val : dn1.val = dn.val ++ [i3] := vec_push_ok_spec hpush
    have hdn1_bnd : ∀ d ∈ dn1.val, d.val < bound := by
      intro d hd
      rw [hpush_val, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hcur d hd
      · exact hi3_bnd
    have hroom : idx.val < Usize.max := Nat.lt_of_lt_of_le hlt r.declarations.property
    have hi4_eq : i4 = Std.Usize.wrapping_add idx 1#usize :=
      (Result.ok_injective hi4).symm
    have hi4_val : i4.val = idx.val + 1 := by
      rw [hi4_eq]
      exact IndexBounds.succ_val hroom
    have hk' : r.declarations.val.length - i4.val = k := by omega
    obtain ⟨hout_bnd, hout_len⟩ := ih dn1 i4 hk' hdn1_bnd hstep
    refine ⟨hout_bnd, ?_⟩
    rw [hout_len, hpush_val, List.length_append, List.length_singleton]
    omega

/-- Source-bound preservation across the `Ok` path of artifact import (`replay` → module
`commit_artifact_checkpoint` → `InstalledRows.from_owned_loop` → `views.artifacts` update →
publication `commit_artifact_checkpoint`): all three source vectors (`rows.declarations`,
`rows.names`, and `display_names`) remain strictly below the final committed
`sessionArenaLen self4.env.names = sessionArenaLen self2.env.names`, and
`display_names.val.length = rows.declarations.val.length`. Makes no claim about packed entries
serialized by `MappedArtifactRows.from_owned` or persisted in `views.artifacts`. -/
theorem parse_artifact_import_source_bounds_through_commits (w64 : System.Platform.numBits = 64)
    {self1 self2 self3 self4 : Kernel.parse.Input}
    {reader : Kernel.parse.artifact.wire.Reader}
    {module : Kernel.parse.artifact.Module}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {rows : Kernel.parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array Std.U8 32#usize × Std.U32)}
    {cpMod cpPub : Kernel.parse.transaction.Checkpoint}
    {display_names : alloc.vec.Vec Std.U32}
    {m : Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.parse.artifact.Installed)}
    {bs niBs : List Nat} {bPub bMod : Nat}
    (hwf1 : SessionCoreWF self1)
    (hfn1 : SessionArenaFlatOK self1.env.names)
    (hfk1 : SessionArenaFlatOK self1.env.name_keys)
    (hbK1 : SessionArenaBackingWF self1.env.name_keys)
    (hcop1 : SessionViewsCopiesInv self1 (bs ++ [bPub, bMod]))
    (hni1 : SessionNameInternFrames self1.env.name_intern niBs)
    (hrep : Kernel.parse.artifact.replay self1 reader module provenance =
      .ok (.Ok (rows, addresses), self2))
    (hcm : Kernel.parse.artifact.Input.commit_artifact_checkpoint self2 cpMod = .ok (.Ok (), self3))
    (hdn : Kernel.parse.artifact.InstalledRows.from_owned_loop self3 rows
      (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len rows.declarations)) 0#usize =
      .ok display_names)
    (hcp : Kernel.parse.artifact.Input.commit_artifact_checkpoint
      { self3 with views := { self3.views with artifacts := m } } cpPub = .ok (.Ok (), self4)) :
    sessionArenaLen self4.env.names = sessionArenaLen self2.env.names ∧
    (∀ d ∈ rows.declarations.val, d.val < sessionArenaLen self4.env.names) ∧
    (∀ n ∈ rows.names.val, n.val < sessionArenaLen self4.env.names) ∧
    (∀ dn ∈ display_names.val, dn.val < sessionArenaLen self4.env.names) ∧
    display_names.val.length = rows.declarations.val.length := by
  obtain ⟨hdi2, hrepOk⟩ := parse_artifact_replay_inv w64 hwf1 hbK1 hcop1 hni1 hrep
  obtain ⟨hdecls2, hnames2⟩ := hrepOk rows addresses rfl
  have hfn2 : SessionArenaFlatOK self2.env.names :=
    sessionArenaFlatOK_of_base_eq hfn1 hdi2.2.1
  have hfk2 : SessionArenaFlatOK self2.env.name_keys :=
    sessionArenaFlatOK_of_base_eq hfk1 hdi2.2.2.1
  have hcop2 : SessionViewsCopiesInv self2 ((bs ++ [bPub]) ++ [bMod]) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hdi2.2.2.2.1
  have hcc1 := commit_artifact_checkpoint_ok_inner_sai hcm
  obtain ⟨hwf3, hfn3, hfk3, _, _, hcop3Ok, _⟩ :=
    parse_transaction_commit_checkpoint_copies_inv w64 hdi2.1 hfn2 hfk2 hcop2 hcc1
  obtain ⟨hlenN3, _⟩ :=
    parse_transaction_commit_checkpoint_arena_len_eq w64 hdi2.1 hfn2 hfk2 hcc1
  have hcop3 := hcop3Ok rfl
  have hdecls3 : ∀ d ∈ rows.declarations.val, d.val < sessionArenaLen self3.env.names := by
    intro d hd; rw [hlenN3]; exact hdecls2 d hd
  have hinit0 : ∀ d ∈ (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len rows.declarations)).val,
      d.val < sessionArenaLen self3.env.names := by
    intro d hd; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hd
  obtain ⟨hdn3, hdnLen⟩ :=
    parse_artifact_installed_rows_from_owned_loop_bounded hcop3.2.2.1 hinit0 hdecls3 hdn
  have hcc2 := commit_artifact_checkpoint_ok_inner_sai hcp
  have hwf3_m : SessionCoreWF { self3 with views := { self3.views with artifacts := m } } := hwf3
  have hfn3_m : SessionArenaFlatOK
      ({ self3 with views := { self3.views with artifacts := m } }).env.names := hfn3
  have hfk3_m : SessionArenaFlatOK
      ({ self3 with views := { self3.views with artifacts := m } }).env.name_keys := hfk3
  obtain ⟨hlenN4, _⟩ :=
    parse_transaction_commit_checkpoint_arena_len_eq w64 hwf3_m hfn3_m hfk3_m hcc2
  have hlen42 : sessionArenaLen self4.env.names = sessionArenaLen self2.env.names :=
    hlenN4.trans hlenN3
  refine ⟨hlen42, ?_, ?_, ?_, ?_⟩
  · intro d hd; rw [hlen42]; exact hdecls2 d hd
  · intro n hn; rw [hlen42]; exact hnames2 n hn
  · intro dn hdn_mem; rw [hlenN4]; exact hdn3 dn hdn_mem
  · simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using hdnLen

/-! ## Section 3: Top-Level `import_hashed_artifact` and `import_module_artifact` -/

/-- Step-parametric `import_hashed_artifact` for any `SectionHasher H`, replacing only its
`open_module_artifact` call with `openStep`, keeping all three pre-open guards and the entire
post-open continuation inside. -/
noncomputable def importHashedArtifactWith {H : Type _}
    (SectionHasherInst : Kernel.parse.artifact.SectionHasher H)
    (openStep : Kernel.parse.Input → Kernel.parse.artifact.Module →
      Kernel.parse.artifact.ResolvedImports →
      Result ((core.result.Result Kernel.parse.artifact.ModuleCheckpoint
        (Kernel.error_ast.Error Kernel.error.Diagnostic)) × Kernel.parse.Input))
    (self : Kernel.parse.Input) (module : Kernel.parse.artifact.Module)
    (bytes : Slice Std.U8) (expected_hash : Array Std.U8 32#usize) (hasher : H) :
    Result ((core.result.Result Kernel.parse.artifact.manifest.Provenance
      (Kernel.error_ast.Error Kernel.error.Diagnostic)) × Kernel.parse.Input) := do
  let a ← SectionHasherInst.hash hasher bytes
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a expected_hash
  if b
  then
    let e ←
      core.convert.IntoFrom.into
        error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
        "kernel artifact section hash mismatch")
    _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self)
  else
    let r ← parse.artifact.Module.resolve_imports module self
    match r with
    | core.result.Result.Ok val =>
      let reader ← parse.artifact.wire.Reader.new bytes
      let s := alloc.vec.Vec.deref val.modules
      let (r1, reader1) ← parse.artifact.manifest.read reader module s
      match r1 with
      | core.result.Result.Ok val1 =>
        let (r2, self1) ← openStep self module val
        match r2 with
        | core.result.Result.Ok val2 =>
          let (result, self2) ← parse.artifact.replay self1 reader1 module val1
          match result with
          | core.result.Result.Ok result1 =>
            let (rows, addresses) := result1
            let (r3, self3) ←
              parse.artifact.Input.commit_artifact_checkpoint self2 val2.module
            match r3 with
            | core.result.Result.Ok _ =>
              let s1 := alloc.vec.Vec.deref addresses
              let installed_rows ←
                parse.artifact.InstalledRows.from_owned self3 rows s1
              let a1 ←
                alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from
                  module.name
              let a2 ←
                lift (alloc.sync.Arc.new
                  ({
                     «name» := a1,
                     hash := expected_hash,
                     toolchain := module.toolchain,
                     provenance := val1,
                     direct := val.direct,
                     rows := installed_rows
                   } : parse.artifact.Installed))
              let m ←
                storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
                  U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
                  PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
                  self3.views.artifacts module.index a2
              let (r4, self4) ←
                parse.artifact.Input.commit_artifact_checkpoint
                  { self3 with views := { self3.views with artifacts := m } }
                  val2.publication
              match r4 with
              | core.result.Result.Ok _ =>
                _root_.Aeneas.Std.Result.ok (r1, self4)
              | core.result.Result.Err e =>
                _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self4)
            | core.result.Result.Err error1 =>
              let (r4, self4) ←
                parse.transaction.Input.rollback self3 val2.publication
              match r4 with
              | core.result.Result.Ok _ =>
                _root_.Aeneas.Std.Result.ok (core.result.Result.Err error1,
                  self4)
              | core.result.Result.Err e =>
                _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self4)
          | core.result.Result.Err error1 =>
            let (r3, self3) ←
              parse.artifact.Input.rollback_module_artifact self2 val2
            match r3 with
            | core.result.Result.Ok _ =>
              _root_.Aeneas.Std.Result.ok (core.result.Result.Err error1,
                self3)
            | core.result.Result.Err e =>
              _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self3)
        | core.result.Result.Err e =>
          _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self1)
      | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok (r1, self)
    | core.result.Result.Err e =>
      _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self)

private theorem parse_artifact_import_hashed_artifact_eq_with_sai {H : Type _}
    (SectionHasherInst : Kernel.parse.artifact.SectionHasher H)
    (self : Kernel.parse.Input) (module : Kernel.parse.artifact.Module)
    (bytes : Slice Std.U8) (expected_hash : Array Std.U8 32#usize) (hasher : H) :
    Kernel.parse.artifact.Input.import_hashed_artifact SectionHasherInst self module bytes
      expected_hash hasher =
      importHashedArtifactWith SectionHasherInst Kernel.parse.artifact.Input.open_module_artifact
        self module bytes expected_hash hasher := rfl

/-- Normal-return preservation across `importHashedArtifactWith SectionHasherInst openStep` for
any `SectionHasher H` and any `openStep` satisfying `OpenModuleArtifactPost`, matching the exact
conclusion of `parse_artifact_import_hashed_artifact_inv`. -/
theorem parse_artifact_import_hashed_artifact_with_inv (w64 : System.Platform.numBits = 64)
    {H : Type _} {SectionHasherInst : Kernel.parse.artifact.SectionHasher H}
    {openStep : Kernel.parse.Input → Kernel.parse.artifact.Module →
      Kernel.parse.artifact.ResolvedImports →
      Result ((core.result.Result Kernel.parse.artifact.ModuleCheckpoint
        (Kernel.error_ast.Error Kernel.error.Diagnostic)) × Kernel.parse.Input)}
    {self self' : Kernel.parse.Input}
    {module : Kernel.parse.artifact.Module}
    {bytes : Slice Std.U8}
    {expected_hash : Array Std.U8 32#usize}
    {hasher : H}
    {r : core.result.Result Kernel.parse.artifact.manifest.Provenance
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hopen : ∀ {s s' m imps r' bs' niBs' snaps'},
      SessionArtifactInv s bs' niBs' snaps' →
      openStep s m imps = .ok (r', s') →
      OpenModuleArtifactPost s s' r' bs' niBs' snaps')
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : importHashedArtifactWith SectionHasherInst openStep self module bytes expected_hash hasher =
      .ok (r, self')) :
    (self.env.written = none → self'.env.written = none) ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (∀ prov, r = .Ok prov →
      SessionArtifactInv self' bs niBs snaps ∧
      self'.clique = self.clique ∧
      self'.env.compact_name_intern = none) ∧
    (∀ e, r = .Err e →
      (SessionArtifactInv self' bs niBs snaps ∧
       sessionArenaLen self'.env.names = sessionArenaLen self.env.names) ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩) ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                          (L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels),
                           (L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                          (L self.exprs, logicalGet self.exprs)]⟩)) := by
  unfold importHashedArtifactWith at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨b, _, h⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨id, Nat.le_refl _, (fun _ hok => by cases hok), fun _ _ => Or.inl ⟨hinv, rfl⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨r0, _, h⟩
    cases r0 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨id, Nat.le_refl _, (fun _ hok => by cases hok), fun _ _ => Or.inl ⟨hinv, rfl⟩⟩
    | Ok val =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨r1, reader1⟩, _, h⟩
      cases r1 with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨id, Nat.le_refl _, (fun _ hok => by cases hok), fun _ _ => Or.inl ⟨hinv, rfl⟩⟩
      | Ok val1 =>
        rcases bind_eq_ok h with ⟨⟨r2, self1⟩, hopen_eq, h⟩
        obtain ⟨hlenN1, _, hwr1, hopenOk, hopenErr⟩ := hopen hinv hopen_eq
        cases r2 with
        | Err e2 =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          refine ⟨fun hw => hwr1.trans hw, Nat.le_of_eq hlenN1.symm,
            (fun _ hok => by cases hok), fun _ _ => ?_⟩
          rcases hopenErr e2 rfl with h0 | h1 | h2
          · exact Or.inl ⟨h0, hlenN1⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        | Ok val2 =>
          obtain ⟨hpubLen, hmodLen, hpubPos, hclq1, hcni1, hinv1, hbound⟩ :=
            hopenOk val2 rfl
          rcases bind_eq_ok h with ⟨⟨res, self2⟩, hrep, h⟩
          obtain ⟨hdi2, _⟩ :=
            parse_artifact_replay_inv w64 hinv1.1 hinv1.2.2.2.2.1 hinv1.2.2.2.2.2.1
              hinv1.2.2.2.2.2.2.1 hrep
          have him2 : IndexMapsEq self1 self2 := parse_artifact_replay_index_maps_eq hrep
          have hfn2 : SessionArenaFlatOK self2.env.names :=
            sessionArenaFlatOK_of_base_eq hinv1.2.1 hdi2.2.1
          have hfk2 : SessionArenaFlatOK self2.env.name_keys :=
            sessionArenaFlatOK_of_base_eq hinv1.2.2.1 hdi2.2.2.1
          have hbN2 : SessionArenaBackingWF self2.env.names :=
            sessionArenaBackingWF_of_base_eq hinv1.2.2.2.1 hdi2.2.1
          have hbK2 : SessionArenaBackingWF self2.env.name_keys :=
            sessionArenaBackingWF_of_base_eq hinv1.2.2.2.2.1 hdi2.2.2.1
          have hidx2 := sessionIndexNestedWF_of_eq hinv1.2.2.2.2.2.2.2 him2
          have hinv2 : SessionArtifactInv self2
              (bs ++ [val2.publication.names.val, val2.module.names.val])
              (niBs ++ [val2.publication.names.val, val2.module.names.val])
              ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                               (L self.names, logicalGet self.names)],
               snaps.levels ++ [(L self.levels, logicalGet self.levels),
                                (L self.levels, logicalGet self.levels)],
               snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                               (L self.exprs, logicalGet self.exprs)]⟩ :=
            ⟨hdi2.1, hfn2, hfk2, hbN2, hbK2, hdi2.2.2.2.1, hdi2.2.2.2.2.1, hidx2⟩
          have hcni2 : self2.env.compact_name_intern = none := hdi2.2.2.2.2.2.1 hcni1
          have hclq2 : self2.clique = self.clique := hdi2.2.2.2.2.2.2.1.trans hclq1
          have hwr2 : self.env.written = none → self2.env.written = none :=
            fun hw => hdi2.2.2.2.2.2.2.2.1 (hwr1.trans hw)
          have hlen2_ge : sessionArenaLen self.env.names ≤ sessionArenaLen self2.env.names := by
            rw [← hlenN1]; exact hdi2.2.2.2.2.2.2.2.2
          have hmod_le2 : val2.module.names.val ≤ sessionArenaLen self2.env.names := by
            rw [hmodLen]; exact hlen2_ge
          have hpub_le_mod : val2.publication.names.val ≤ val2.module.names.val := by
            rw [hpubLen, hmodLen]
          have hcni2WF_pub : OptionCompactNameInternWF self2.env.compact_name_intern
              val2.publication.names.val := by
            rw [hcni2]; trivial
          have hcni2WF_mod : OptionCompactNameInternWF self2.env.compact_name_intern
              val2.module.names.val := by
            rw [hcni2]; trivial
          have hboundM : ∀ idx v, logicalGet self.names idx = some v →
              v.val < val2.module.names.val := by
            intro idx v hv; rw [hmodLen, ← hpubLen]; exact hbound idx v hv
          cases res with
          | Err err1 =>
            rcases bind_eq_ok h with ⟨⟨r3, self3⟩, hrb, h⟩
            obtain ⟨hwr3, hcni3, hrbOk, hrbErr⟩ :=
              parse_artifact_rollback_module_artifact_inv w64 hinv2 hpubPos hpub_le_mod hmod_le2
                hcni2WF_pub hbound hboundM hrb
            have hcni3_none : self3.env.compact_name_intern = none := hcni3.trans hcni2
            cases r3 with
            | Ok _ =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              obtain ⟨hinv3, hlen3, _, _, _, _, _, _, _⟩ := hrbOk rfl
              have hlen3_eq : sessionArenaLen self3.env.names = sessionArenaLen self.env.names :=
                hlen3.trans hpubLen
              exact ⟨fun hw => hwr3.trans (hwr2 hw), Nat.le_of_eq hlen3_eq.symm,
                (fun _ hok => by cases hok), fun _ _ => Or.inl ⟨hinv3, hlen3_eq⟩⟩
            | Err e3 =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              rcases hrbErr e3 rfl with hself3 | ⟨hinv3, hlen3, _, _, _, _, _, _, _⟩
              · subst self3
                have hinv2' : SessionArtifactInv self2
                    (bs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
                    (niBs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
                    ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                                     (L self.names, logicalGet self.names)],
                     snaps.levels ++ [(L self.levels, logicalGet self.levels),
                                      (L self.levels, logicalGet self.levels)],
                     snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                                     (L self.exprs, logicalGet self.exprs)]⟩ := by
                  simpa only [hpubLen, hmodLen] using hinv2
                exact ⟨hwr2, hlen2_ge, (fun _ hok => by cases hok),
                  fun _ _ => Or.inr (Or.inr ⟨hcni2, hinv2'⟩)⟩
              · have hlen3_eq : sessionArenaLen self3.env.names = sessionArenaLen self.env.names :=
                  hlen3.trans hmodLen
                have hinv3' : SessionArtifactInv self3
                    (bs ++ [sessionArenaLen self.env.names])
                    (niBs ++ [sessionArenaLen self.env.names])
                    ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
                     snaps.levels ++ [(L self.levels, logicalGet self.levels)],
                     snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩ := by
                  simpa only [hpubLen] using hinv3
                exact ⟨fun hw => hwr3.trans (hwr2 hw), Nat.le_of_eq hlen3_eq.symm,
                  (fun _ hok => by cases hok),
                  fun _ _ => Or.inr (Or.inl ⟨hcni3_none, hinv3'⟩)⟩
          | Ok res1 =>
            have hinv2_reassoc : SessionArtifactInv self2
                ((bs ++ [val2.publication.names.val]) ++ [val2.module.names.val])
                ((niBs ++ [val2.publication.names.val]) ++ [val2.module.names.val])
                ⟨(snaps.names ++ [(L self.names, logicalGet self.names)]) ++
                   [(L self.names, logicalGet self.names)],
                 (snaps.levels ++ [(L self.levels, logicalGet self.levels)]) ++
                   [(L self.levels, logicalGet self.levels)],
                 (snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]) ++
                   [(L self.exprs, logicalGet self.exprs)]⟩ := by
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using hinv2
            have hmodPos : 0 < val2.module.names.val := Nat.lt_of_lt_of_le hpubPos hpub_le_mod
            rcases bind_eq_ok h with ⟨⟨r3, self3⟩, hcm, h⟩
            obtain ⟨hwr3, hcni3, hcmOk, hcmErr⟩ :=
              parse_artifact_commit_artifact_checkpoint_inv w64 hinv2_reassoc hmodPos hmod_le2
                hcni2WF_mod hboundM hcm
            have hcni3_none : self3.env.compact_name_intern = none := hcni3.trans hcni2
            have hwr3' : self.env.written = none → self3.env.written = none :=
              fun hw => hwr3.trans (hwr2 hw)
            have hcni3WF_pub : OptionCompactNameInternWF self3.env.compact_name_intern
                val2.publication.names.val := by
              rw [hcni3_none]; trivial
            cases r3 with
            | Err err1 =>
              rcases bind_eq_ok h with ⟨⟨r4, self4⟩, hrb4, h⟩
              rcases hcmErr err1 rfl with
                ⟨hinv3, hlen3, _, _, _, _, _, _, _⟩ | ⟨hinv3_2, hlen3_2, _, _⟩
              · have hle3 : val2.publication.names.val ≤ sessionArenaLen self3.env.names := by
                  rw [hlen3]; exact hpub_le_mod
                obtain ⟨hwr4, hcni4, hrb4Ok, hrb4Err⟩ :=
                  parse_transaction_rollback_artifact_inv w64 hinv3 hpubPos hle3 hcni3WF_pub
                    hbound hrb4
                cases r4 with
                | Ok _ =>
                  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
                  obtain ⟨hinv4, hlen4, _, _, _, _, _, _, _⟩ := hrb4Ok rfl
                  have hlen4_eq : sessionArenaLen self4.env.names = sessionArenaLen self.env.names :=
                    hlen4.trans hpubLen
                  exact ⟨fun hw => hwr4.trans (hwr3' hw), Nat.le_of_eq hlen4_eq.symm,
                    (fun _ hok => by cases hok), fun _ _ => Or.inl ⟨hinv4, hlen4_eq⟩⟩
                | Err e4 =>
                  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
                  have hself4 : self4 = self3 := hrb4Err e4 rfl
                  subst self4
                  have hlen3_eq : sessionArenaLen self3.env.names = sessionArenaLen self.env.names :=
                    hlen3.trans hmodLen
                  have hinv3' : SessionArtifactInv self3
                      (bs ++ [sessionArenaLen self.env.names])
                      (niBs ++ [sessionArenaLen self.env.names])
                      ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
                       snaps.levels ++ [(L self.levels, logicalGet self.levels)],
                       snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩ := by
                    simpa only [hpubLen] using hinv3
                  exact ⟨hwr3', Nat.le_of_eq hlen3_eq.symm, (fun _ hok => by cases hok),
                    fun _ _ => Or.inr (Or.inl ⟨hcni3_none, hinv3'⟩)⟩
              · have hinv3_2_pub : SessionArtifactInv self3
                    ((bs ++ [val2.publication.names.val]) ++ [val2.publication.names.val])
                    ((niBs ++ [val2.publication.names.val]) ++ [val2.publication.names.val])
                    ⟨(snaps.names ++ [(L self.names, logicalGet self.names)]) ++
                       [(L self.names, logicalGet self.names)],
                     (snaps.levels ++ [(L self.levels, logicalGet self.levels)]) ++
                       [(L self.levels, logicalGet self.levels)],
                     (snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]) ++
                       [(L self.exprs, logicalGet self.exprs)]⟩ := by
                  simpa only [hmodLen, ← hpubLen] using hinv3_2
                have hle3 : val2.publication.names.val ≤ sessionArenaLen self3.env.names := by
                  rw [hlen3_2, hpubLen]; exact hlen2_ge
                obtain ⟨hwr4, hcni4, hrb4Ok, hrb4Err⟩ :=
                  parse_transaction_rollback_artifact_inv w64 hinv3_2_pub hpubPos hle3 hcni3WF_pub
                    hbound hrb4
                have hcni4_none : self4.env.compact_name_intern = none := hcni4.trans hcni3_none
                cases r4 with
                | Ok _ =>
                  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
                  obtain ⟨hinv4, hlen4, _, _, _, _, _, _, _⟩ := hrb4Ok rfl
                  have hlen4_eq : sessionArenaLen self4.env.names = sessionArenaLen self.env.names :=
                    hlen4.trans hpubLen
                  have hinv4' : SessionArtifactInv self4
                      (bs ++ [sessionArenaLen self.env.names])
                      (niBs ++ [sessionArenaLen self.env.names])
                      ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
                       snaps.levels ++ [(L self.levels, logicalGet self.levels)],
                       snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩ := by
                    simpa only [hpubLen] using hinv4
                  exact ⟨fun hw => hwr4.trans (hwr3' hw), Nat.le_of_eq hlen4_eq.symm,
                    (fun _ hok => by cases hok),
                    fun _ _ => Or.inr (Or.inl ⟨hcni4_none, hinv4'⟩)⟩
                | Err e4 =>
                  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
                  have hself4 : self4 = self3 := hrb4Err e4 rfl
                  subst self4
                  have hlen3_ge : sessionArenaLen self.env.names ≤ sessionArenaLen self3.env.names := by
                    rw [hlen3_2]; exact hlen2_ge
                  have hinv3_2' : SessionArtifactInv self3
                      (bs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
                      (niBs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
                      ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                                       (L self.names, logicalGet self.names)],
                       snaps.levels ++ [(L self.levels, logicalGet self.levels),
                                        (L self.levels, logicalGet self.levels)],
                       snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                                       (L self.exprs, logicalGet self.exprs)]⟩ := by
                    simpa only [List.append_assoc, List.cons_append, List.nil_append,
                      hpubLen, hmodLen] using hinv3_2
                  exact ⟨hwr3', hlen3_ge, (fun _ hok => by cases hok),
                    fun _ _ => Or.inr (Or.inr ⟨hcni3_none, hinv3_2'⟩)⟩
            | Ok _ =>
              obtain ⟨hinv3, hlen3, _, hclq3, _, _, _, _, _, _⟩ := hcmOk rfl
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨m, _, h⟩
              have hinv3_m := parse_views_artifacts_update_inv (m := m) hinv3
              have hle3 : val2.publication.names.val ≤
                  sessionArenaLen ({ self3 with views := { self3.views with artifacts := m } }).env.names := by
                change val2.publication.names.val ≤ sessionArenaLen self3.env.names
                rw [hlen3, hpubLen]; exact hlen2_ge
              rcases bind_eq_ok h with ⟨⟨r4, self4⟩, hcp, h⟩
              obtain ⟨hwr4, hcni4, hcpOk, hcpErr⟩ :=
                parse_artifact_commit_artifact_checkpoint_inv w64 hinv3_m hpubPos hle3 hcni3WF_pub
                  hbound hcp
              have hcni4_none : self4.env.compact_name_intern = none := hcni4.trans hcni3_none
              have hwr4' : self.env.written = none → self4.env.written = none :=
                fun hw => hwr4.trans (hwr3' hw)
              cases r4 with
              | Ok _ =>
                rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
                obtain ⟨hinv4, hlen4, _, hclq4, _, _, _, _, _, _⟩ := hcpOk rfl
                have hlen4_ge : sessionArenaLen self.env.names ≤ sessionArenaLen self4.env.names := by
                  rw [hlen4]; change sessionArenaLen self.env.names ≤ sessionArenaLen self3.env.names
                  rw [hlen3]; exact hlen2_ge
                exact ⟨hwr4', hlen4_ge,
                  fun _ _ => ⟨hinv4, hclq4.trans (hclq3.trans hclq2), hcni4_none⟩,
                  fun _ herr => by cases herr⟩
              | Err e4 =>
                rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
                rcases hcpErr e4 rfl with
                  ⟨hinv4, hlen4, _, _, _, _, _, _, _⟩ | ⟨hinv4_1, hlen4_1, _, _⟩
                · have hlen4_eq : sessionArenaLen self4.env.names = sessionArenaLen self.env.names :=
                    hlen4.trans hpubLen
                  exact ⟨hwr4', Nat.le_of_eq hlen4_eq.symm, (fun _ hok => by cases hok),
                    fun _ _ => Or.inl ⟨hinv4, hlen4_eq⟩⟩
                · have hlen4_ge : sessionArenaLen self.env.names ≤ sessionArenaLen self4.env.names := by
                    rw [hlen4_1]; change sessionArenaLen self.env.names ≤ sessionArenaLen self3.env.names
                    rw [hlen3]; exact hlen2_ge
                  have hinv4_1' : SessionArtifactInv self4
                      (bs ++ [sessionArenaLen self.env.names])
                      (niBs ++ [sessionArenaLen self.env.names])
                      ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
                       snaps.levels ++ [(L self.levels, logicalGet self.levels)],
                       snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩ := by
                    simpa only [hpubLen] using hinv4_1
                  exact ⟨hwr4', hlen4_ge, (fun _ hok => by cases hok),
                    fun _ _ => Or.inr (Or.inl ⟨hcni4_none, hinv4_1'⟩)⟩

/-- Normal-return preservation across `parse.artifact.Input.import_hashed_artifact` for any
`SectionHasher H`:
- Unconditionally preserves `self.env.written = none → self'.env.written = none` and
  `sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names`.
- On `Ok prov`, closes both nested artifact checkpoints back to the caller's original stacks
  (`SessionArtifactInv self' bs niBs snaps`), preserves `self'.clique = self.clique`, and leaves
  `self'.env.compact_name_intern = none`. Makes no claim about packed entries persisted inside
  `self'.views.artifacts`.
- On `Err _`, leaves `0`, `1`, or `2` extra frames (all bounded by `sessionArenaLen self.env.names`
  with saved index snapshot matching `self`) on `bs`, `niBs`, and `snaps`:
  - `0` extra frames with `sessionArenaLen self'.env.names = sessionArenaLen self.env.names`
    (pre-open guard failure, clean `open_module_artifact` error, or successful rollback after
    `replay`, module commit, or publication commit failure);
  - `1` extra frame with `self'.env.compact_name_intern = none` (`open_module_artifact` 1-frame
    error, `replay` partial rollback failure, module-commit single-rollback failure, or
    publication-commit fallback rollback failure);
  - `2` extra frames with `self'.env.compact_name_intern = none` (`open_module_artifact` 2-frame
    error, `replay` inner rollback failure, or module-commit double-rollback failure). -/
theorem parse_artifact_import_hashed_artifact_inv (w64 : System.Platform.numBits = 64)
    {H : Type _} {SectionHasherInst : Kernel.parse.artifact.SectionHasher H}
    {self self' : Kernel.parse.Input}
    {module : Kernel.parse.artifact.Module}
    {bytes : Slice Std.U8}
    {expected_hash : Array Std.U8 32#usize}
    {hasher : H}
    {r : core.result.Result Kernel.parse.artifact.manifest.Provenance
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : Kernel.parse.artifact.Input.import_hashed_artifact SectionHasherInst self module bytes
      expected_hash hasher = .ok (r, self')) :
    (self.env.written = none → self'.env.written = none) ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (∀ prov, r = .Ok prov →
      SessionArtifactInv self' bs niBs snaps ∧
      self'.clique = self.clique ∧
      self'.env.compact_name_intern = none) ∧
    (∀ e, r = .Err e →
      (SessionArtifactInv self' bs niBs snaps ∧
       sessionArenaLen self'.env.names = sessionArenaLen self.env.names) ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩) ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                          (L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels),
                           (L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                          (L self.exprs, logicalGet self.exprs)]⟩)) := by
  rw [parse_artifact_import_hashed_artifact_eq_with_sai] at h
  exact parse_artifact_import_hashed_artifact_with_inv w64
    (fun hinv' h' => parse_artifact_open_module_artifact_inv w64 hinv' h') hinv h

/-- Normal-return preservation across `parse.artifact.io.Input.import_module_artifact`,
specializing `parse_artifact_import_hashed_artifact_inv` to the Blake3 section hasher. -/
theorem parse_artifact_io_import_module_artifact_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {module : Kernel.parse.artifact.Module}
    {bytes : Slice Std.U8}
    {expected_hash : Array Std.U8 32#usize}
    {r : core.result.Result Kernel.parse.artifact.manifest.Provenance
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : Kernel.parse.artifact.io.Input.import_module_artifact self module bytes expected_hash =
      .ok (r, self')) :
    (self.env.written = none → self'.env.written = none) ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (∀ prov, r = .Ok prov →
      SessionArtifactInv self' bs niBs snaps ∧
      self'.clique = self.clique ∧
      self'.env.compact_name_intern = none) ∧
    (∀ e, r = .Err e →
      (SessionArtifactInv self' bs niBs snaps ∧
       sessionArenaLen self'.env.names = sessionArenaLen self.env.names) ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩) ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                          (L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels),
                           (L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                          (L self.exprs, logicalGet self.exprs)]⟩)) :=
  parse_artifact_import_hashed_artifact_inv w64 hinv h

end LeapRefinement.Reader
