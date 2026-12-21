module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionNameIntern
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionIndexRollback
public import LeapRefinement.Reader.SessionArtifactLifecycle

/-!
# Module Artifact Begin and Commit Lifecycle (`begin_module_artifact`, `commit_hashed_artifact`, `commit_module_artifact`)

Preserves `SessionArtifactInv` and branch-specific frame, arena-length, `clique`,
`compact_name_intern`, `written`, and index-map invariants across:

- `Kernel.parse.artifact.Input.begin_module_artifact` (`parse_artifact_begin_module_artifact_inv`)
- `Kernel.parse.artifact.Input.commit_hashed_artifact` (`parse_artifact_commit_hashed_artifact_inv`)
- `Kernel.parse.artifact.io.Input.commit_module_artifact` (`parse_artifact_io_commit_module_artifact_inv`)

Scope and non-claims:
- Covers the extracted `begin_module_artifact` definition directly; does not cover distinct-draw
  host-level `beginModuleArtifactDraw`.
- Proves transactional state preservation only; does not claim encoded section validity, row handle
  bounds, `views.artifacts` map persistence, `views.installed_blocks` contents, or termination.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint
open LeapRefinement.Reader.SessionIndexRollback
open LeapRefinement.Reader.IndexBounds
open LeapRefinement.Reader.IndexRollback

/-! ## Private helpers -/

private theorem if_eq_ok_sac {A : Type} {P : Prop} [Decidable P] {t e : Result A} {x : A}
    (h : (if P then t else e) = .ok x) : (P ∧ t = .ok x) ∨ (¬ P ∧ e = .ok x) := by
  by_cases hp : P
  · left; simp only [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · right; simp only [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem commit_err_of_rollback_module_artifact_sac (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.artifact.ModuleCheckpoint}
    {r1 : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat}
    {snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32))}
    {savedLenN savedLenL savedLenE : Nat}
    {savedMapN savedMapL savedMapE : Kernel.ingest.Index → Option Std.U32}
    (hinv : SessionArtifactInv self
      (bs ++ [cp.publication.names.val, cp.publication.names.val])
      (niBs ++ [cp.publication.names.val, cp.publication.names.val])
      ⟨snapsN ++ [(savedLenN, savedMapN), (savedLenN, savedMapN)],
       snapsL ++ [(savedLenL, savedMapL), (savedLenL, savedMapL)],
       snapsE ++ [(savedLenE, savedMapE), (savedLenE, savedMapE)]⟩)
    (hmodEq : cp.module.names.val = cp.publication.names.val)
    (hpos : 0 < cp.publication.names.val)
    (hle : cp.publication.names.val ≤ sessionArenaLen self.env.names)
    (hcni : OptionCompactNameInternWF self.env.compact_name_intern cp.publication.names.val)
    (hbound : ∀ idx v, savedMapN idx = some v → v.val < cp.publication.names.val)
    (hrb : Kernel.parse.artifact.Input.rollback_module_artifact self cp = .ok (r1, self')) :
    self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    ((SessionArtifactInv self' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
      sessionArenaLen self'.env.names = cp.publication.names.val ∧
      self'.clique = none ∧
      L self'.names = savedLenN ∧ logicalGet self'.names = savedMapN ∧
      L self'.levels = savedLenL ∧ logicalGet self'.levels = savedMapL ∧
      L self'.exprs = savedLenE ∧ logicalGet self'.exprs = savedMapE) ∨
     (SessionArtifactInv self'
        (bs ++ [cp.publication.names.val])
        (niBs ++ [cp.publication.names.val])
        ⟨snapsN ++ [(savedLenN, savedMapN)],
         snapsL ++ [(savedLenL, savedMapL)],
         snapsE ++ [(savedLenE, savedMapE)]⟩ ∧
      ((sessionArenaLen self'.env.names = cp.publication.names.val ∧
        self'.clique = none ∧
        L self'.names = savedLenN ∧ logicalGet self'.names = savedMapN ∧
        L self'.levels = savedLenL ∧ logicalGet self'.levels = savedMapL ∧
        L self'.exprs = savedLenE ∧ logicalGet self'.exprs = savedMapE) ∨
       (sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
        self'.clique = self.clique ∧
        L self'.names = L self.names ∧ logicalGet self'.names = logicalGet self.names ∧
        L self'.levels = L self.levels ∧ logicalGet self'.levels = logicalGet self.levels ∧
        L self'.exprs = L self.exprs ∧ logicalGet self'.exprs = logicalGet self.exprs))) ∨
     (SessionArtifactInv self'
        (bs ++ [cp.publication.names.val, cp.publication.names.val])
        (niBs ++ [cp.publication.names.val, cp.publication.names.val])
        ⟨snapsN ++ [(savedLenN, savedMapN), (savedLenN, savedMapN)],
         snapsL ++ [(savedLenL, savedMapL), (savedLenL, savedMapL)],
         snapsE ++ [(savedLenE, savedMapE), (savedLenE, savedMapE)]⟩ ∧
      sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
      self'.clique = self.clique ∧
      IndexMapsEq self self')) := by
  have hinv_m : SessionArtifactInv self
      (bs ++ [cp.publication.names.val, cp.module.names.val])
      (niBs ++ [cp.publication.names.val, cp.module.names.val])
      ⟨snapsN ++ [(savedLenN, savedMapN), (savedLenN, savedMapN)],
       snapsL ++ [(savedLenL, savedMapL), (savedLenL, savedMapL)],
       snapsE ++ [(savedLenE, savedMapE), (savedLenE, savedMapE)]⟩ := by
    simpa only [hmodEq] using hinv
  obtain ⟨hwr, hcni', hrbOk, hrbErr⟩ :=
    parse_artifact_rollback_module_artifact_inv w64 hinv_m hpos (Nat.le_of_eq hmodEq.symm)
      (hmodEq.symm ▸ hle) hcni hbound (hmodEq.symm ▸ hbound) hrb
  refine ⟨hwr, hcni', ?_⟩
  cases r1 with
  | Ok _ =>
    exact Or.inl (hrbOk rfl)
  | Err e1 =>
    rcases hrbErr e1 rfl with hself | h1
    · subst self'
      exact Or.inr (Or.inr ⟨hinv, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩)
    · rcases h1 with ⟨hinv1, hlen1, hclq1, hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩
      exact Or.inr (Or.inl ⟨hinv1, Or.inl ⟨hlen1.trans hmodEq, hclq1,
        hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩⟩)

/-! ## `parse.artifact.Input.begin_module_artifact` -/

/-- Normal-return preservation across `parse.artifact.Input.begin_module_artifact`:
- Unconditionally preserves `sessionArenaLen` on both name arenas and `env.written`.
- On `Ok mcp`, pushes two identical checkpoint frames at `sessionArenaLen self.env.names` onto the
  independent stacks `bs`, `niBs`, and `snaps`, sets `env.compact_name_intern = none`, preserves
  `clique`, and bounds every saved `names` index entry below `mcp.publication.names.val`.
- On `Err _`, leaves `0`, `1`, or `2` extra frames on `bs`, `niBs`, and `snaps`, with
  `env.compact_name_intern = none` whenever `1` or `2` extra frames remain. -/
theorem parse_artifact_begin_module_artifact_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {module : Kernel.parse.artifact.Module}
    {r : core.result.Result Kernel.parse.artifact.ModuleCheckpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : Kernel.parse.artifact.Input.begin_module_artifact self module = .ok (r, self')) :
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
    self'.env.written = self.env.written ∧
    (∀ mcp, r = .Ok mcp →
      mcp.publication.names.val = sessionArenaLen self.env.names ∧
      mcp.module.names.val = sessionArenaLen self.env.names ∧
      0 < mcp.publication.names.val ∧
      self'.clique = self.clique ∧
      self'.env.compact_name_intern = none ∧
      SessionArtifactInv self'
        (bs ++ [mcp.publication.names.val, mcp.module.names.val])
        (niBs ++ [mcp.publication.names.val, mcp.module.names.val])
        ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                         (L self.names, logicalGet self.names)],
         snaps.levels ++ [(L self.levels, logicalGet self.levels),
                          (L self.levels, logicalGet self.levels)],
         snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                         (L self.exprs, logicalGet self.exprs)]⟩ ∧
      ∀ idx v, logicalGet self.names idx = some v → v.val < mcp.publication.names.val) ∧
    (∀ e, r = .Err e →
      SessionArtifactInv self' bs niBs snaps ∨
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
  unfold Kernel.parse.artifact.Input.begin_module_artifact at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err e =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, (fun _ hok => nomatch hok), fun _ _ => Or.inl hinv⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨r1, _, h⟩
    cases r1 with
    | Err e =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, (fun _ hok => nomatch hok), fun _ _ => Or.inl hinv⟩
    | Ok val =>
      exact parse_artifact_open_module_artifact_inv w64 hinv h

/-! ## `parse.artifact.Input.commit_hashed_artifact` and `parse.artifact.io.Input.commit_module_artifact` -/

/-- Normal-return preservation across `parse.artifact.Input.commit_hashed_artifact` for any
`SectionHasher H` over two identical nested checkpoint frames:
- Unconditionally preserves `env.written` and `env.compact_name_intern`.
- On `Ok sec`, closes both frames back to `SessionArtifactInv self' bs niBs snaps`, preserves
  `sessionArenaLen` on both name arenas, preserves `clique`, and preserves `L` and `logicalGet` on
  all three index maps.
- On `Err _`, leaves either `0` frames (rewound to `cp.publication.names.val`, `clique = none`,
  saved index maps restored), `1` frame (either rewound to `cp.publication.names.val` with
  `clique = none` and saved index maps restored, or unrewound with `sessionArenaLen`, `clique`, and
  `L`/`logicalGet` preserved), or `2` frames (unrewound with `sessionArenaLen`, `clique`, and
  `IndexMapsEq self self'`). -/
theorem parse_artifact_commit_hashed_artifact_inv (w64 : System.Platform.numBits = 64)
    {H : Type _} {SectionHasherInst : Kernel.parse.artifact.SectionHasher H}
    {self self' : Kernel.parse.Input}
    {cp : Kernel.parse.artifact.ModuleCheckpoint}
    {module : Kernel.parse.artifact.Module}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {hasher : H}
    {r : core.result.Result Kernel.parse.artifact.Section
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat}
    {snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32))}
    {savedLenN savedLenL savedLenE : Nat}
    {savedMapN savedMapL savedMapE : Kernel.ingest.Index → Option Std.U32}
    (hinv : SessionArtifactInv self
      (bs ++ [cp.publication.names.val, cp.publication.names.val])
      (niBs ++ [cp.publication.names.val, cp.publication.names.val])
      ⟨snapsN ++ [(savedLenN, savedMapN), (savedLenN, savedMapN)],
       snapsL ++ [(savedLenL, savedMapL), (savedLenL, savedMapL)],
       snapsE ++ [(savedLenE, savedMapE), (savedLenE, savedMapE)]⟩)
    (hmodEq : cp.module.names.val = cp.publication.names.val)
    (hpos : 0 < cp.publication.names.val)
    (hle : cp.publication.names.val ≤ sessionArenaLen self.env.names)
    (hcni : OptionCompactNameInternWF self.env.compact_name_intern cp.publication.names.val)
    (hbound : ∀ idx v, savedMapN idx = some v → v.val < cp.publication.names.val)
    (h : Kernel.parse.artifact.Input.commit_hashed_artifact SectionHasherInst self cp module
      provenance hasher = .ok (r, self')) :
    self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    (∀ sec, r = .Ok sec →
      SessionArtifactInv self' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
      sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
      sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
      self'.clique = self.clique ∧
      L self'.names = L self.names ∧ logicalGet self'.names = logicalGet self.names ∧
      L self'.levels = L self.levels ∧ logicalGet self'.levels = logicalGet self.levels ∧
      L self'.exprs = L self.exprs ∧ logicalGet self'.exprs = logicalGet self.exprs) ∧
    (∀ e, r = .Err e →
      (SessionArtifactInv self' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
       sessionArenaLen self'.env.names = cp.publication.names.val ∧
       self'.clique = none ∧
       L self'.names = savedLenN ∧ logicalGet self'.names = savedMapN ∧
       L self'.levels = savedLenL ∧ logicalGet self'.levels = savedMapL ∧
       L self'.exprs = savedLenE ∧ logicalGet self'.exprs = savedMapE) ∨
      (SessionArtifactInv self'
         (bs ++ [cp.publication.names.val])
         (niBs ++ [cp.publication.names.val])
         ⟨snapsN ++ [(savedLenN, savedMapN)],
          snapsL ++ [(savedLenL, savedMapL)],
          snapsE ++ [(savedLenE, savedMapE)]⟩ ∧
       ((sessionArenaLen self'.env.names = cp.publication.names.val ∧
         self'.clique = none ∧
         L self'.names = savedLenN ∧ logicalGet self'.names = savedMapN ∧
         L self'.levels = savedLenL ∧ logicalGet self'.levels = savedMapL ∧
         L self'.exprs = savedLenE ∧ logicalGet self'.exprs = savedMapE) ∨
        (sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
         self'.clique = self.clique ∧
         L self'.names = L self.names ∧ logicalGet self'.names = logicalGet self.names ∧
         L self'.levels = L self.levels ∧ logicalGet self'.levels = logicalGet self.levels ∧
         L self'.exprs = L self.exprs ∧ logicalGet self'.exprs = logicalGet self.exprs))) ∨
      (SessionArtifactInv self'
         (bs ++ [cp.publication.names.val, cp.publication.names.val])
         (niBs ++ [cp.publication.names.val, cp.publication.names.val])
         ⟨snapsN ++ [(savedLenN, savedMapN), (savedLenN, savedMapN)],
          snapsL ++ [(savedLenL, savedMapL), (savedLenL, savedMapL)],
          snapsE ++ [(savedLenE, savedMapE), (savedLenE, savedMapE)]⟩ ∧
       sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
       self'.clique = self.clique ∧
       IndexMapsEq self self')) := by
  unfold Kernel.parse.artifact.Input.commit_hashed_artifact at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err e =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, (fun _ hok => nomatch hok),
      fun _ _ => Or.inr (Or.inr ⟨hinv, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩)⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨b, _, h⟩
    rcases if_eq_ok_sac h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hrb, h⟩
      obtain ⟨hwr1, hcni1, hdisj⟩ :=
        commit_err_of_rollback_module_artifact_sac w64 hinv hmodEq hpos hle hcni hbound hrb
      cases r1 with
      | Ok _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨hwr1, hcni1, (fun _ hok => nomatch hok), fun _ _ => hdisj⟩
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨hwr1, hcni1, (fun _ hok => nomatch hok), fun _ _ => hdisj⟩
    · rcases bind_eq_ok h with ⟨r1, _, h⟩
      cases r1 with
      | Err _ =>
        rcases bind_eq_ok h with ⟨⟨r2, self1⟩, hrb, h⟩
        obtain ⟨hwr1, hcni1, hdisj⟩ :=
          commit_err_of_rollback_module_artifact_sac w64 hinv hmodEq hpos hle hcni hbound hrb
        cases r2 with
        | Ok _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨hwr1, hcni1, (fun _ hok => nomatch hok), fun _ _ => hdisj⟩
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨hwr1, hcni1, (fun _ hok => nomatch hok), fun _ _ => hdisj⟩
      | Ok imports =>
        rcases bind_eq_ok h with ⟨⟨blocks, v⟩, _, h⟩
        have hinv0' : SessionArtifactInv
            { self with views := { self.views with installed_blocks := v } }
            ((bs ++ [cp.publication.names.val]) ++ [cp.module.names.val])
            ((niBs ++ [cp.publication.names.val]) ++ [cp.module.names.val])
            ⟨(snapsN ++ [(savedLenN, savedMapN)]) ++ [(savedLenN, savedMapN)],
             (snapsL ++ [(savedLenL, savedMapL)]) ++ [(savedLenL, savedMapL)],
             (snapsE ++ [(savedLenE, savedMapE)]) ++ [(savedLenE, savedMapE)]⟩ := by
          change SessionArtifactInv self _ _ _
          simpa only [List.append_assoc, List.cons_append, List.nil_append, hmodEq] using hinv
        rcases bind_eq_ok h with ⟨⟨r2, self1⟩, hcm, h⟩
        obtain ⟨hwr1, hcni1, hcmOk, hcmErr⟩ :=
          parse_artifact_commit_artifact_checkpoint_inv w64 hinv0'
            (hmodEq.symm ▸ hpos) (hmodEq.symm ▸ hle) (hmodEq.symm ▸ hcni)
            (hmodEq.symm ▸ hbound) hcm
        have hcni1_pub : OptionCompactNameInternWF self1.env.compact_name_intern
            cp.publication.names.val := by
          rw [hcni1]; exact hcni
        cases r2 with
        | Err error1 =>
          rcases bind_eq_ok h with ⟨⟨r3, self2⟩, hrb3, h⟩
          rcases hcmErr error1 rfl with h1 | h2
          · rcases h1 with ⟨hinv1, hlen1, hclq1, hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩
            have hle1 : cp.publication.names.val ≤ sessionArenaLen self1.env.names := by
              rw [hlen1, hmodEq]
            obtain ⟨hwr2, hcni2, hrb3Ok, hrb3Err⟩ :=
              parse_transaction_rollback_artifact_inv w64 hinv1 hpos hle1 hcni1_pub hbound hrb3
            cases r3 with
            | Ok _ =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              exact ⟨hwr2.trans hwr1, hcni2.trans hcni1,
                (fun _ hok => nomatch hok), fun _ _ => Or.inl (hrb3Ok rfl)⟩
            | Err e3 =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              have hself2 : self2 = self1 := hrb3Err e3 rfl
              subst self2
              exact ⟨hwr1, hcni1, (fun _ hok => nomatch hok),
                fun _ _ => Or.inr (Or.inl ⟨hinv1, Or.inl ⟨hlen1.trans hmodEq, hclq1,
                  hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩⟩)⟩
          · rcases h2 with ⟨hinv1_2, hlen1_2, hclq1_2, hidx1_2⟩
            have hinv1_2_pub : SessionArtifactInv self1
                ((bs ++ [cp.publication.names.val]) ++ [cp.publication.names.val])
                ((niBs ++ [cp.publication.names.val]) ++ [cp.publication.names.val])
                ⟨(snapsN ++ [(savedLenN, savedMapN)]) ++ [(savedLenN, savedMapN)],
                 (snapsL ++ [(savedLenL, savedMapL)]) ++ [(savedLenL, savedMapL)],
                 (snapsE ++ [(savedLenE, savedMapE)]) ++ [(savedLenE, savedMapE)]⟩ := by
              simpa only [hmodEq] using hinv1_2
            have hle1 : cp.publication.names.val ≤ sessionArenaLen self1.env.names := by
              rw [hlen1_2]; exact hle
            obtain ⟨hwr2, hcni2, hrb3Ok, hrb3Err⟩ :=
              parse_transaction_rollback_artifact_inv w64 hinv1_2_pub hpos hle1 hcni1_pub
                hbound hrb3
            cases r3 with
            | Ok _ =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              obtain ⟨hinv2, hlen2, hclq2, hLN2, hlogN2, hLL2, hlogL2, hLE2, hlogE2⟩ := hrb3Ok rfl
              exact ⟨hwr2.trans hwr1, hcni2.trans hcni1,
                (fun _ hok => nomatch hok),
                fun _ _ => Or.inr (Or.inl ⟨hinv2, Or.inl ⟨hlen2, hclq2,
                  hLN2, hlogN2, hLL2, hlogL2, hLE2, hlogE2⟩⟩)⟩
            | Err e3 =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              have hself2 : self2 = self1 := hrb3Err e3 rfl
              subst self2
              have hinv1_flat : SessionArtifactInv self1
                  (bs ++ [cp.publication.names.val, cp.publication.names.val])
                  (niBs ++ [cp.publication.names.val, cp.publication.names.val])
                  ⟨snapsN ++ [(savedLenN, savedMapN), (savedLenN, savedMapN)],
                   snapsL ++ [(savedLenL, savedMapL), (savedLenL, savedMapL)],
                   snapsE ++ [(savedLenE, savedMapE), (savedLenE, savedMapE)]⟩ := by
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using hinv1_2_pub
              exact ⟨hwr1, hcni1, (fun _ hok => nomatch hok),
                fun _ _ => Or.inr (Or.inr ⟨hinv1_flat, hlen1_2, hclq1_2, hidx1_2⟩)⟩
        | Ok _ =>
          obtain ⟨hinv1, hlen1N, hlen1K, hclq1, hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩ :=
            hcmOk rfl
          have hle1 : cp.publication.names.val ≤ sessionArenaLen self1.env.names := by
            rw [hlen1N]; exact hle
          rcases bind_eq_ok h with ⟨r3, _, h⟩
          cases r3 with
          | Err _ =>
            rcases bind_eq_ok h with ⟨⟨r4, self2⟩, hrb4, h⟩
            obtain ⟨hwr2, hcni2, hrb4Ok, hrb4Err⟩ :=
              parse_transaction_rollback_artifact_inv w64 hinv1 hpos hle1 hcni1_pub hbound hrb4
            cases r4 with
            | Ok _ =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              exact ⟨hwr2.trans hwr1, hcni2.trans hcni1,
                (fun _ hok => nomatch hok), fun _ _ => Or.inl (hrb4Ok rfl)⟩
            | Err e4 =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              have hself2 : self2 = self1 := hrb4Err e4 rfl
              subst self2
              exact ⟨hwr1, hcni1, (fun _ hok => nomatch hok),
                fun _ _ => Or.inr (Or.inl ⟨hinv1, Or.inr ⟨hlen1N, hclq1,
                  hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩⟩)⟩
          | Ok encoded =>
            rcases encoded with ⟨sec, rows, addresses⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨m, _, h⟩
            have hinv1_m := parse_views_artifacts_update_inv (m := m) hinv1
            rcases bind_eq_ok h with ⟨⟨r4, self2⟩, hcp, h⟩
            obtain ⟨hwr2, hcni2, hcpOk, hcpErr⟩ :=
              parse_artifact_commit_artifact_checkpoint_inv w64 hinv1_m hpos hle1 hcni1_pub
                hbound hcp
            cases r4 with
            | Ok _ =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              obtain ⟨hinv2, hlen2N, hlen2K, hclq2, hLN2, hlogN2, hLL2, hlogL2, hLE2, hlogE2⟩ :=
                hcpOk rfl
              exact ⟨hwr2.trans hwr1, hcni2.trans hcni1,
                fun _ _ => ⟨hinv2, hlen2N.trans hlen1N, hlen2K.trans hlen1K, hclq2.trans hclq1,
                  hLN2.trans hLN1, hlogN2.trans hlogN1, hLL2.trans hLL1, hlogL2.trans hlogL1,
                  hLE2.trans hLE1, hlogE2.trans hlogE1⟩,
                fun _ herr => nomatch herr⟩
            | Err e4 =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              rcases hcpErr e4 rfl with hrbOk | h1_unrewound
              · exact ⟨hwr2.trans hwr1, hcni2.trans hcni1,
                  (fun _ hok => nomatch hok), fun _ _ => Or.inl hrbOk⟩
              · rcases h1_unrewound with ⟨hinv2, hlen2N, hclq2, hidx2⟩
                rcases hidx2 with ⟨hN2, hL2, hE2⟩
                exact ⟨hwr2.trans hwr1, hcni2.trans hcni1,
                  (fun _ hok => nomatch hok),
                  fun _ _ => Or.inr (Or.inl ⟨hinv2, Or.inr ⟨hlen2N.trans hlen1N, hclq2.trans hclq1,
                    (congrArg L hN2.symm).trans hLN1, (congrArg logicalGet hN2.symm).trans hlogN1,
                    (congrArg L hL2.symm).trans hLL1, (congrArg logicalGet hL2.symm).trans hlogL1,
                    (congrArg L hE2.symm).trans hLE1, (congrArg logicalGet hE2.symm).trans hlogE1⟩⟩)⟩

/-- Normal-return preservation across `parse.artifact.io.Input.commit_module_artifact` over two
identical nested checkpoint frames:
- Unconditionally preserves `env.written` and `env.compact_name_intern`.
- On `Ok sec`, closes both frames back to `SessionArtifactInv self' bs niBs snaps`, preserves
  `sessionArenaLen` on both name arenas, preserves `clique`, and preserves `L` and `logicalGet` on
  all three index maps.
- On `Err _`, leaves either `0` frames (rewound), `1` frame (rewound or unrewound), or `2` frames
  (unrewound with `IndexMapsEq self self'`, including pre-commit `ensure_publishes` and
  `owns_checkpoint` refusals). -/
theorem parse_artifact_io_commit_module_artifact_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {cp : Kernel.parse.artifact.ModuleCheckpoint}
    {module : Kernel.parse.artifact.Module}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {r : core.result.Result Kernel.parse.artifact.Section
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat}
    {snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32))}
    {savedLenN savedLenL savedLenE : Nat}
    {savedMapN savedMapL savedMapE : Kernel.ingest.Index → Option Std.U32}
    (hinv : SessionArtifactInv self
      (bs ++ [cp.publication.names.val, cp.publication.names.val])
      (niBs ++ [cp.publication.names.val, cp.publication.names.val])
      ⟨snapsN ++ [(savedLenN, savedMapN), (savedLenN, savedMapN)],
       snapsL ++ [(savedLenL, savedMapL), (savedLenL, savedMapL)],
       snapsE ++ [(savedLenE, savedMapE), (savedLenE, savedMapE)]⟩)
    (hmodEq : cp.module.names.val = cp.publication.names.val)
    (hpos : 0 < cp.publication.names.val)
    (hle : cp.publication.names.val ≤ sessionArenaLen self.env.names)
    (hcni : OptionCompactNameInternWF self.env.compact_name_intern cp.publication.names.val)
    (hbound : ∀ idx v, savedMapN idx = some v → v.val < cp.publication.names.val)
    (h : Kernel.parse.artifact.io.Input.commit_module_artifact self cp module provenance =
      .ok (r, self')) :
    self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    (∀ sec, r = .Ok sec →
      SessionArtifactInv self' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
      sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
      sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
      self'.clique = self.clique ∧
      L self'.names = L self.names ∧ logicalGet self'.names = logicalGet self.names ∧
      L self'.levels = L self.levels ∧ logicalGet self'.levels = logicalGet self.levels ∧
      L self'.exprs = L self.exprs ∧ logicalGet self'.exprs = logicalGet self.exprs) ∧
    (∀ e, r = .Err e →
      (SessionArtifactInv self' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
       sessionArenaLen self'.env.names = cp.publication.names.val ∧
       self'.clique = none ∧
       L self'.names = savedLenN ∧ logicalGet self'.names = savedMapN ∧
       L self'.levels = savedLenL ∧ logicalGet self'.levels = savedMapL ∧
       L self'.exprs = savedLenE ∧ logicalGet self'.exprs = savedMapE) ∨
      (SessionArtifactInv self'
         (bs ++ [cp.publication.names.val])
         (niBs ++ [cp.publication.names.val])
         ⟨snapsN ++ [(savedLenN, savedMapN)],
          snapsL ++ [(savedLenL, savedMapL)],
          snapsE ++ [(savedLenE, savedMapE)]⟩ ∧
       ((sessionArenaLen self'.env.names = cp.publication.names.val ∧
         self'.clique = none ∧
         L self'.names = savedLenN ∧ logicalGet self'.names = savedMapN ∧
         L self'.levels = savedLenL ∧ logicalGet self'.levels = savedMapL ∧
         L self'.exprs = savedLenE ∧ logicalGet self'.exprs = savedMapE) ∨
        (sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
         self'.clique = self.clique ∧
         L self'.names = L self.names ∧ logicalGet self'.names = logicalGet self.names ∧
         L self'.levels = L self.levels ∧ logicalGet self'.levels = logicalGet self.levels ∧
         L self'.exprs = L self.exprs ∧ logicalGet self'.exprs = logicalGet self.exprs))) ∨
      (SessionArtifactInv self'
         (bs ++ [cp.publication.names.val, cp.publication.names.val])
         (niBs ++ [cp.publication.names.val, cp.publication.names.val])
         ⟨snapsN ++ [(savedLenN, savedMapN), (savedLenN, savedMapN)],
          snapsL ++ [(savedLenL, savedMapL), (savedLenL, savedMapL)],
          snapsE ++ [(savedLenE, savedMapE), (savedLenE, savedMapE)]⟩ ∧
       sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
       self'.clique = self.clique ∧
       IndexMapsEq self self')) := by
  unfold Kernel.parse.artifact.io.Input.commit_module_artifact at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, (fun _ hok => nomatch hok),
      fun _ _ => Or.inr (Or.inr ⟨hinv, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩)⟩
  | Ok _ =>
    exact parse_artifact_commit_hashed_artifact_inv w64 hinv hmodEq hpos hle hcni hbound h

end LeapRefinement.Reader
