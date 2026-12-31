module

public import LeapRefinement.Host.SessionCatch
public import LeapRefinement.Host.RunCells

/-! ABI-polymorphic host-cell and channel-provenance invariants (`PoolCellTrace`) for `(B)` at the worker pool
(`checkersRun` / `handleWait`), instantiated on session runs via `Run.toPoolCellTrace`:
* Generic determinism of `BodyPrefix.to_stepsTo` and `stepsTo_read_unique`.
* Heap freshness (`PoolCellTrace.heap_fresh`, `PoolCellTrace.heap_next_le`, `PoolCellTrace.channelNew_tx_unique`).
* Unconditional handle-mutex stability (`Run.noHandleMutexLock`, `PoolCellTrace.handleMutex_intoInner`).
* Unconditional result-channel and task-channel message provenance (`Run.noResultSenderClone`,
  `PoolCellTrace.resultChannel_origin`, `PoolCellTrace.taskChannel_origin`), plus `cursorFor_prefix_take`. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated

namespace Leap.EndStatement

/-! ### 1. Generic `BodyPrefix` / `StepsTo` determinism helpers -/

theorem BodyPrefix.to_stepsTo {α : Type} {b : Body Generated.signature α} {i j : CursorState b.Frame}
    {evs : List BindEvent} (h : BodyPrefix b i evs j) (suf : Cursor Generated.signature) :
    StepsTo b.step i.frame (evs.filterMap BindEvent.reply ++ suf) j.frame suf := by
  induction h with
  | stop => exact .refl _ _
  | reduce atBind _ ih =>
    exact .step (by simp [CursorState.frame, Body.step, atBind, pureCore]) ih
  | enter _ _ ih => exact ih
  | @leave f k a resume t v xs final atBind _ ih =>
    have hstep : b.step f (⟨k, a, v, t⟩ :: (xs.filterMap BindEvent.reply ++ suf)) =
        ok (.inr (resume v), xs.filterMap BindEvent.reply ++ suf) := by
      simp [Body.step, atBind, bindCore, (takeReply_ok_iff ..).2 ⟨t, rfl⟩, pureCore]
    exact .step hstep ih

theorem stepsTo_length_le {σ : Signature} {α : Type} {b : Body σ α}
    {f g : b.Frame} {q rest : Cursor σ} (h : StepsTo b.step f q g rest) : rest.length ≤ q.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h1 _ ih =>
    exact Nat.le_trans ih (Body.step_suffix b _ h1).length_le

/-- Determinism of `Body.step` at read frames: two `StepsTo` runs from `f` consuming the same prefix `pre` and
stopping at read frames stop at the exact same frame. -/
theorem stepsTo_read_unique {σ : Signature} {α : Type} {b : Body σ α} :
    ∀ {f f₁ f₂ : b.Frame} {pre suf₁ suf₂ : Cursor σ}
      {k₁ k₂ : σ.Site} {a₁ : σ.Arg k₁} {a₂ : σ.Arg k₂} {r₁ r₂},
      StepsTo b.step f (pre ++ suf₁) f₁ suf₁ → b.next f₁ = .read k₁ a₁ r₁ →
      StepsTo b.step f (pre ++ suf₂) f₂ suf₂ → b.next f₂ = .read k₂ a₂ r₂ →
      f₁ = f₂ := by
  intro f f₁ f₂ pre suf₁ suf₂ k₁ k₂ a₁ a₂ r₁ r₂ h₁
  generalize hq₁ : pre ++ suf₁ = q₁ at h₁
  induction h₁ generalizing pre suf₂ with
  | refl f q =>
    intro hr₁ h₂ hr₂
    have hpre : pre = [] := by
      have := congrArg List.length hq₁
      simp at this
      exact this
    subst hpre
    simp only [List.nil_append] at h₂
    generalize hq₂ : suf₂ = q₂ at h₂
    cases h₂ with
    | refl => rfl
    | @step _ g _ _ q' _ hst htail =>
      unfold Body.step at hst
      rw [hr₁] at hst
      unfold bindCore at hst
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hst
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hpc)
      obtain ⟨t, hq'⟩ := (takeReply_ok_iff ..).1 htr
      have hlen := stepsTo_length_le htail
      rw [hq'] at hlen
      simp at hlen
  | @step f g f₁ q q' suf₁ hst htail ih =>
    intro hr₁ h₂ hr₂
    unfold Body.step at hst
    cases hnf : b.next f with
    | reduce next =>
      simp only [hnf, pureCore] at hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hst)
      cases Sum.inr.inj hg; subst hqq'
      generalize hq₂ : pre ++ suf₂ = q₂ at h₂
      cases h₂ with
      | refl => rw [hnf] at hr₂; cases hr₂
      | @step _ g₂ _ _ q₂' _ hst₂ htail₂ =>
        unfold Body.step at hst₂
        simp only [hnf, pureCore] at hst₂
        obtain ⟨hg₂, hqq₂⟩ := Prod.mk.inj (Result.ok_injective hst₂)
        cases Sum.inr.inj hg₂; subst hqq₂
        rw [← hq₂] at htail₂
        exact ih hq₁ hr₁ htail₂ hr₂
    | read k a resume =>
      simp only [hnf, bindCore] at hst
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hpc)
      cases Sum.inr.inj hg; subst hqq'
      obtain ⟨t, hq_cons⟩ := (takeReply_ok_iff ..).1 htr
      cases pre with
      | nil =>
        simp only [List.nil_append] at hq₁
        have hlen := stepsTo_length_le htail
        rw [hq₁, hq_cons] at hlen
        simp at hlen
      | cons x pre' =>
        simp only [List.cons_append] at hq₁
        rw [← hq₁] at hq_cons
        obtain ⟨rfl, hr'_eq⟩ := List.cons.inj hq_cons
        generalize hq₂ : (⟨k, a, v, t⟩ :: pre') ++ suf₂ = q₂ at h₂
        cases h₂ with
        | refl =>
          have hlen := congrArg List.length hq₂
          simp at hlen
          omega
        | @step _ g₂ _ _ q₂' _ hst₂ htail₂ =>
          unfold Body.step at hst₂
          simp only [hnf, bindCore] at hst₂
          obtain ⟨⟨v₂, r₂'⟩, htr₂, hpc₂⟩ := bind_eq_ok hst₂
          obtain ⟨hg₂, hqq₂⟩ := Prod.mk.inj (Result.ok_injective hpc₂)
          cases Sum.inr.inj hg₂; subst hqq₂
          obtain ⟨t₂, hq₂_cons⟩ := (takeReply_ok_iff ..).1 htr₂
          rw [← hq₂] at hq₂_cons
          simp only [List.cons_append] at hq₂_cons
          obtain ⟨hrep, hr₂_eq⟩ := List.cons.inj hq₂_cons
          cases hrep
          subst hr₂_eq
          exact ih hr'_eq hr₁ htail₂ hr₂
    | done v =>
      simp only [hnf, pureCore] at hst
      cases (Prod.mk.inj (Result.ok_injective hst)).1
    | fail e => simp [hnf] at hst
    | diverge => simp [hnf] at hst
    | unwind e => simp [hnf] at hst
    | abort e => simp [hnf] at hst

/-! ### 2. Host heap freshness, channel uniqueness, handle mutex stability, channel send origin -/

section HostInvariants

theorem Heap.remove_fresh {p : Nat} {s : CellSignature} {h rest : Heap p s} {key : CellKey p s}
    {v : s.Value key.tag} (fresh : h.Fresh) (step : h.remove key = some (v, rest)) : rest.Fresh := by
  classical
  unfold Heap.remove at step
  cases hr : h.read key with
  | none => simp [hr] at step
  | some old =>
    simp [hr] at step
    obtain ⟨-, rfl⟩ := step
    intro k id hid
    by_cases hsame : key.kind = k ∧ key.id.serial = id.serial
    · obtain ⟨hk, heq⟩ := hsame
      cases key with
      | mk kk kid kt =>
        dsimp only at hk heq
        subst hk
        have hid_eq : kid = id := resourceId_ext heq
        subst hid_eq
        exact Heap.setEntry_here ..
    · rw [Heap.setEntry_away _ _ _ _ _ _ (by by_cases hk : key.kind = k; exact .inr (fun h => hsame ⟨hk, h⟩); exact .inl hk)]
      exact fresh k id hid

theorem Heap.remove_next {p : Nat} {s : CellSignature} {h rest : Heap p s} {key : CellKey p s}
    {v : s.Value key.tag} (step : h.remove key = some (v, rest)) : rest.next = h.next := by
  classical
  unfold Heap.remove at step
  cases hr : h.read key with
  | none => simp [hr] at step
  | some old =>
    simp [hr] at step
    obtain ⟨-, rfl⟩ := step
    rfl

theorem Heap.replace_next {p : Nat} {s : CellSignature} {h rest : Heap p s} {key : CellKey p s}
    {v : s.Value key.tag} (step : h.replace key v = some rest) : rest.next = h.next := by
  classical
  unfold Heap.replace at step
  cases hr : h.read key with
  | none => simp [hr] at step
  | some old =>
    simp [hr] at step
    subst rest
    rfl

theorem Heap.allocate_next_le {p : Nat} {s : CellSignature} (h : Heap p s) (k : IdKind) (t : s.Tag k)
    (v : s.Value t) (k' : IdKind) : h.next k' ≤ (h.allocate k t v).2.next k' := by
  by_cases hkk : k' = k <;> simp [Heap.allocate, hkk]

theorem WorkerHeap.createChannel_next_le {p : Nat} (h : WorkerHeap p) (kind : MessageKind) (k' : IdKind) :
    h.next k' ≤ (h.createChannel kind).2.2.2.next k' := by
  unfold WorkerHeap.createChannel
  dsimp only
  exact Nat.le_trans (Heap.allocate_next_le ..)
    (Nat.le_trans (Heap.allocate_next_le ..) (Heap.allocate_next_le ..))

theorem WorkerHeap.createChannel_endpoint_next {p : Nat} (h : WorkerHeap p) (kind : MessageKind) :
    (h.createChannel kind).2.1.serial = h.next .endpoint ∧
    (h.createChannel kind).2.2.1.serial = h.next .endpoint + 1 ∧
    (h.createChannel kind).2.2.2.next .endpoint = h.next .endpoint + 2 := by
  unfold WorkerHeap.createChannel Heap.allocate
  simp

theorem WorkerHeap.cloneSender_fresh {p : Nat} {h rest : WorkerHeap p} {kind tx fresh}
    (hf : h.Fresh) (hs : h.cloneSender kind tx = some (fresh, rest)) :
    rest.Fresh ∧ ∀ k', h.next k' ≤ rest.next k' := by
  unfold WorkerHeap.cloneSender at hs
  obtain ⟨ch, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨c, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨c', -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨upd, hrep, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  refine ⟨Heap.replace_fresh (Heap.allocate_fresh hf _ _ _) hrep, fun k' => ?_⟩
  rw [Heap.replace_next hrep]
  exact Heap.allocate_next_le ..

theorem WorkerHeap.send_fresh {p : Nat} {h rest : WorkerHeap p} {kind tx pos v out}
    (hf : h.Fresh) (hs : h.send kind tx pos v = some (out, rest)) :
    rest.Fresh ∧ rest.next = h.next := by
  unfold WorkerHeap.send at hs
  obtain ⟨ch, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨c, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨⟨rep, c'⟩, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨upd, hrep, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  exact ⟨Heap.replace_fresh hf hrep, Heap.replace_next hrep⟩

theorem WorkerHeap.receive_fresh {p : Nat} {h rest : WorkerHeap p} {kind rx got}
    (hf : h.Fresh) (hs : h.receive kind rx = some (got, rest)) :
    rest.Fresh ∧ rest.next = h.next := by
  unfold WorkerHeap.receive at hs
  obtain ⟨ch, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨c, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨⟨rep, c'⟩, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨upd, hrep, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  exact ⟨Heap.replace_fresh hf hrep, Heap.replace_next hrep⟩

theorem WorkerHeap.dropEnd_fresh {p : Nat} {h rest : WorkerHeap p} {kind role id drops}
    (hf : h.Fresh) (hs : h.dropEnd kind role id = some (drops, rest)) :
    rest.Fresh ∧ rest.next = h.next := by
  unfold WorkerHeap.dropEnd at hs
  obtain ⟨⟨ch, h'⟩, hrem, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨c, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  cases role with
  | sender =>
    simp only at hs
    obtain ⟨c', -, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨⟨_, _⟩, hpure, hs⟩ := Option.bind_eq_some_iff.mp hs
    cases Option.some.inj hpure
    obtain ⟨upd, hrep, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact ⟨Heap.replace_fresh (Heap.remove_fresh hf hrem) hrep, (Heap.replace_next hrep).trans (Heap.remove_next hrem)⟩
  | receiver =>
    simp only at hs
    obtain ⟨⟨d, c'⟩, -, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨upd, hrep, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact ⟨Heap.replace_fresh (Heap.remove_fresh hf hrem) hrep, (Heap.replace_next hrep).trans (Heap.remove_next hrem)⟩

theorem WorkerHeap.scopePush_fresh {p : Nat} {h rest : WorkerHeap p} {lane hb d fl id}
    (hf : h.Fresh) (hs : h.scopePush lane hb d fl = some (id, rest)) :
    rest.Fresh ∧ ∀ k', h.next k' ≤ rest.next k' := by
  unfold WorkerHeap.scopePush at hs
  obtain ⟨tls, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨upd, hrep, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  refine ⟨Heap.replace_fresh (Heap.allocate_fresh hf _ _ _) hrep, fun k' => ?_⟩
  rw [Heap.replace_next hrep]
  exact Heap.allocate_next_le ..

theorem WorkerHeap.scopePop_fresh {p : Nat} {h rest : WorkerHeap p} {lane id}
    (hf : h.Fresh) (hs : h.scopePop lane id = some rest) :
    rest.Fresh ∧ rest.next = h.next := by
  unfold WorkerHeap.scopePop at hs
  obtain ⟨tls, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  cases hgs : tls.guards with
  | nil => simp [hgs] at hs
  | cons cur rem =>
    simp only [hgs] at hs
    obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨⟨res, rel⟩, hrem, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.mp hs
    exact ⟨Heap.replace_fresh (Heap.remove_fresh hf hrem) hs, (Heap.replace_next hs).trans (Heap.remove_next hrem)⟩

-- Exhaustive case split over `CellEffect` and `SiteEffect` rows.
theorem cellEffect_heap_fresh {A : ABI} {p : Nat} {pos : Nat} {s t : CellState p} {l : Label A p}
    {preds : List Nat} (hf : s.heap.Fresh) (heff : CellEffect s l pos t preds) :
    t.heap.Fresh ∧ ∀ k', s.heap.next k' ≤ t.heap.next k' := by
  obtain ⟨th, td, tt, tol, tm, tf⟩ := t
  obtain ⟨act, obs⟩ := l
  cases obs
  case envFile e =>
    obtain ⟨_, -, ht, -⟩ := heff
    have hhe : th = s.heap := congrArg CellState.heap ht
    rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩
  all_goals unfold CellEffect at heff; simp only at heff; obtain ⟨tls, -, heff⟩ := heff
  case worker op ans =>
    obtain ⟨eff, hstep, -, ht, -⟩ := heff
    have hhe : th = eff.heap := congrArg CellState.heap ht
    cases op with
    | dropEnd kind role id =>
      unfold WorkerOp.step at hstep
      obtain ⟨⟨drops, h'⟩, hdrop, heq⟩ := Option.bind_eq_some_iff.mp hstep
      cases Option.some.inj heq
      obtain ⟨hf', hn'⟩ := WorkerHeap.dropEnd_fresh hf hdrop
      rw [hhe]; exact ⟨hf', fun k' => by rw [hn']⟩
  case pushScope hb d fl gid =>
    obtain ⟨id, upd, hsp, -, ht, -⟩ := heff
    have hhe : th = upd := congrArg CellState.heap ht
    rw [hhe]; exact WorkerHeap.scopePush_fresh hf hsp
  case popScope gid =>
    obtain ⟨upd, hsp, ht, -⟩ := heff
    have hhe : th = upd := congrArg CellState.heap ht
    obtain ⟨hf', hn'⟩ := WorkerHeap.scopePop_fresh hf hsp
    rw [hhe]; exact ⟨hf', fun k' => by rw [hn']⟩
  case flagWrite id bit =>
    obtain ⟨upd, hrep, ht, -⟩ := heff
    have hhe : th = upd := congrArg CellState.heap ht
    rw [hhe]; exact ⟨Heap.replace_fresh hf hrep, fun k' => by rw [Heap.replace_next hrep]⟩
  case poll fl src bit =>
    cases fl with
    | allocated id =>
      obtain ⟨-, ht, -⟩ := heff
      have hhe : th = s.heap := congrArg CellState.heap ht
      rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩
    | never =>
      obtain ⟨ht, -⟩ := heff
      have hhe : th = s.heap := congrArg CellState.heap ht
      rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩
  case returnSite r =>
    obtain ⟨site, arg, val, tk⟩ := r
    unfold SiteEffect at heff
    cases site
    case channelNew kind =>
      obtain ⟨-, ht, -⟩ := heff
      have hhe : th = (s.heap.createChannel kind).2.2.2 := congrArg CellState.heap ht
      rw [hhe]; exact ⟨WorkerHeap.createChannel_fresh _ _ hf, WorkerHeap.createChannel_next_le _ _⟩
    case send kind =>
      obtain ⟨out, h', hsend, -, ht, -⟩ := heff
      have hhe : th = h' := congrArg CellState.heap ht
      obtain ⟨hf', hn'⟩ := WorkerHeap.send_fresh hf hsend
      rw [hhe]; exact ⟨hf', fun k' => by rw [hn']⟩
    case recv kind =>
      obtain ⟨got, h', hrecv, -, ht⟩ := heff
      have hhe : th = h' := congrArg CellState.heap ht
      obtain ⟨hf', hn'⟩ := WorkerHeap.receive_fresh hf hrecv
      rw [hhe]; exact ⟨hf', fun k' => by rw [hn']⟩
    case senderClone kind =>
      obtain ⟨fr, h', hcl, -, ht, -⟩ := heff
      have hhe : th = h' := congrArg CellState.heap ht
      rw [hhe]; exact WorkerHeap.cloneSender_fresh hf hcl
    case spawn =>
      cases val with
      | Ok handle =>
        obtain ⟨-, ht, -⟩ := heff
        have hhe : th = s.heap.createLane.2 := congrArg CellState.heap ht
        rw [hhe]
        exact ⟨Heap.allocate_fresh hf _ _ _, fun k' => Heap.allocate_next_le ..⟩
      | Err e =>
        obtain ⟨ht, -⟩ := heff
        have hhe : th = s.heap := congrArg CellState.heap ht
        rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩
    case mutexNew m =>
      cases m with
      | idle =>
        rcases heff.1 with ⟨-, ht⟩ | ⟨-, ht⟩ <;>
          (have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩)
      | _ =>
        obtain ⟨-, ht, -⟩ := heff
        have hhe : th = s.heap := congrArg CellState.heap ht
        rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩
    case mutexLock m =>
      obtain ⟨_, _, _, _, -, -, -, ht, -⟩ := heff
      have hhe : th = s.heap := congrArg CellState.heap ht
      rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩
    case mutexUnlock m =>
      obtain ⟨_, _, -, -, ht, -⟩ := heff
      have hhe : th = s.heap := congrArg CellState.heap ht
      rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩
    case mutexIntoInner =>
      obtain ⟨_, -, -, -, ht, -⟩ := heff
      have hhe : th = s.heap := congrArg CellState.heap ht
      rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩
    all_goals
      try (rename_i m; cases m)
      all_goals
        first
        | (obtain ⟨_, _, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩)
        | (obtain ⟨_, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩)
        | (obtain ⟨ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩)
  all_goals
    first
    | (obtain ⟨_, _, _, _, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩)
    | (obtain ⟨_, _, _, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩)
    | (obtain ⟨_, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩)
    | (obtain ⟨ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact ⟨hf, fun _ => Nat.le_refl _⟩)

theorem RefStep.heap_fresh {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {l : Label A p} (hf : s.heap.Fresh) (h : RefStep atom pos s l t) :
    t.heap.Fresh ∧ ∀ k', s.heap.next k' ≤ t.heap.next k' := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  split at heff
  · obtain ⟨-, -, -, -, -, -, -, hfr, hnext⟩ := heff
    refine ⟨hfr hf, fun k' => ?_⟩
    cases hobs : l.observation with
    | pushScope _ _ _ _ =>
      rw [hobs] at hnext
      obtain ⟨-, hsc, hoth⟩ := hnext
      by_cases hk : k' = .scope
      · subst hk; omega
      · rw [hoth k' hk]
    | _ =>
      rw [hobs] at hnext
      rw [hnext k']
  · exact cellEffect_heap_fresh hf heff

/-- Minimal ABI-polymorphic cell-trace interface for worker-pool mutex and channel provenance proofs,
instantiated by both `Run b H` (over `sessionABI`) and `ConcurrentRuntimeM6` (over `m6ABI`). -/
structure PoolCellTrace (A : ABI) where
  p : Nat
  atom : AtomicExecution p
  log : List (Label A p)
  cells : Nat → CellState p
  step : ∀ (j : Nat) (hj : j < log.length), RefStep atom j (cells j) log[j] (cells (j + 1))
  startHeap : HeapAtStart (cells 0).heap
  startMutexes : (cells 0).stdMutexes = StdMutexState.empty
  noHandleMutexLock : ∀ {j : Nat} (hj : j < log.length) {act : Activation p}
    {rep : ReplyAt Generated.signature},
    log[j] = ⟨act, .returnSite rep⟩ → rep.site ≠ .mutexLock .handle ∧ rep.site ≠ .mutexUnlock .handle
  noResultSenderClone : ∀ {j : Nat} (hj : j < log.length) {act : Activation p}
    {rep : ReplyAt Generated.signature},
    log[j] = ⟨act, .returnSite rep⟩ → rep.site ≠ .senderClone .result

theorem PoolCellTrace.mutexNext_mono {A : ABI} (r : PoolCellTrace A) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ r.log.length) :
    (r.cells i).stdMutexes.nextId ≤ (r.cells j).stdMutexes.nextId := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    exact Nat.le_trans (ih (by omega)) (r.step j (by omega)).mutexNext_le


theorem PoolCellTrace.heap_next_mono {A : ABI} (r : PoolCellTrace A) :
    ∀ {i j : Nat}, i ≤ j → j ≤ r.log.length →
      ((r.cells i).heap.Fresh → (r.cells j).heap.Fresh ∧
        ∀ k', (r.cells i).heap.next k' ≤ (r.cells j).heap.next k') := by
  intro i j hij hj hf
  induction j, hij using Nat.le_induction with
  | base => exact ⟨hf, fun _ => Nat.le_refl _⟩
  | succ j _ ih =>
    obtain ⟨hfj, hnj⟩ := ih (by omega)
    obtain ⟨hfj', hnj'⟩ := (r.step j (by omega)).heap_fresh hfj
    exact ⟨hfj', fun k' => Nat.le_trans (hnj k') (hnj' k')⟩

theorem PoolCellTrace.heap_fresh {A : ABI} (r : PoolCellTrace A) {m : Nat} (hm : m ≤ r.log.length) :
    (r.cells m).heap.Fresh :=
  (r.heap_next_mono (Nat.zero_le m) hm r.startHeap.2.2).1

theorem PoolCellTrace.heap_next_le {A : ABI} (r : PoolCellTrace A) {i j : Nat} (hij : i ≤ j) (hj : j ≤ r.log.length)
    (k : IdKind) : (r.cells i).heap.next k ≤ (r.cells j).heap.next k :=
  (r.heap_next_mono hij hj (r.heap_fresh (Nat.le_trans hij hj))).2 k

theorem RefStep.channelNew_endpoints {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {act : Activation p} {k : MessageKind} {tx rx} {tk : Nat}
    (h : RefStep atom pos s (⟨act, .returnSite ⟨.channelNew k, (), (tx, rx), tk⟩⟩ : Label A p) t) :
    tx.endpoint = s.heap.next .endpoint ∧ rx.endpoint = s.heap.next .endpoint + 1 ∧
      t.heap.next .endpoint = s.heap.next .endpoint + 2 := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
  obtain ⟨tls, -, hrep, ht, -⟩ := heff
  obtain ⟨htx, hrx⟩ := Prod.mk.inj hrep
  have hhe : t.heap = (s.heap.createChannel k).2.2.2 := congrArg CellState.heap ht
  obtain ⟨e1, e2, e3⟩ := WorkerHeap.createChannel_endpoint_next s.heap k
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg std.sync.mpsc.Sender.endpoint htx; simpa [e1] using this
  · have := congrArg std.sync.mpsc.Receiver.endpoint hrx; simpa [e2] using this
  · rw [hhe, e3]

/-- Two `.channelNew` returns with the same sender endpoint serial occurred at the same log position. -/
theorem PoolCellTrace.channelNew_tx_unique {A : ABI} (r : PoolCellTrace A) {i j : Nat}
    (hi : i < r.log.length) (hj : j < r.log.length)
    {act₁ act₂ : Activation r.p} {k₁ k₂ : MessageKind} {tx₁ rx₁ tx₂ rx₂ tk₁ tk₂}
    (h₁ : r.log[i] = ⟨act₁, .returnSite ⟨.channelNew k₁, (), (tx₁, rx₁), tk₁⟩⟩)
    (h₂ : r.log[j] = ⟨act₂, .returnSite ⟨.channelNew k₂, (), (tx₂, rx₂), tk₂⟩⟩)
    (heq : tx₁.endpoint = tx₂.endpoint) : i = j := by
  have s₁ := r.step i hi; rw [h₁] at s₁
  have s₂ := r.step j hj; rw [h₂] at s₂
  obtain ⟨e₁, -, n₁⟩ := s₁.channelNew_endpoints
  obtain ⟨e₂, -, n₂⟩ := s₂.channelNew_endpoints
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · have hm := r.heap_next_le (show i + 1 ≤ j by omega) (Nat.le_of_lt hj) .endpoint; omega
  · rfl
  · have hm := r.heap_next_le (show j + 1 ≤ i by omega) (Nat.le_of_lt hi) .endpoint; omega

/-- Handle mutex stability: while a handle mutex is never locked, every live `.handle` mutex entry has `holder = none`,
and if `tracked = some (cellId, rx)` (with `cellId < nextId`), entry `cellId` keeps `value = rx`. -/
def HandleMutexInv {p : Nat} (s : CellState p) (tracked : Option (Nat × std.sync.mpsc.Receiver WorkerValue)) : Prop :=
  (∀ cid cell, s.stdMutexes.entries .handle cid = some cell → cell.holder = none) ∧
  (∀ cid rx, tracked = some (cid, rx) → ∀ cell, s.stdMutexes.entries .handle cid = some cell → cell.value = rx)

theorem StdMutexState.set_handle_same {p : Nat} (s : StdMutexState p) (id : Nat) (v) (cid : Nat) :
    (s.set .handle id v).entries .handle cid = if cid = id then v else s.entries .handle cid := by
  simp [StdMutexState.set]

theorem StdMutexState.set_handle_other {p : Nat} (s : StdMutexState p) {m : MutexKind} (hm : m ≠ .handle) (id : Nat)
    (v) (cid : Nat) : (s.set m id v).entries .handle cid = s.entries .handle cid := by
  cases m <;> simp_all [StdMutexState.set]

-- Exhaustive case split over `CellEffect` and `SiteEffect` rows.
theorem cellEffect_handleMutex_step {A : ABI} {p : Nat} {pos : Nat} {s t : CellState p} {l : Label A p}
    {preds : List Nat} {tracked : Option (Nat × std.sync.mpsc.Receiver WorkerValue)}
    (hinv : HandleMutexInv s tracked)
    (hlt : ∀ cid rx, tracked = some (cid, rx) → cid < s.stdMutexes.nextId)
    (hnoLock : ∀ act rep, l = ⟨act, .returnSite rep⟩ → rep.site ≠ .mutexLock .handle ∧ rep.site ≠ .mutexUnlock .handle)
    (heff : CellEffect s l pos t preds) : HandleMutexInv t tracked := by
  obtain ⟨hhold, hval⟩ := hinv
  obtain ⟨th, td, tt, tol, tm, tf⟩ := t
  obtain ⟨act, obs⟩ := l
  cases obs
  case envFile e =>
    obtain ⟨_, -, ht, -⟩ := heff
    have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht
    rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩
  all_goals unfold CellEffect at heff; simp only at heff; obtain ⟨tls, -, heff⟩ := heff
  case poll fl src bit =>
    cases fl with
    | allocated id =>
      obtain ⟨-, ht, -⟩ := heff
      have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht
      rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩
    | never =>
      obtain ⟨ht, -⟩ := heff
      have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht
      rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩
  case unwindMutex m cid val =>
    obtain ⟨cell, cell', hent, hrel, ht, -⟩ := heff
    have hm : tm = s.stdMutexes.set m cid (some cell') := congrArg CellState.stdMutexes ht
    cases m with
    | handle =>
      have := hhold cid cell hent
      simp [Mutex.release, this] at hrel
    | _ =>
      rw [HandleMutexInv, hm]
      exact ⟨fun c cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hhold c cell₀ h,
             fun c rx htr cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hval c rx htr cell₀ h⟩
  case returnSite r =>
    have hnl := hnoLock act r rfl
    obtain ⟨site, arg, val, tk⟩ := r
    unfold SiteEffect at heff
    cases site
    case mutexNew m =>
      cases m with
      | handle =>
        obtain ⟨-, ht, -⟩ := heff
        have hm : tm = s.stdMutexes.alloc .handle arg := congrArg CellState.stdMutexes ht
        rw [HandleMutexInv, hm]
        unfold StdMutexState.alloc
        refine ⟨fun cid cell h => ?_, fun cid rx htr cell h => ?_⟩
        · rw [StdMutexState.set_handle_same] at h
          split at h
          · cases Option.some.inj h; rfl
          · exact hhold cid cell h
        · rw [StdMutexState.set_handle_same] at h
          have hne : cid ≠ s.stdMutexes.nextId := Nat.ne_of_lt (hlt cid rx htr)
          simp only [hne, ite_false] at h
          exact hval cid rx htr cell h
      | idle =>
        rcases heff.1 with ⟨-, ht⟩ | ⟨-, ht⟩
        · have hm : tm = _ := congrArg CellState.stdMutexes ht
          rw [HandleMutexInv, hm]
          split
          · exact ⟨hhold, hval⟩
          · exact ⟨fun c cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hhold c cell₀ h,
                   fun c rx htr cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hval c rx htr cell₀ h⟩
        · have hm : tm = _ := congrArg CellState.stdMutexes ht
          rw [HandleMutexInv, hm]
          unfold StdMutexState.allocPrivateIdle
          exact ⟨fun c cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hhold c cell₀ h,
                 fun c rx htr cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hval c rx htr cell₀ h⟩
      | staging =>
        obtain ⟨-, ht, -⟩ := heff
        have hm : tm = _ := congrArg CellState.stdMutexes ht
        rw [HandleMutexInv, hm]
        split
        · exact ⟨hhold, hval⟩
        · exact ⟨fun c cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hhold c cell₀ h,
                 fun c rx htr cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hval c rx htr cell₀ h⟩
      | _ =>
        obtain ⟨-, ht, -⟩ := heff
        have hm : tm = _ := congrArg CellState.stdMutexes ht
        rw [HandleMutexInv, hm]
        unfold StdMutexState.alloc
        exact ⟨fun c cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hhold c cell₀ h,
               fun c rx htr cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hval c rx htr cell₀ h⟩
    case mutexLock m =>
      cases m with
      | handle => exact absurd rfl hnl.1
      | _ =>
        obtain ⟨_, _, _, _, -, -, -, ht, -⟩ := heff
        have hm : tm = _ := congrArg CellState.stdMutexes ht
        rw [HandleMutexInv, hm]
        exact ⟨fun c cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hhold c cell₀ h,
               fun c rx htr cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hval c rx htr cell₀ h⟩
    case mutexUnlock m =>
      cases m with
      | handle => exact absurd rfl hnl.2
      | _ =>
        obtain ⟨_, _, -, -, ht, -⟩ := heff
        have hm : tm = _ := congrArg CellState.stdMutexes ht
        rw [HandleMutexInv, hm]
        exact ⟨fun c cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hhold c cell₀ h,
               fun c rx htr cell₀ h => by rw [StdMutexState.set_handle_other _ (by simp)] at h; exact hval c rx htr cell₀ h⟩
    case mutexIntoInner =>
      obtain ⟨_, -, -, -, ht, -⟩ := heff
      have hm : tm = s.stdMutexes.set .handle arg.cell none := congrArg CellState.stdMutexes ht
      rw [HandleMutexInv, hm]
      refine ⟨fun cid cell h => ?_, fun cid rx htr cell h => ?_⟩
      · rw [StdMutexState.set_handle_same] at h
        split at h
        · cases h
        · exact hhold cid cell h
      · rw [StdMutexState.set_handle_same] at h
        split at h
        · cases h
        · exact hval cid rx htr cell h
    case send kind =>
      obtain ⟨_, _, -, -, ht, -⟩ := heff
      have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht
      rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩
    case recv kind =>
      obtain ⟨_, _, -, -, ht⟩ := heff
      have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht
      rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩
    case senderClone kind =>
      obtain ⟨_, _, -, -, ht, -⟩ := heff
      have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht
      rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩
    case spawn =>
      cases val with
      | Ok _ =>
        obtain ⟨-, ht, -⟩ := heff
        have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht
        rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩
      | Err _ =>
        obtain ⟨ht, -⟩ := heff
        have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht
        rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩
    all_goals
      first
      | (obtain ⟨_, _, ht, -⟩ := heff; have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht; rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩)
      | (obtain ⟨_, ht, -⟩ := heff; have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht; rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩)
      | (obtain ⟨ht, -⟩ := heff; have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht; rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩)
  all_goals
    first
    | (obtain ⟨_, _, _, _, ht, -⟩ := heff; have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht; rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩)
    | (obtain ⟨_, _, _, ht, -⟩ := heff; have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht; rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩)
    | (obtain ⟨_, _, ht, -⟩ := heff; have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht; rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩)
    | (obtain ⟨_, ht, -⟩ := heff; have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht; rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩)
    | (obtain ⟨ht, -⟩ := heff; have hm : tm = s.stdMutexes := congrArg CellState.stdMutexes ht; rw [HandleMutexInv, hm]; exact ⟨hhold, hval⟩)

theorem PoolCellTrace.handleMutex_noHolder {A : ABI} (r : PoolCellTrace A) :
    ∀ m, m ≤ r.log.length → HandleMutexInv (r.cells m) none := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun cid cell h => ?_, fun _ _ h => by cases h⟩
    rw [r.startMutexes] at h
    cases h
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hstep := r.step m (by omega)
    obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hstep
    split at heff
    · rw [HandleMutexInv, heff.2.2.2.1]; exact hprev
    · exact cellEffect_handleMutex_step hprev (fun _ _ h => by cases h)
        (fun act rep hl => r.noHandleMutexLock (by omega) hl) heff

/-- After `.mutexNew .handle rx` returns `h` at `p_mx`, any live entry at `h.cell` in any later state has `value = rx`. -/
theorem PoolCellTrace.handleMutex_value {A : ABI} (r : PoolCellTrace A)
    {p_mx : Nat} (hpmx : p_mx < r.log.length) {act : Activation r.p} {rx : std.sync.mpsc.Receiver WorkerValue}
    {h : Reply (.mutexNew .handle)} {tk : Nat}
    (hl : r.log[p_mx] = ⟨act, .returnSite ⟨.mutexNew .handle, rx, h, tk⟩⟩) :
    ∀ m, p_mx + 1 ≤ m → m ≤ r.log.length → HandleMutexInv (r.cells m) (some (h.cell, rx)) := by
  have hstep0 := r.step p_mx hpmx
  rw [hl] at hstep0
  obtain ⟨hcell, hnext⟩ := hstep0.mutexNew_handle
  have hbase : HandleMutexInv (r.cells (p_mx + 1)) (some (h.cell, rx)) := by
    refine ⟨(r.handleMutex_noHolder (p_mx + 1) (by omega)).1, fun cid rx' htr cell hent => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj htr)
    obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hstep0
    rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
    obtain ⟨tls, -, -, ht, -⟩ := heff
    have hm : (r.cells (p_mx + 1)).stdMutexes = (r.cells p_mx).stdMutexes.alloc .handle rx :=
      congrArg CellState.stdMutexes ht
    rw [hm] at hent
    unfold StdMutexState.alloc at hent
    rw [StdMutexState.set_handle_same] at hent
    simp only [hcell, ite_true] at hent
    cases Option.some.inj hent
    rfl
  intro m hle hm
  induction m, hle using Nat.le_induction with
  | base => exact hbase
  | succ m hpm ih =>
    have hprev := ih (by omega)
    have hstep := r.step m (by omega)
    have hcid_lt : h.cell < (r.cells m).stdMutexes.nextId := by
      have mono := r.mutexNext_mono hpm (by omega)
      omega
    obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hstep
    split at heff
    · rw [HandleMutexInv, heff.2.2.2.1]; exact hprev
    · exact cellEffect_handleMutex_step hprev
        (fun cid rx' htr => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj htr); exact hcid_lt)
        (fun act' rep hl' => r.noHandleMutexLock (by omega) hl') heff

/-- At `.mutexIntoInner h` after `.mutexNew .handle rx` created `h`, the unwrapped receiver is `rx`. -/
theorem PoolCellTrace.handleMutex_intoInner {A : ABI} (r : PoolCellTrace A)
    {p_mx p_mi : Nat} (hpmx : p_mx < p_mi) (hpmi : p_mi < r.log.length)
    {act₁ act₂ : Activation r.p} {rx : std.sync.mpsc.Receiver WorkerValue} {h : Reply (.mutexNew .handle)}
    {mxR : Reply .mutexIntoInner} {tk₁ tk₂ : Nat}
    (hl₁ : r.log[p_mx] = ⟨act₁, .returnSite ⟨.mutexNew .handle, rx, h, tk₁⟩⟩)
    (hl₂ : r.log[p_mi] = ⟨act₂, .returnSite ⟨.mutexIntoInner, h, mxR, tk₂⟩⟩) :
    mxR = .Ok rx ∨ mxR = .Err ⟨rx⟩ := by
  have hinv := r.handleMutex_value (by omega) hl₁ p_mi (by omega) (Nat.le_of_lt hpmi)
  have hstep := r.step p_mi hpmi
  rw [hl₂] at hstep
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hstep
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
  obtain ⟨tls, -, cell, hent, -, hrep, -, -⟩ := heff
  have hval := hinv.2 h.cell rx rfl cell hent
  rw [hval] at hrep
  rw [hrep]
  cases cell.poisoned
  · exact .inl rfl
  · exact .inr rfl

/-! ### 3. Channel queue & endpoint provenance invariants -/

theorem Heap.read_setEntry_away {p : Nat} {s : CellSignature} (h : Heap p s) (k : IdKind) (id : ResourceId p k)
    (v) (key : CellKey p s) (away : k ≠ key.kind ∨ id.serial ≠ key.id.serial) :
    (h.setEntry k id v).read key = h.read key := by
  classical
  unfold Heap.read
  rw [Heap.setEntry_away _ _ _ _ _ _ away]

theorem Heap.read_allocate_away {p : Nat} {s : CellSignature} {h : Heap p s} {k : IdKind} {t : s.Tag k}
    {v : s.Value t} {key : CellKey p s} (away : k ≠ key.kind ∨ h.next k ≠ key.id.serial) :
    (h.allocate k t v).2.read key = h.read key :=
  Heap.read_setEntry_away h k ⟨h.next k⟩ (some ⟨t, v⟩) key away

theorem Heap.read_mk_setEntry_away {p : Nat} {s : CellSignature} {h : Heap p s} {k : IdKind}
    {id : ResourceId p k} {v} {nx : IdKind → Nat} {key : CellKey p s}
    (away : k ≠ key.kind ∨ id.serial ≠ key.id.serial) :
    (⟨(h.setEntry k id v).entry, nx⟩ : Heap p s).read key = h.read key := by
  classical
  unfold Heap.read
  dsimp only
  rw [Heap.setEntry_away h k id v key.kind key.id away]

theorem Heap.read_remove_away {p : Nat} {s : CellSignature} {h rest : Heap p s} {key : CellKey p s}
    {v : s.Value key.tag} (step : h.remove key = some (v, rest)) (other : CellKey p s)
    (away : key.kind ≠ other.kind ∨ key.id.serial ≠ other.id.serial) :
    rest.read other = h.read other := by
  classical
  unfold Heap.remove at step
  cases hr : h.read key with
  | none => simp [hr] at step
  | some old =>
    simp [hr] at step
    obtain ⟨-, rfl⟩ := step
    exact Heap.read_setEntry_away h key.kind key.id none other away

theorem Heap.read_remove_self {p : Nat} {s : CellSignature} {h rest : Heap p s} {key : CellKey p s}
    {v : s.Value key.tag} (step : h.remove key = some (v, rest)) (other : CellKey p s)
    (hk : key.kind = other.kind) (hid : key.id.serial = other.id.serial) :
    rest.read other = none := by
  classical
  unfold Heap.remove at step
  cases hr : h.read key with
  | none => simp [hr] at step
  | some old =>
    simp [hr] at step
    obtain ⟨-, rfl⟩ := step
    cases key with
    | mk kk kid kt =>
      cases other with
      | mk ok oid ot =>
        dsimp only at hk hid
        subst hk
        have heq : kid = oid := resourceId_ext hid
        subst heq
        unfold Heap.read
        rw [Heap.setEntry_here]
        rfl

theorem Heap.read_after_replace_diff_tag {p : Nat} {s : CellSignature} {h upd : Heap p s}
    {key : CellKey p s} (other : CellKey p s) {v : s.Value key.tag} (hrep : h.replace key v = some upd)
    (hk : key.kind = other.kind) (hid : key.id.serial = other.id.serial)
    (htag : ∀ eq : key.kind = other.kind, eq ▸ key.tag ≠ other.tag) :
    upd.read other = none := by
  classical
  unfold Heap.replace at hrep
  cases hr : h.read key with
  | none => simp [hr] at hrep
  | some _ =>
    simp [hr] at hrep
    subst upd
    cases key with
    | mk kk kid kt =>
      cases other with
      | mk ok oid ot =>
        dsimp only at hk hid htag
        subst hk
        have heq : kid = oid := resourceId_ext hid
        subst heq
        unfold Heap.read
        rw [Heap.setEntry_here]
        simp [htag rfl]

theorem Heap.read_of_entry_eq {p : Nat} {s : CellSignature} {h₁ h₂ : Heap p s} {key : CellKey p s}
    (heq : h₁.entry key.kind key.id = h₂.entry key.kind key.id) : h₁.read key = h₂.read key := by
  classical
  unfold Heap.read
  rw [heq]

/-- Every live endpoint points to a channel strictly below `heap.next .channel`. -/
def EndpointsBelow {p : Nat} (h : WorkerHeap p) : Prop :=
  ∀ kind role e ch, h.read (WorkerHeap.endpoint kind role e) = some ch → ch.serial < h.next .channel

theorem WorkerHeap.createChannel_read_endpoint {p : Nat} (h : WorkerHeap p) (kind : MessageKind)
    (kind' : MessageKind) (role : EndRole) (e : ResourceId p .endpoint) :
    (h.createChannel kind).2.2.2.read (WorkerHeap.endpoint kind' role e) =
      if e.serial = h.next .endpoint + 1 then
        if kind' = kind ∧ role = .receiver then some ⟨h.next .channel⟩ else none
      else if e.serial = h.next .endpoint then
        if kind' = kind ∧ role = .sender then some ⟨h.next .channel⟩ else none
      else h.read (WorkerHeap.endpoint kind' role e) := by
  classical
  set ch : ResourceId p .channel := ⟨h.next .channel⟩
  set h1 := (h.allocate .channel (.fifo kind) ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩).2
  have hn1 : h1.next .endpoint = h.next .endpoint := by simp [h1, Heap.allocate]
  set h2 := (h1.allocate .endpoint (.endpoint kind .sender) ch).2
  have hn2 : h2.next .endpoint = h.next .endpoint + 1 := by simp [h2, Heap.allocate, hn1]
  have hgoal : (h.createChannel kind).2.2.2 = (h2.allocate .endpoint (.endpoint kind .receiver) ch).2 := rfl
  rw [hgoal]
  by_cases h1e : e.serial = h.next .endpoint + 1
  · simp only [h1e, ite_true]
    have heq : (⟨h2.next .endpoint⟩ : ResourceId p .endpoint) = e := resourceId_ext (by dsimp only; omega)
    unfold Heap.allocate Heap.read WorkerHeap.endpoint
    dsimp only
    rw [heq, Heap.setEntry_here]
    cases kind' <;> cases kind <;> cases role <;> simp
  · erw [Heap.read_allocate_away (h := h2) (k := .endpoint) (t := .endpoint kind .receiver) (v := ch)
          (key := WorkerHeap.endpoint kind' role e) (by right; dsimp [WorkerHeap.endpoint]; omega)]
    simp only [h1e, ite_false]
    by_cases h0e : e.serial = h.next .endpoint
    · simp only [h0e, ite_true]
      have heq : (⟨h1.next .endpoint⟩ : ResourceId p .endpoint) = e := resourceId_ext (by dsimp only; omega)
      unfold h2 Heap.allocate Heap.read WorkerHeap.endpoint
      dsimp only
      rw [heq, Heap.setEntry_here]
      cases kind' <;> cases kind <;> cases role <;> simp
    · simp only [h0e, ite_false]
      erw [Heap.read_allocate_away (h := h1) (k := .endpoint) (t := .endpoint kind .sender) (v := ch)
            (key := WorkerHeap.endpoint kind' role e) (by right; dsimp [WorkerHeap.endpoint]; omega)]
      exact Heap.read_allocate_away (h := h) (k := .channel) (t := .fifo kind)
        (v := ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩)
        (key := WorkerHeap.endpoint kind' role e) (by left; simp [WorkerHeap.endpoint])

theorem WorkerHeap.createChannel_read_fifo {p : Nat} (h : WorkerHeap p) (kind : MessageKind)
    (kind' : MessageKind) (ch : ResourceId p .channel) :
    (h.createChannel kind).2.2.2.read (WorkerHeap.fifo kind' ch) =
      if ch.serial = h.next .channel then
        if eq : kind = kind' then
          some (eq ▸ ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩)
        else none
      else h.read (WorkerHeap.fifo kind' ch) := by
  classical
  set ch0 : ResourceId p .channel := ⟨h.next .channel⟩
  set c0 : Channel p kind.Msg := ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩
  set h1 := (h.allocate .channel (.fifo kind) c0).2
  set h2 := (h1.allocate .endpoint (.endpoint kind .sender) ch0).2
  have hgoal : (h.createChannel kind).2.2.2 = (h2.allocate .endpoint (.endpoint kind .receiver) ch0).2 := rfl
  rw [hgoal]
  erw [Heap.read_allocate_away (h := h2) (k := .endpoint) (t := .endpoint kind .receiver) (v := ch0)
        (key := WorkerHeap.fifo kind' ch) (by left; simp [WorkerHeap.fifo]),
       Heap.read_allocate_away (h := h1) (k := .endpoint) (t := .endpoint kind .sender) (v := ch0)
        (key := WorkerHeap.fifo kind' ch) (by left; simp [WorkerHeap.fifo])]
  by_cases hc : ch.serial = h.next .channel
  · simp only [hc, ite_true]
    have heq : (⟨h.next .channel⟩ : ResourceId p .channel) = ch := resourceId_ext hc.symm
    unfold h1 Heap.allocate Heap.read WorkerHeap.fifo
    dsimp only
    rw [heq, Heap.setEntry_here]
    cases kind <;> cases kind' <;> simp [c0]
  · simp only [hc, ite_false]
    exact Heap.read_allocate_away (h := h) (k := .channel) (t := .fifo kind) (v := c0)
      (key := WorkerHeap.fifo kind' ch) (by right; dsimp [WorkerHeap.fifo]; omega)

theorem WorkerHeap.createChannel_endpointsBelow {p : Nat} {h : WorkerHeap p} (hb : EndpointsBelow h)
    (kind : MessageKind) : EndpointsBelow (h.createChannel kind).2.2.2 := by
  intro kind' role e ch hr
  rw [WorkerHeap.createChannel_read_endpoint] at hr
  have hnext : (h.createChannel kind).2.2.2.next .channel = h.next .channel + 1 := by
    unfold WorkerHeap.createChannel Heap.allocate; simp
  rw [hnext]
  split at hr
  · split at hr
    · cases Option.some.inj hr; simp
    · cases hr
  · split at hr
    · split at hr
      · cases Option.some.inj hr; simp
      · cases hr
    · exact Nat.lt_succ_of_lt (hb kind' role e ch hr)

theorem WorkerHeap.cloneSender_endpointsBelow {p : Nat} {h rest : WorkerHeap p} {kind tx fresh}
    (hb : EndpointsBelow h) (hs : h.cloneSender kind tx = some (fresh, rest)) : EndpointsBelow rest := by
  classical
  unfold WorkerHeap.cloneSender at hs
  obtain ⟨ch, hch, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨c, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨c', -, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨upd, hrep, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  have hnext : upd.next .channel = h.next .channel := by
    rw [Heap.replace_next hrep]; simp
  intro kind' role e ch' hr
  rw [hnext]
  rw [Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.fifo, WorkerHeap.endpoint]))] at hr
  by_cases he : e.serial = h.next .endpoint
  · have heq : (⟨h.next .endpoint⟩ : ResourceId p .endpoint) = e := resourceId_ext he.symm
    unfold Heap.read WorkerHeap.endpoint at hr
    dsimp only at hr
    rw [heq, Heap.setEntry_here] at hr
    cases kind' <;> cases kind <;> cases role <;> simp at hr
    all_goals (cases Option.some.inj hr; exact hb _ .sender tx ch hch)
  · rw [Heap.read_mk_setEntry_away (by right; dsimp [WorkerHeap.endpoint]; omega)] at hr
    exact hb kind' role e ch' hr

theorem WorkerHeap.dropEnd_endpointsBelow {p : Nat} {h rest : WorkerHeap p} {kind role id drops}
    (hb : EndpointsBelow h) (hs : h.dropEnd kind role id = some (drops, rest)) : EndpointsBelow rest := by
  unfold WorkerHeap.dropEnd at hs
  obtain ⟨⟨ch, h'⟩, hrem, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨c, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hdo : ∀ (c' : Channel p kind.Msg) (upd : WorkerHeap p),
      h'.replace (WorkerHeap.fifo kind ch) c' = some upd → EndpointsBelow upd := by
    intro c' upd hrep kind' role' e ch' hr
    have hnext : upd.next .channel = h.next .channel := by
      rw [Heap.replace_next hrep, Heap.remove_next hrem]
    rw [hnext]
    rw [Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.fifo, WorkerHeap.endpoint]))] at hr
    by_cases he : id.serial = e.serial
    · rw [Heap.read_remove_self hrem (WorkerHeap.endpoint kind' role' e) rfl he] at hr; cases hr
    · rw [Heap.read_remove_away hrem (WorkerHeap.endpoint kind' role' e) (.inr he)] at hr
      exact hb kind' role' e ch' hr
  cases role with
  | sender =>
    simp only at hs
    obtain ⟨c', -, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨⟨_, _⟩, hpure, hs⟩ := Option.bind_eq_some_iff.mp hs
    cases Option.some.inj hpure
    obtain ⟨upd, hrep, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact hdo c' upd hrep
  | receiver =>
    simp only at hs
    obtain ⟨⟨d, c'⟩, -, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨upd, hrep, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact hdo c' upd hrep

-- Exhaustive case split over `CellEffect` and `SiteEffect` rows.
theorem cellEffect_endpointsBelow {A : ABI} {p : Nat} {pos : Nat} {s t : CellState p} {l : Label A p}
    {preds : List Nat} (hb : EndpointsBelow s.heap) (heff : CellEffect s l pos t preds) :
    EndpointsBelow t.heap := by
  obtain ⟨th, td, tt, tol, tm, tf⟩ := t
  obtain ⟨act, obs⟩ := l
  cases obs
  case envFile e =>
    obtain ⟨_, -, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb
  all_goals unfold CellEffect at heff; simp only at heff; obtain ⟨tls, -, heff⟩ := heff
  case worker op ans =>
    obtain ⟨eff, hstep, -, ht, -⟩ := heff
    have hhe : th = eff.heap := congrArg CellState.heap ht
    cases op with
    | dropEnd kind role id =>
      unfold WorkerOp.step at hstep
      obtain ⟨⟨drops, h'⟩, hdrop, heq⟩ := Option.bind_eq_some_iff.mp hstep
      cases Option.some.inj heq
      rw [hhe]; exact WorkerHeap.dropEnd_endpointsBelow hb hdrop
  case pushScope hb' d fl gid =>
    obtain ⟨id, upd, hsp, -, ht, -⟩ := heff
    have hhe : th = upd := congrArg CellState.heap ht
    rw [hhe]
    unfold WorkerHeap.scopePush at hsp
    obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
    obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
    obtain ⟨u, hrep, hsp⟩ := Option.bind_eq_some_iff.mp hsp
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
    intro kind' role e ch hr
    rw [Heap.replace_next hrep]; simp only
    rw [Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.endpoint])),
        Heap.read_mk_setEntry_away (by left; simp [WorkerHeap.endpoint])] at hr
    exact hb kind' role e ch hr
  case popScope gid =>
    obtain ⟨upd, hsp, ht, -⟩ := heff
    have hhe : th = upd := congrArg CellState.heap ht
    rw [hhe]
    unfold WorkerHeap.scopePop at hsp
    obtain ⟨tls', -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
    cases hgs : tls'.guards with
    | nil => simp [hgs] at hsp
    | cons cur rem =>
      simp only [hgs] at hsp
      obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
      obtain ⟨⟨res, rel⟩, hrem, hsp⟩ := Option.bind_eq_some_iff.mp hsp
      obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
      intro kind' role e ch hr
      rw [Heap.replace_next hsp, Heap.remove_next hrem]
      rw [Heap.read_after_replace_away hsp _ (.inl (by simp [WorkerHeap.endpoint])),
          Heap.read_remove_away hrem _ (.inl (by simp [WorkerHeap.endpoint]))] at hr
      exact hb kind' role e ch hr
  case flagWrite id bit =>
    obtain ⟨upd, hrep, ht, -⟩ := heff
    have hhe : th = upd := congrArg CellState.heap ht
    rw [hhe]
    intro kind' role e ch hr
    rw [Heap.replace_next hrep]
    rw [Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.endpoint]))] at hr
    exact hb kind' role e ch hr
  case poll fl src bit =>
    cases fl with
    | allocated id => obtain ⟨-, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb
    | never => obtain ⟨ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb
  case returnSite r =>
    obtain ⟨site, arg, val, tk⟩ := r
    unfold SiteEffect at heff
    cases site
    case channelNew kind =>
      obtain ⟨-, ht, -⟩ := heff
      have hhe : th = (s.heap.createChannel kind).2.2.2 := congrArg CellState.heap ht
      rw [hhe]; exact WorkerHeap.createChannel_endpointsBelow hb kind
    case send kind =>
      obtain ⟨out, h', hsend, -, ht, -⟩ := heff
      have hhe : th = h' := congrArg CellState.heap ht
      rw [hhe]
      unfold WorkerHeap.send at hsend
      obtain ⟨ch, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
      obtain ⟨c, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
      obtain ⟨⟨rep, c'⟩, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
      obtain ⟨upd, hrep, hsend⟩ := Option.bind_eq_some_iff.mp hsend
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hsend)
      intro kind' role e ch' hr
      rw [Heap.replace_next hrep]
      rw [Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.fifo, WorkerHeap.endpoint]))] at hr
      exact hb kind' role e ch' hr
    case recv kind =>
      obtain ⟨got, h', hrecv, -, ht⟩ := heff
      have hhe : th = h' := congrArg CellState.heap ht
      rw [hhe]
      unfold WorkerHeap.receive at hrecv
      obtain ⟨ch, -, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
      obtain ⟨c, -, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
      obtain ⟨⟨rep, c'⟩, -, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
      obtain ⟨upd, hrep, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrecv)
      intro kind' role e ch' hr
      rw [Heap.replace_next hrep]
      rw [Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.fifo, WorkerHeap.endpoint]))] at hr
      exact hb kind' role e ch' hr
    case senderClone kind =>
      obtain ⟨fr, h', hcl, -, ht, -⟩ := heff
      have hhe : th = h' := congrArg CellState.heap ht
      rw [hhe]; exact WorkerHeap.cloneSender_endpointsBelow hb hcl
    case spawn =>
      cases val with
      | Ok handle =>
        obtain ⟨-, ht, -⟩ := heff
        have hhe : th = s.heap.createLane.2 := congrArg CellState.heap ht
        rw [hhe]
        intro kind' role e ch hr
        change ch.serial < (s.heap.allocate .lane .threadLocal _).2.next .channel
        simp only [Heap.allocate]
        erw [Heap.read_allocate_away (by left; simp [WorkerHeap.endpoint])] at hr
        exact hb kind' role e ch hr
      | Err e =>
        obtain ⟨ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb
    case mutexNew m =>
      cases m with
      | idle =>
        rcases heff.1 with ⟨-, ht⟩ | ⟨-, ht⟩ <;>
          (have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb)
      | _ =>
        obtain ⟨-, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb
    case mutexLock m =>
      obtain ⟨_, _, _, _, -, -, -, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb
    case mutexUnlock m =>
      obtain ⟨_, _, -, -, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb
    case mutexIntoInner =>
      obtain ⟨_, -, -, -, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb
    all_goals
      try (rename_i m; cases m)
      all_goals
        first
        | (obtain ⟨_, _, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb)
        | (obtain ⟨_, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb)
        | (obtain ⟨ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb)
  all_goals
    first
    | (obtain ⟨_, _, _, _, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb)
    | (obtain ⟨_, _, _, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb)
    | (obtain ⟨_, ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb)
    | (obtain ⟨ht, -⟩ := heff; have hhe : th = s.heap := congrArg CellState.heap ht; rw [hhe]; exact hb)

theorem PoolCellTrace.endpointsBelow {A : ABI} (r : PoolCellTrace A) :
    ∀ m, m ≤ r.log.length → EndpointsBelow (r.cells m).heap := by
  intro m
  induction m with
  | zero =>
    intro _ kind role e ch hr
    classical
    unfold Heap.read at hr
    dsimp only [WorkerHeap.endpoint] at hr
    rw [r.startHeap.1 .endpoint e (by simp)] at hr
    cases hr
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := r.step m (by omega)
    split at heff
    · obtain ⟨-, -, -, -, -, -, hent, -, hnext⟩ := heff
      intro kind role e ch hr
      have heq := hent .endpoint e (by simp [LimitEntry])
      rw [Heap.read_of_entry_eq heq] at hr
      have hn : (r.cells (m + 1)).heap.next .channel = (r.cells m).heap.next .channel := by
        cases hobs : r.log[m].observation with
        | pushScope _ _ _ _ => rw [hobs] at hnext; exact hnext.2.2 .channel (by simp)
        | _ => rw [hobs] at hnext; exact hnext .channel
      rw [hn]
      exact hprev kind role e ch hr
    · exact cellEffect_endpointsBelow hprev heff

/-- Every channel queue entry originates from a prior `.send` on that channel. -/
private theorem siteEffect_classify {p : Nat} {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {s t : CellState p} {r : ReplyAt Generated.signature} {preds : List Nat}
    (heff : SiteEffect owner tls pos s r t preds) :
    (∃ k, r.site = .channelNew k) ∨ (∃ k, r.site = .send k) ∨ (∃ k, r.site = .recv k) ∨
    (∃ k, r.site = .senderClone k) ∨ (r.site = .spawn) ∨ (t.heap = s.heap) := by
  obtain ⟨site, arg, val, tk⟩ := r
  cases site with
  | channelNew k => exact .inl ⟨k, rfl⟩
  | send k => exact .inr (.inl ⟨k, rfl⟩)
  | recv k => exact .inr (.inr (.inl ⟨k, rfl⟩))
  | senderClone k => exact .inr (.inr (.inr (.inl ⟨k, rfl⟩)))
  | spawn => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | localKeyGet | atomicBoolLoad | exclusive _ | vecCapacity _ | hintTailCapacity | cacheCapacity
  | onceLockNew _ _ | onceLockGetOrInit _ _ =>
    exact .inr (.inr (.inr (.inr (.inr (by rw [heff.2.1])))))
  | verifierAcquire | verifierExchange | verifierFinish
  | atomicUpdate | mappedAligned | storeSize | decodedBytes _
  | arcStrongCount _ | arcPtrEqImage
  | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
  | catchWorker_parse_Input_recheck_0 =>
    exact .inr (.inr (.inr (.inr (.inr (by rw [heff.1])))))
  | onceLockGetMut _ | onceLockGetMutBack _ | onceLockTake _ =>
    exact .inr (.inr (.inr (.inr (.inr (by rw [heff.2.2.1])))))
  | mutexNew m =>
    cases m with
    | idle => rcases heff.1 with ⟨_, ht⟩ | ⟨_, ht⟩ <;> exact .inr (.inr (.inr (.inr (.inr (by rw [ht])))))
    | _ => exact .inr (.inr (.inr (.inr (.inr (by rw [heff.2.1])))))
  | mutexLock _ =>
    obtain ⟨_, _, _, _, -, -, -, ht, -⟩ := heff
    exact .inr (.inr (.inr (.inr (.inr (by rw [ht])))))
  | mutexUnlock _ =>
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact .inr (.inr (.inr (.inr (.inr (by rw [ht])))))
  | mutexIntoInner =>
    obtain ⟨_, -, -, -, ht, -⟩ := heff
    exact .inr (.inr (.inr (.inr (.inr (by rw [ht])))))
  | processId | fileOpen | fileSyncAll | fsRename | removeFile
  | bufNew | bufWriteAll | bufFlush | bufSeek | bufStreamPosition | bufIntoInner =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact .inr (.inr (.inr (.inr (.inr (by rw [ht])))))

private theorem cellEffect_classify {A : ABI} {p pos : Nat} {s t : CellState p}
    {l : Label A p} {preds : List Nat} (heff : CellEffect s l pos t preds) :
    (∃ op ans, l.observation = .worker op ans) ∨
    (∃ h d f g, l.observation = .pushScope h d f g) ∨
    (∃ g, l.observation = .popScope g) ∨
    (∃ id b, l.observation = .flagWrite id b) ∨
    (∃ r, l.observation = .returnSite r) ∨
    (t.heap = s.heap) := by
  obtain ⟨act, obs⟩ := l
  cases obs with
  | envFile _ => obtain ⟨_, -, ht, -⟩ := heff; exact .inr (.inr (.inr (.inr (.inr (by rw [ht])))))
  | worker op ans => exact .inl ⟨op, ans, rfl⟩
  | pushScope h d f g => exact .inr (.inl ⟨h, d, f, g, rfl⟩)
  | popScope g => exact .inr (.inr (.inl ⟨g, rfl⟩))
  | flagWrite id b => exact .inr (.inr (.inr (.inl ⟨id, b, rfl⟩)))
  | returnSite r => exact .inr (.inr (.inr (.inr (.inl ⟨r, rfl⟩))))
  | poll fl _ _ =>
    obtain ⟨_, -, heff⟩ := heff
    cases fl with
    | allocated _ => exact .inr (.inr (.inr (.inr (.inr (by rw [heff.2.1])))))
    | never => exact .inr (.inr (.inr (.inr (.inr (by rw [heff.1])))))
  | dropPublic _ | enterABI _ _ | leaveABI _ _ _ _ | beginSite _ _ _ | draw _ _ _ | leaveThread _
  | beginStagedDrop _ _ | endStagedDrop _ _ | leaveUnwoundSite _ _ _ | leaveUnwoundABI _ _ | leaveUnwoundThread _ =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact .inr (.inr (.inr (.inr (.inr (by rw [ht])))))
  | enterThread _ | onceLockInit _ _ _ _ _ =>
    obtain ⟨_, -, -, ht, -⟩ := heff
    exact .inr (.inr (.inr (.inr (.inr (by rw [ht])))))
  | dropBuffer _ _ =>
    obtain ⟨_, -, _, -, -, ht, -⟩ := heff
    exact .inr (.inr (.inr (.inr (.inr (by rw [ht])))))
  | unwindMutex _ _ _ =>
    obtain ⟨_, -, _, _, -, -, ht, -⟩ := heff
    exact .inr (.inr (.inr (.inr (.inr (by rw [ht])))))

theorem PoolCellTrace.channel_queue_origin {A : ABI} (r : PoolCellTrace A) :
    ∀ m (hm : m ≤ r.log.length),
      ∀ (kind : MessageKind) (ch : ResourceId r.p .channel) (c : Channel r.p kind.Msg),
        (r.cells m).heap.read (WorkerHeap.fifo kind ch) = some c →
        ∀ sent ∈ c.queue,
          ∃ (hp : sent.position < m) (act : Activation r.p) (tx : std.sync.mpsc.Sender kind.Msg) (tk : Nat),
            r.log[sent.position]'(by omega) = ⟨act, .returnSite ⟨.send kind, (tx, sent.value), .Ok (), tk⟩⟩ ∧
            (r.cells sent.position).heap.read (WorkerHeap.endpoint kind .sender ⟨tx.endpoint⟩) = some ch := by
  intro m
  induction m with
  | zero =>
    intro _ kind ch c hr
    classical
    unfold Heap.read at hr
    dsimp only [WorkerHeap.fifo] at hr
    rw [r.startHeap.1 .channel ch (by simp)] at hr
    cases hr
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hml : m < r.log.length := by omega
    have hstep := r.step m hml
    obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hstep
    split at heff
    · obtain ⟨-, -, -, -, -, -, hent, -, -⟩ := heff
      intro kind ch c hr sent hmem
      rw [Heap.read_of_entry_eq (hent .channel ch (by simp [LimitEntry]))] at hr
      obtain ⟨hp, act, tx, tk, hl, hend⟩ := hprev kind ch c hr sent hmem
      exact ⟨Nat.lt_succ_of_lt hp, act, tx, tk, hl, hend⟩
    · -- Case split on `r.log[m]`
      have liftPrev : ∀ (kind : MessageKind) (ch : ResourceId r.p .channel) (c : Channel r.p kind.Msg),
          (r.cells m).heap.read (WorkerHeap.fifo kind ch) = some c →
          ∀ sent ∈ c.queue,
            ∃ (hp : sent.position < m + 1) (act : Activation r.p) (tx : std.sync.mpsc.Sender kind.Msg) (tk : Nat),
              r.log[sent.position]'(by omega) = ⟨act, .returnSite ⟨.send kind, (tx, sent.value), .Ok (), tk⟩⟩ ∧
              (r.cells sent.position).heap.read (WorkerHeap.endpoint kind .sender ⟨tx.endpoint⟩) = some ch := by
        intro kind ch c hr sent hmem
        obtain ⟨hp, act, tx, tk, hl, hend⟩ := hprev kind ch c hr sent hmem
        exact ⟨Nat.lt_succ_of_lt hp, act, tx, tk, hl, hend⟩
      have hsame_heap : (r.cells (m + 1)).heap = (r.cells m).heap →
          ∀ (kind : MessageKind) (ch : ResourceId r.p .channel) (c : Channel r.p kind.Msg),
            (r.cells (m + 1)).heap.read (WorkerHeap.fifo kind ch) = some c →
            ∀ sent ∈ c.queue,
              ∃ (hp : sent.position < m + 1) (act : Activation r.p) (tx : std.sync.mpsc.Sender kind.Msg) (tk : Nat),
                r.log[sent.position]'(by omega) = ⟨act, .returnSite ⟨.send kind, (tx, sent.value), .Ok (), tk⟩⟩ ∧
                (r.cells sent.position).heap.read (WorkerHeap.endpoint kind .sender ⟨tx.endpoint⟩) = some ch := by
        intro hhe kind ch c hr; rw [hhe] at hr; exact liftPrev kind ch c hr
      generalize hlm : r.log[m] = l at heff
      obtain ⟨act, obs⟩ := l
      rcases cellEffect_classify heff with
        ⟨op, ans, rfl⟩ | ⟨hb', d, fl, gid, rfl⟩ | ⟨gid, rfl⟩ | ⟨id, bit, rfl⟩ | ⟨rep, rfl⟩ | hhe
      · obtain ⟨tls, -, heff⟩ := heff
        obtain ⟨eff, hst, -, ht, -⟩ := heff
        have hhe : (r.cells (m + 1)).heap = eff.heap := congrArg CellState.heap ht
        cases op with
        | dropEnd kind' role id =>
          unfold WorkerOp.step at hst
          obtain ⟨⟨drops, h'⟩, hdrop, heq⟩ := Option.bind_eq_some_iff.mp hst
          cases Option.some.inj heq
          intro kind ch c hr sent hmem
          rw [hhe] at hr
          unfold WorkerHeap.dropEnd at hdrop
          obtain ⟨⟨ch₀, h₀⟩, hrem, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
          obtain ⟨c₀, hc₀, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
          have hc₀' : (r.cells m).heap.read (WorkerHeap.fifo kind' ch₀) = some c₀ := by
            rwa [Heap.read_remove_away hrem _ (.inl (by simp [WorkerHeap.fifo, WorkerHeap.endpoint]))] at hc₀
          have checkRep : ∀ (c' : Channel r.p kind'.Msg) (upd : WorkerHeap r.p),
              h₀.replace (WorkerHeap.fifo kind' ch₀) c' = some upd →
              (∀ s ∈ c'.queue, s ∈ c₀.queue) →
              upd.read (WorkerHeap.fifo kind ch) = some c →
              ∃ (hp : sent.position < m + 1) (act : Activation r.p) (tx : std.sync.mpsc.Sender kind.Msg) (tk : Nat),
                r.log[sent.position]'(by omega) = ⟨act, .returnSite ⟨.send kind, (tx, sent.value), .Ok (), tk⟩⟩ ∧
                (r.cells sent.position).heap.read (WorkerHeap.endpoint kind .sender ⟨tx.endpoint⟩) = some ch := by
            intro c' upd hrep hsub hr'
            by_cases hch : ch₀.serial = ch.serial
            · by_cases hk : kind' = kind
              · subst hk
                have hcheq : ch₀ = ch := resourceId_ext hch
                subst hcheq
                rw [Heap.read_after_replace hrep] at hr'
                cases Option.some.inj hr'
                exact liftPrev kind' ch₀ c₀ hc₀' sent (hsub sent hmem)
              · rw [Heap.read_after_replace_diff_tag (WorkerHeap.fifo kind ch) hrep rfl hch (fun _ h => hk (WorkerCell.fifo.inj h))] at hr'
                cases hr'
            · rw [Heap.read_after_replace_away hrep (WorkerHeap.fifo kind ch) (.inr hch),
                  Heap.read_remove_away hrem (WorkerHeap.fifo kind ch) (.inl (by simp [WorkerHeap.fifo, WorkerHeap.endpoint]))] at hr'
              exact liftPrev kind ch c hr' sent hmem
          cases role with
          | sender =>
            simp only at hdrop
            obtain ⟨c', hds, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
            obtain ⟨⟨_, _⟩, hpure, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
            cases Option.some.inj hpure
            obtain ⟨upd, hrep, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hdrop)
            unfold Channel.dropSender at hds
            obtain ⟨_, -, hds⟩ := Option.bind_eq_some_iff.mp hds
            cases Option.some.inj hds
            exact checkRep _ upd hrep (fun _ h => h) hr
          | receiver =>
            simp only at hdrop
            obtain ⟨⟨_, c'⟩, hdr, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
            obtain ⟨upd, hrep, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hdrop)
            unfold Channel.dropReceiver at hdr
            obtain ⟨_, -, hdr⟩ := Option.bind_eq_some_iff.mp hdr
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hdr)
            exact checkRep _ upd hrep (fun _ h => by cases h) hr
      · obtain ⟨tls, -, heff⟩ := heff
        obtain ⟨id, upd, hsp, -, ht, -⟩ := heff
        have hhe : (r.cells (m + 1)).heap = upd := congrArg CellState.heap ht
        unfold WorkerHeap.scopePush at hsp
        obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
        obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
        obtain ⟨u, hrep, hsp⟩ := Option.bind_eq_some_iff.mp hsp
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
        intro kind ch c hr
        rw [hhe, Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.fifo])),
            Heap.read_mk_setEntry_away (by left; simp [WorkerHeap.fifo])] at hr
        exact liftPrev kind ch c hr
      · obtain ⟨tls, -, heff⟩ := heff
        obtain ⟨upd, hsp, ht, -⟩ := heff
        have hhe : (r.cells (m + 1)).heap = upd := congrArg CellState.heap ht
        unfold WorkerHeap.scopePop at hsp
        obtain ⟨tls', -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
        cases hgs : tls'.guards with
        | nil => simp [hgs] at hsp
        | cons cur rem =>
          simp only [hgs] at hsp
          obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
          obtain ⟨⟨res, rel⟩, hrem, hsp⟩ := Option.bind_eq_some_iff.mp hsp
          obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
          intro kind ch c hr
          rw [hhe, Heap.read_after_replace_away hsp _ (.inl (by simp [WorkerHeap.fifo])),
              Heap.read_remove_away hrem _ (.inl (by simp [WorkerHeap.fifo]))] at hr
          exact liftPrev kind ch c hr
      · obtain ⟨tls, -, heff⟩ := heff
        obtain ⟨upd, hrep, ht, -⟩ := heff
        have hhe : (r.cells (m + 1)).heap = upd := congrArg CellState.heap ht
        intro kind ch c hr
        rw [hhe, Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.fifo]))] at hr
        exact liftPrev kind ch c hr
      · obtain ⟨tls, -, heff⟩ := heff
        rcases siteEffect_classify heff with ⟨kind', hs⟩ | ⟨kind', hs⟩ | ⟨kind', hs⟩ | ⟨kind', hs⟩ | hs | hhe
        · obtain ⟨site, arg, val, tk⟩ := rep; cases hs
          obtain ⟨-, ht, -⟩ := heff
          have hhe : (r.cells (m + 1)).heap = ((r.cells m).heap.createChannel kind').2.2.2 :=
            congrArg CellState.heap ht
          intro kind ch c hr sent hmem
          rw [hhe, WorkerHeap.createChannel_read_fifo] at hr
          split at hr
          · split at hr
            · rename_i eq; subst eq
              cases Option.some.inj hr
              cases hmem
            · cases hr
          · exact liftPrev kind ch c hr sent hmem
        · obtain ⟨site, arg, val, tk⟩ := rep; cases hs
          obtain ⟨tx, v⟩ := arg
          obtain ⟨out, h', hsend, hmatch, ht, -⟩ := heff
          have hhe : (r.cells (m + 1)).heap = h' := congrArg CellState.heap ht
          unfold WorkerHeap.send at hsend
          obtain ⟨ch₀, hch₀, hsend⟩ := Option.bind_eq_some_iff.mp hsend
          obtain ⟨c₀, hc₀, hsend⟩ := Option.bind_eq_some_iff.mp hsend
          obtain ⟨⟨out', c'⟩, hcsend, hsend⟩ := Option.bind_eq_some_iff.mp hsend
          obtain ⟨upd, hrep, hsend⟩ := Option.bind_eq_some_iff.mp hsend
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsend)
          intro kind ch c hr sent hmem
          rw [hhe] at hr
          by_cases hch : ch₀.serial = ch.serial
          · by_cases hk : kind' = kind
            · subst hk
              have hcheq : ch₀ = ch := resourceId_ext hch
              subst hcheq
              rw [Heap.read_after_replace hrep] at hr
              cases Option.some.inj hr
              unfold Channel.send at hcsend
              obtain ⟨_, -, hcsend⟩ := Option.bind_eq_some_iff.mp hcsend
              split at hcsend
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcsend)
                cases val with
                | Ok u =>
                  cases u
                  simp only [List.mem_append, List.mem_singleton] at hmem
                  rcases hmem with hold | rfl
                  · exact liftPrev kind' ch₀ c₀ hc₀ sent hold
                  · exact ⟨Nat.lt_succ_self m, act, tx, tk, hlm, hch₀⟩
                | Err _ => cases hmatch
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcsend)
                exact liftPrev kind' ch₀ c₀ hc₀ sent hmem
            · rw [Heap.read_after_replace_diff_tag (WorkerHeap.fifo kind ch) hrep rfl hch (fun _ h => hk (WorkerCell.fifo.inj h))] at hr
              cases hr
          · rw [Heap.read_after_replace_away hrep (WorkerHeap.fifo kind ch) (.inr hch)] at hr
            exact liftPrev kind ch c hr sent hmem
        · obtain ⟨site, arg, val, tk⟩ := rep; cases hs
          obtain ⟨got, h', hrecv, -, ht⟩ := heff
          have hhe : (r.cells (m + 1)).heap = h' := congrArg CellState.heap ht
          unfold WorkerHeap.receive at hrecv
          obtain ⟨ch₀, -, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
          obtain ⟨c₀, hc₀, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
          obtain ⟨⟨got', c'⟩, hcrecv, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
          obtain ⟨upd, hrep, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrecv)
          intro kind ch c hr sent hmem
          rw [hhe] at hr
          by_cases hch : ch₀.serial = ch.serial
          · by_cases hk : kind' = kind
            · subst hk
              have hcheq : ch₀ = ch := resourceId_ext hch
              subst hcheq
              rw [Heap.read_after_replace hrep] at hr
              cases Option.some.inj hr
              have hsub : sent ∈ c₀.queue := by
                cases got' with
                | some msg =>
                  obtain ⟨-, rest, hq, rfl⟩ := Channel.receive_message.mp hcrecv
                  rw [hq]; exact List.mem_cons_of_mem _ hmem
                | none =>
                  obtain ⟨-, -, -, rfl⟩ := Channel.receive_disconnected.mp hcrecv
                  exact hmem
              exact liftPrev kind' ch₀ c₀ hc₀ sent hsub
            · rw [Heap.read_after_replace_diff_tag (WorkerHeap.fifo kind ch) hrep rfl hch (fun _ h => hk (WorkerCell.fifo.inj h))] at hr
              cases hr
          · rw [Heap.read_after_replace_away hrep (WorkerHeap.fifo kind ch) (.inr hch)] at hr
            exact liftPrev kind ch c hr sent hmem
        · obtain ⟨site, arg, val, tk⟩ := rep; cases hs
          obtain ⟨fr, h', hcl, -, ht, -⟩ := heff
          have hhe : (r.cells (m + 1)).heap = h' := congrArg CellState.heap ht
          unfold WorkerHeap.cloneSender at hcl
          obtain ⟨ch₀, -, hcl⟩ := Option.bind_eq_some_iff.mp hcl
          obtain ⟨c₀, hc₀, hcl⟩ := Option.bind_eq_some_iff.mp hcl
          obtain ⟨c', hcs, hcl⟩ := Option.bind_eq_some_iff.mp hcl
          obtain ⟨upd, hrep, hcl⟩ := Option.bind_eq_some_iff.mp hcl
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hcl)
          intro kind ch c hr sent hmem
          rw [hhe] at hr
          by_cases hch : ch₀.serial = ch.serial
          · by_cases hk : kind' = kind
            · subst hk
              have hcheq : ch₀ = ch := resourceId_ext hch
              subst hcheq
              rw [Heap.read_after_replace hrep] at hr
              cases Option.some.inj hr
              unfold Channel.cloneSender at hcs
              obtain ⟨_, -, hcs⟩ := Option.bind_eq_some_iff.mp hcs
              cases Option.some.inj hcs
              exact liftPrev kind' ch₀ c₀ hc₀ sent hmem
            · rw [Heap.read_after_replace_diff_tag (WorkerHeap.fifo kind ch) hrep rfl hch (fun _ h => hk (WorkerCell.fifo.inj h))] at hr
              cases hr
          · rw [Heap.read_after_replace_away hrep (WorkerHeap.fifo kind ch) (.inr hch),
                Heap.read_mk_setEntry_away (by left; simp [WorkerHeap.fifo])] at hr
            exact liftPrev kind ch c hr sent hmem
        · obtain ⟨site, arg, val, tk⟩ := rep; cases hs
          cases val with
          | Ok handle =>
            obtain ⟨-, ht, -⟩ := heff
            have hhe : (r.cells (m + 1)).heap = (r.cells m).heap.createLane.2 :=
              congrArg CellState.heap ht
            intro kind ch c hr
            rw [hhe] at hr
            unfold WorkerHeap.createLane at hr
            erw [Heap.read_allocate_away (by left; simp [WorkerHeap.fifo])] at hr
            exact liftPrev kind ch c hr
          | Err _ => obtain ⟨ht, -⟩ := heff; exact hsame_heap (by rw [ht])
        · exact hsame_heap hhe
      · exact hsame_heap hhe

/-- After `.channelNew .result` creates `(tx, rx)` with channel `ch` at `p_ch`, if no `.senderClone .result` occurs,
then at every later state `m`: (1) `tx` is the only `.result` sender endpoint pointing to `ch`, and (2) `rx` still
points to `ch` if live. -/
def ResultChannelInv {p : Nat} (h : WorkerHeap p) (ch : ResourceId p .channel) (tx rx : Nat) : Prop :=
  (∀ e : ResourceId p .endpoint, h.read (WorkerHeap.endpoint .result .sender e) = some ch → e.serial = tx) ∧
  (∀ ch' : ResourceId p .channel, h.read (WorkerHeap.endpoint .result .receiver ⟨rx⟩) = some ch' → ch' = ch)

theorem PoolCellTrace.resultChannel_inv {A : ABI} (r : PoolCellTrace A)
    {p_ch : Nat} (hpch : p_ch < r.log.length) {act : Activation r.p} {tx rx tk}
    (hl : r.log[p_ch] = ⟨act, .returnSite ⟨.channelNew .result, (), (tx, rx), tk⟩⟩) :
    ∀ m, p_ch + 1 ≤ m → m ≤ r.log.length →
      ResultChannelInv (r.cells m).heap ⟨(r.cells p_ch).heap.next .channel⟩ tx.endpoint rx.endpoint := by
  set ch : ResourceId r.p .channel := ⟨(r.cells p_ch).heap.next .channel⟩
  have hstep0 := r.step p_ch hpch
  rw [hl] at hstep0
  obtain ⟨htx, hrx, hnext_ep⟩ := hstep0.channelNew_endpoints
  have hbelow0 := r.endpointsBelow p_ch (Nat.le_of_lt hpch)
  have hhe0 : (r.cells (p_ch + 1)).heap = ((r.cells p_ch).heap.createChannel .result).2.2.2 := by
    obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hstep0
    rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
    obtain ⟨tls, -, -, ht, -⟩ := heff
    exact congrArg CellState.heap ht
  have hch_next0 : (r.cells (p_ch + 1)).heap.next .channel = ch.serial + 1 := by
    rw [hhe0]; unfold WorkerHeap.createChannel Heap.allocate; simp [ch]
  have hbase : ResultChannelInv (r.cells (p_ch + 1)).heap ch tx.endpoint rx.endpoint := by
    refine ⟨fun e hr => ?_, fun ch' hr => ?_⟩
    · rw [hhe0, WorkerHeap.createChannel_read_endpoint] at hr
      split at hr
      · simp at hr
      · split at hr
        · rename_i h0; omega
        · have hb := hbelow0 .result .sender e ch hr
          change (r.cells p_ch).heap.next .channel < (r.cells p_ch).heap.next .channel at hb
          omega
    · rw [hhe0, WorkerHeap.createChannel_read_endpoint] at hr
      simp only [hrx, ite_true, and_self] at hr
      exact (Option.some.inj hr).symm
  intro m hle hm
  induction m, hle using Nat.le_induction with
  | base => exact hbase
  | succ m hpm ih =>
    have hprev := ih (by omega)
    have hml : m < r.log.length := by omega
    have hch_lt : ch.serial < (r.cells m).heap.next .channel := by
      have mono := r.heap_next_le hpm (Nat.le_of_lt hml) .channel; omega
    have hrx_lt : rx.endpoint < (r.cells m).heap.next .endpoint := by
      have mono := r.heap_next_le hpm (Nat.le_of_lt hml) .endpoint; omega
    have hstep := r.step m hml
    obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hstep
    split at heff
    · obtain ⟨-, -, -, -, -, -, hent, -, -⟩ := heff
      refine ⟨fun e hr => hprev.1 e ?_, fun ch' hr => hprev.2 ch' ?_⟩
      · rwa [Heap.read_of_entry_eq (hent .endpoint e (by simp [LimitEntry]))] at hr
      · rwa [Heap.read_of_entry_eq (hent .endpoint ⟨rx.endpoint⟩ (by simp [LimitEntry]))] at hr
    · have hsame : (r.cells (m + 1)).heap = (r.cells m).heap →
          ResultChannelInv (r.cells (m + 1)).heap ch tx.endpoint rx.endpoint := by
        intro hhe; rw [hhe]; exact hprev
      have hrep_non_ep : ∀ {key : CellKey r.p (workerCells r.p)} {v} {upd : WorkerHeap r.p},
          (r.cells (m + 1)).heap = upd → key.kind ≠ .endpoint →
          (r.cells m).heap.replace key v = some upd →
          ResultChannelInv (r.cells (m + 1)).heap ch tx.endpoint rx.endpoint := by
        intro key v upd hhe hk hrep
        rw [hhe]
        refine ⟨fun e hr => hprev.1 e ?_, fun ch' hr => hprev.2 ch' ?_⟩ <;>
          rwa [Heap.read_after_replace_away hrep _ (.inl hk)] at hr
      generalize hlm : r.log[m] = l at heff
      obtain ⟨act', obs⟩ := l
      rcases cellEffect_classify heff with
        ⟨op, ans, rfl⟩ | ⟨hb', d, fl, gid, rfl⟩ | ⟨gid, rfl⟩ | ⟨id, bit, rfl⟩ | ⟨rep, rfl⟩ | hhe
      · obtain ⟨tls, -, heff⟩ := heff
        obtain ⟨eff, hst, -, ht, -⟩ := heff
        have hhe : (r.cells (m + 1)).heap = eff.heap := congrArg CellState.heap ht
        cases op with
        | dropEnd kind' role id =>
          unfold WorkerOp.step at hst
          obtain ⟨⟨drops, h'⟩, hdrop, heq⟩ := Option.bind_eq_some_iff.mp hst
          cases Option.some.inj heq
          unfold WorkerHeap.dropEnd at hdrop
          obtain ⟨⟨ch₀, h₀⟩, hrem, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
          obtain ⟨c₀, -, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
          have hdo : ∀ (c' : Channel r.p kind'.Msg) (upd : WorkerHeap r.p),
              h₀.replace (WorkerHeap.fifo kind' ch₀) c' = some upd →
              ResultChannelInv upd ch tx.endpoint rx.endpoint := by
            intro c' upd hrep
            refine ⟨fun e hr => ?_, fun ch' hr => ?_⟩
            · rw [Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.fifo, WorkerHeap.endpoint]))] at hr
              by_cases he : id.serial = e.serial
              · rw [Heap.read_remove_self hrem (WorkerHeap.endpoint .result .sender e) rfl he] at hr; cases hr
              · rw [Heap.read_remove_away hrem (WorkerHeap.endpoint .result .sender e) (.inr he)] at hr; exact hprev.1 e hr
            · rw [Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.fifo, WorkerHeap.endpoint]))] at hr
              by_cases he : id.serial = rx.endpoint
              · rw [Heap.read_remove_self hrem (WorkerHeap.endpoint .result .receiver ⟨rx.endpoint⟩) rfl he] at hr; cases hr
              · rw [Heap.read_remove_away hrem (WorkerHeap.endpoint .result .receiver ⟨rx.endpoint⟩) (.inr he)] at hr; exact hprev.2 ch' hr
          rw [hhe]
          cases role with
          | sender =>
            simp only at hdrop
            obtain ⟨c', -, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
            obtain ⟨⟨_, _⟩, hpure, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
            cases Option.some.inj hpure
            obtain ⟨upd, hrep, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hdrop)
            exact hdo c' upd hrep
          | receiver =>
            simp only at hdrop
            obtain ⟨⟨_, c'⟩, -, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
            obtain ⟨upd, hrep, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hdrop)
            exact hdo c' upd hrep
      · obtain ⟨tls, -, heff⟩ := heff
        obtain ⟨id, upd, hsp, -, ht, -⟩ := heff
        have hhe : (r.cells (m + 1)).heap = upd := congrArg CellState.heap ht
        unfold WorkerHeap.scopePush at hsp
        obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
        obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
        obtain ⟨u, hrep, hsp⟩ := Option.bind_eq_some_iff.mp hsp
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
        rw [hhe]
        refine ⟨fun e hr => hprev.1 e ?_, fun ch' hr => hprev.2 ch' ?_⟩ <;>
          rwa [Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.endpoint])),
               Heap.read_mk_setEntry_away (by left; simp [WorkerHeap.endpoint])] at hr
      · obtain ⟨tls, -, heff⟩ := heff
        obtain ⟨upd, hsp, ht, -⟩ := heff
        have hhe : (r.cells (m + 1)).heap = upd := congrArg CellState.heap ht
        unfold WorkerHeap.scopePop at hsp
        obtain ⟨tls', -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
        cases hgs : tls'.guards with
        | nil => simp [hgs] at hsp
        | cons cur rem =>
          simp only [hgs] at hsp
          obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
          obtain ⟨⟨res, rel⟩, hrem, hsp⟩ := Option.bind_eq_some_iff.mp hsp
          obtain ⟨_, -, hsp⟩ := Option.bind_eq_some_iff.mp hsp
          rw [hhe]
          refine ⟨fun e hr => hprev.1 e ?_, fun ch' hr => hprev.2 ch' ?_⟩ <;>
            rwa [Heap.read_after_replace_away hsp _ (.inl (by simp [WorkerHeap.endpoint])),
                 Heap.read_remove_away hrem _ (.inl (by simp [WorkerHeap.endpoint]))] at hr
      · obtain ⟨tls, -, heff⟩ := heff
        obtain ⟨upd, hrep, ht, -⟩ := heff
        exact hrep_non_ep (congrArg CellState.heap ht) (by simp) hrep
      · obtain ⟨tls, -, heff⟩ := heff
        have hno_m := r.noResultSenderClone hml hlm
        rcases siteEffect_classify heff with ⟨kind', hs⟩ | ⟨kind', hs⟩ | ⟨kind', hs⟩ | ⟨kind', hs⟩ | hs | hhe
        · obtain ⟨site, arg, val, tk'⟩ := rep; cases hs
          obtain ⟨-, ht, -⟩ := heff
          have hhe : (r.cells (m + 1)).heap = ((r.cells m).heap.createChannel kind').2.2.2 :=
            congrArg CellState.heap ht
          rw [hhe]
          refine ⟨fun e hr => ?_, fun ch' hr => ?_⟩
          · rw [WorkerHeap.createChannel_read_endpoint] at hr
            split at hr
            · simp at hr
            · split at hr
              · split at hr
                · have heq := Option.some.inj hr
                  have := congrArg ResourceId.serial heq
                  dsimp only at this; omega
                · cases hr
              · exact hprev.1 e hr
          · rw [WorkerHeap.createChannel_read_endpoint] at hr
            have hne1 : ¬ (rx.endpoint = (r.cells m).heap.next .endpoint + 1) := by omega
            have hne0 : ¬ (rx.endpoint = (r.cells m).heap.next .endpoint) := by omega
            simp only [hne1, hne0, ite_false] at hr
            exact hprev.2 ch' hr
        · obtain ⟨site, arg, val, tk'⟩ := rep; cases hs
          obtain ⟨out, h', hsend, -, ht, -⟩ := heff
          unfold WorkerHeap.send at hsend
          obtain ⟨ch₀, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
          obtain ⟨c₀, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
          obtain ⟨⟨_, c'⟩, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
          obtain ⟨upd, hrep, hsend⟩ := Option.bind_eq_some_iff.mp hsend
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hsend)
          exact hrep_non_ep (congrArg CellState.heap ht) (by simp [WorkerHeap.fifo]) hrep
        · obtain ⟨site, arg, val, tk'⟩ := rep; cases hs
          obtain ⟨got, h', hrecv, -, ht⟩ := heff
          unfold WorkerHeap.receive at hrecv
          obtain ⟨ch₀, -, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
          obtain ⟨c₀, -, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
          obtain ⟨⟨_, c'⟩, -, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
          obtain ⟨upd, hrep, hrecv⟩ := Option.bind_eq_some_iff.mp hrecv
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrecv)
          exact hrep_non_ep (congrArg CellState.heap ht) (by simp [WorkerHeap.fifo]) hrep
        · obtain ⟨site, arg, val, tk'⟩ := rep; cases hs
          cases kind' with
          | result => exact absurd rfl hno_m
          | task =>
            obtain ⟨fr, h', hcl, -, ht, -⟩ := heff
            have hhe : (r.cells (m + 1)).heap = h' := congrArg CellState.heap ht
            unfold WorkerHeap.cloneSender at hcl
            obtain ⟨ch₀, -, hcl⟩ := Option.bind_eq_some_iff.mp hcl
            obtain ⟨c₀, -, hcl⟩ := Option.bind_eq_some_iff.mp hcl
            obtain ⟨c', -, hcl⟩ := Option.bind_eq_some_iff.mp hcl
            obtain ⟨upd, hrep, hcl⟩ := Option.bind_eq_some_iff.mp hcl
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hcl)
            rw [hhe]
            refine ⟨fun e hr => ?_, fun ch' hr => ?_⟩
            · rw [Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.fifo, WorkerHeap.endpoint]))] at hr
              by_cases he : e.serial = (r.cells m).heap.next .endpoint
              · classical
                have heq : (⟨(r.cells m).heap.next .endpoint⟩ : ResourceId r.p .endpoint) = e := resourceId_ext he.symm
                unfold Heap.read WorkerHeap.endpoint at hr
                dsimp only at hr
                rw [heq, Heap.setEntry_here] at hr
                simp at hr
              · rw [Heap.read_mk_setEntry_away (by right; dsimp [WorkerHeap.endpoint]; omega)] at hr
                exact hprev.1 e hr
            · rw [Heap.read_after_replace_away hrep _ (.inl (by simp [WorkerHeap.fifo, WorkerHeap.endpoint])),
                  Heap.read_mk_setEntry_away (by right; dsimp [WorkerHeap.endpoint]; omega)] at hr
              exact hprev.2 ch' hr
        · obtain ⟨site, arg, val, tk'⟩ := rep; cases hs
          cases val with
          | Ok handle =>
            obtain ⟨-, ht, -⟩ := heff
            have hhe : (r.cells (m + 1)).heap = (r.cells m).heap.createLane.2 :=
              congrArg CellState.heap ht
            rw [hhe]
            unfold WorkerHeap.createLane
            refine ⟨fun e hr => hprev.1 e ?_, fun ch' hr => hprev.2 ch' ?_⟩ <;>
              (erw [Heap.read_allocate_away (by left; simp [WorkerHeap.endpoint])] at hr; exact hr)
          | Err _ => obtain ⟨ht, -⟩ := heff; exact hsame (by rw [ht])
        · exact hsame hhe
      · exact hsame hhe

/-- When `.recv .result rx` returns `.Ok res` at `p_rv` after `.channelNew .result` created `(tx, rx)` at `p_ch`,
there is an earlier `p_send` (`p_ch < p_send < p_rv`) where some activation executed `.send .result (tx, res)`
returning `.Ok ()`. -/
theorem PoolCellTrace.resultChannel_origin {A : ABI} (r : PoolCellTrace A)
    {p_ch p_rv : Nat} (hlt : p_ch < p_rv) (hprv : p_rv < r.log.length)
    {act₁ act₂ : Activation r.p} {tx rx tk₁ tk₂} {res : WorkerValue}
    (hl₁ : r.log[p_ch] = ⟨act₁, .returnSite ⟨.channelNew .result, (), (tx, rx), tk₁⟩⟩)
    (hl₂ : r.log[p_rv] = ⟨act₂, .returnSite ⟨.recv .result, rx, .Ok res, tk₂⟩⟩) :
    ∃ (p_send : Nat) (_ : p_ch < p_send) (_ : p_send < p_rv) (thr : Activation r.p) (tk_s : Nat),
      r.log[p_send]'(by omega) = ⟨thr, .returnSite ⟨.send .result, (tx, res), .Ok (), tk_s⟩⟩ := by
  have hinv_rv := r.resultChannel_inv (by omega) hl₁ p_rv (by omega) (Nat.le_of_lt hprv)
  have hstep := r.step p_rv hprv
  rw [hl₂] at hstep
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hstep
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
  obtain ⟨tls, -, got, h', hrecv, hmatch, -⟩ := heff
  obtain ⟨ch, c, out, hrx_ch, hc, hcrecv, -⟩ := WorkerHeap.receive_cells hrecv
  cases got with
  | none => cases hmatch
  | some sent =>
    obtain ⟨rfl, -⟩ := hmatch
    dsimp only [workerCells, WorkerHeap.fifo, WorkerHeap.endpoint, WorkerCell.Value] at ch c out hrx_ch hc hcrecv
    obtain ⟨-, rest, hq, -⟩ := Channel.receive_message.mp hcrecv
    have hch_eq : ch = ⟨(r.cells p_ch).heap.next .channel⟩ := hinv_rv.2 ch hrx_ch
    subst hch_eq
    have hmem : sent ∈ c.queue := by rw [hq]; exact List.mem_cons_self
    obtain ⟨hp_send, thr, tx', tk_s, hls, htx'_ch⟩ :=
      r.channel_queue_origin p_rv (Nat.le_of_lt hprv) .result _ c hc sent hmem
    have hgt : p_ch < sent.position := by
      by_contra hle
      have hbelow := r.endpointsBelow sent.position (by omega) .result .sender ⟨tx'.endpoint⟩ _ htx'_ch
      have hmono := r.heap_next_le (show sent.position ≤ p_ch by omega) (by omega) .channel
      change (r.cells p_ch).heap.next .channel < _ at hbelow; omega
    have hinv_s := r.resultChannel_inv (by omega) hl₁ sent.position (by omega) (by omega)
    have htx_eq : tx'.endpoint = tx.endpoint := hinv_s.1 ⟨tx'.endpoint⟩ htx'_ch
    have htx_eq' : tx' = tx := by cases tx'; cases tx; simp at htx_eq; subst htx_eq; rfl
    subst htx_eq'
    exact ⟨sent.position, hgt, hp_send, thr, tk_s, hls⟩

/-- When `.recv .task queue` returns `.Ok task` at `p_trecv`, there is an earlier `p_tsend < p_trecv` where some
activation executed `.send .task (th, task)` returning `.Ok ()`. -/
theorem PoolCellTrace.taskChannel_origin {A : ABI} (r : PoolCellTrace A)
    {p_trecv : Nat} (hp : p_trecv < r.log.length)
    {thr : Activation r.p} {queue task tk}
    (hl : r.log[p_trecv] = ⟨thr, .returnSite ⟨.recv .task, queue, .Ok task, tk⟩⟩) :
    ∃ (p_tsend : Nat) (_ : p_tsend < p_trecv) (act : Activation r.p) (th : std.sync.mpsc.Sender parse.checkers.Task) (tk_s : Nat),
      r.log[p_tsend]'(by omega) = ⟨act, .returnSite ⟨.send .task, (th, task), .Ok (), tk_s⟩⟩ := by
  have hstep := r.step p_trecv hp
  rw [hl] at hstep
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hstep
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
  obtain ⟨tls, -, got, h', hrecv, hmatch, -⟩ := heff
  obtain ⟨ch, c, out, -, hc, hcrecv, -⟩ := WorkerHeap.receive_cells hrecv
  cases got with
  | none => cases hmatch
  | some sent =>
    obtain ⟨rfl, -⟩ := hmatch
    dsimp only [workerCells, WorkerHeap.fifo, WorkerHeap.endpoint, WorkerCell.Value] at ch c out hc hcrecv
    obtain ⟨-, rest, hq, -⟩ := Channel.receive_message.mp hcrecv
    have hmem : sent ∈ c.queue := by rw [hq]; exact List.mem_cons_self
    obtain ⟨hp_send, act, th, tk_s, hls, -⟩ :=
      r.channel_queue_origin p_trecv (Nat.le_of_lt hp) .task ch c hc sent hmem
    exact ⟨sent.position, hp_send, act, th, tk_s, hls⟩


variable {b : BuildIdentity} {H : Host sessionABI}

/-- No `.mutexLock .handle` or `.mutexUnlock .handle` occurs in a session run. -/
theorem Run.noHandleMutexLock (r : Run b H) {j : Nat} (hj : j < r.log.length)
    {act : Activation r.p} {rep : ReplyAt Generated.signature}
    (hl : r.log[j] = ⟨act, .returnSite rep⟩) :
    rep.site ≠ .mutexLock .handle ∧ rep.site ≠ .mutexUnlock .handle :=
  have h := r.returnSite_readsWithin sessionEntry_noHandleOrResultClone threadEntry_noHandleOrResultClone
    siteEntry_noHandleOrResultClone stagedDropEntry_noHandleOrResultClone hj hl
  ⟨h.1, h.2.1⟩

/-- No `.senderClone .result` occurs in a session run. -/
theorem Run.noResultSenderClone (r : Run b H) {j : Nat} (hj : j < r.log.length)
    {act : Activation r.p} {rep : ReplyAt Generated.signature}
    (hl : r.log[j] = ⟨act, .returnSite rep⟩) : rep.site ≠ .senderClone .result :=
  (r.returnSite_readsWithin sessionEntry_noHandleOrResultClone threadEntry_noHandleOrResultClone
    siteEntry_noHandleOrResultClone stagedDropEntry_noHandleOrResultClone hj hl).2.2

/-- View a session `Run` on a well-behaved host as a `PoolCellTrace sessionABI`. -/
@[reducible] def Run.toPoolCellTrace (hH : WellBehavedHost H) (r : Run b H) : PoolCellTrace sessionABI where
  p := r.p
  atom := r.atom
  log := r.log
  cells j := (r.states j).cells
  step j hj := by
    have h := hH.refStep (r.step j hj).cells
    rwa [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at h
  startHeap := r.start.heap
  startMutexes := r.start.stdMutexes
  noHandleMutexLock := fun {_} hj {_ _} hl => r.noHandleMutexLock hj hl
  noResultSenderClone := fun {_} hj {_ _} hl => r.noResultSenderClone hj hl

/-- Any prefix of `cursorFor act xs` is `cursorFor act (xs.take n)` for some `n ≤ xs.length`. -/
theorem cursorFor_prefix_take {A : ABI} {p : Nat} (act : Activation p) :
    ∀ (xs : List (Label A p)) (pref : Cursor Generated.signature),
      pref <+: cursorFor act xs → ∃ n ≤ xs.length, cursorFor act (xs.take n) = pref
  | [], pref, hp => by
    obtain ⟨t, ht⟩ := hp
    cases pref with
    | nil => exact ⟨0, Nat.le_refl 0, rfl⟩
    | cons _ _ => simp [cursorFor] at ht
  | l :: ls, pref, hp => by
    unfold cursorFor at hp ⊢
    rw [List.filterMap_cons] at hp
    cases hdl : directReply act l with
    | none =>
      rw [hdl] at hp
      obtain ⟨n, hlen, hEq⟩ := cursorFor_prefix_take act ls pref hp
      exact ⟨n + 1, Nat.succ_le_succ hlen, by simpa [List.take_succ_cons, hdl, cursorFor] using hEq⟩
    | some r =>
      rw [hdl] at hp
      cases pref with
      | nil => exact ⟨0, Nat.zero_le _, rfl⟩
      | cons r' pref' =>
        obtain ⟨t, ht⟩ := hp
        simp only [List.cons_append, List.cons.injEq] at ht
        obtain ⟨rfl, htail⟩ := ht
        obtain ⟨n, hlen, hEq⟩ := cursorFor_prefix_take act ls pref' ⟨t, htail⟩
        exact ⟨n + 1, Nat.succ_le_succ hlen, by simpa [List.take_succ_cons, hdl, cursorFor] using hEq⟩

end HostInvariants

end Leap.EndStatement
