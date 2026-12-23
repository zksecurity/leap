module

public import KernelModel.StdTypes
public import LeapRefinement.Host.PagesPred
public import LeapRefinement.Host.Transfer.Exclusive
public import LeapRefinement.Statement.PureHost
import all Init.Internal.Order.Basic

/-!
# Coarse site relation (`A_coarse`, `R_coarse`) and proof combinators for `DerivePagesRel`

Defines the coarse site precondition `A_coarse P` and postcondition `R_coarse P` on
`pureSignature` (`PureSite`), proves monotonicity in `P`, and provides the structural
combinators used by `DerivePagesRel` to construct kernel-checked `Body.RelOK` and `ResultOK`
proof terms without tactic search.
-/

@[expose] public section

namespace Leap.Host.PagesRel

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.Generated Leap.Host.Transfer Leap.Statement

/-! ### 1. Coarse site precondition `A_coarse` and postcondition `R_coarse` -/

/-- Value predicate for each `PureArcKind` payload (all are `Map`, `Base`, or `FlatMap`). -/
def PureArcValOK (P : PagesPred) : (k : PureArcKind) → k.Val → Prop
  | .levelInterner, m => MapOK P m
  | .levelBase, b => BaseOK P b
  | .nameBase, b => BaseOK P b
  | .nameKeyBase, b => BaseOK P b
  | .declMap, m => MapOK P m
  | .nameMap, m => MapOK P m
  | .packedBase, b => BaseOK P b
  | .pairBase, b => BaseOK P b
  | .levelArgsBase, b => BaseOK P b
  | .wideMasksBase, b => BaseOK P b
  | .natsBase, b => BaseOK P b
  | .strsBase, b => BaseOK P b
  | .byteArraysBase, b => BaseOK P b
  | .hintMap, m => MapOK P m
  | .flatLevel, f => FlatMapOK P f
  | .flatDecl, f => FlatMapOK P f
  | .flatName, f => FlatMapOK P f
  | .flatU32, f => FlatMapOK P f
  | .flatNameKey, f => FlatMapOK P f
  | .flatNativeModule, f => FlatMapOK P f
  | .flatArtifact, f => FlatMapOK P f
  | .flatCopies, f => FlatMapOK P f

theorem PureArcValOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) :
    ∀ {k : PureArcKind} {x : k.Val}, PureArcValOK P k x → PureArcValOK Q k x
  | .levelInterner, _, hx => MapOK.mono h hx
  | .levelBase, _, hx => BaseOK.mono h hx
  | .nameBase, _, hx => BaseOK.mono h hx
  | .nameKeyBase, _, hx => BaseOK.mono h hx
  | .declMap, _, hx => MapOK.mono h hx
  | .nameMap, _, hx => MapOK.mono h hx
  | .packedBase, _, hx => BaseOK.mono h hx
  | .pairBase, _, hx => BaseOK.mono h hx
  | .levelArgsBase, _, hx => BaseOK.mono h hx
  | .wideMasksBase, _, hx => BaseOK.mono h hx
  | .natsBase, _, hx => BaseOK.mono h hx
  | .strsBase, _, hx => BaseOK.mono h hx
  | .byteArraysBase, _, hx => BaseOK.mono h hx
  | .hintMap, _, hx => MapOK.mono h hx
  | .flatLevel, _, hx => FlatMapOK.mono h hx
  | .flatDecl, _, hx => FlatMapOK.mono h hx
  | .flatName, _, hx => FlatMapOK.mono h hx
  | .flatU32, _, hx => FlatMapOK.mono h hx
  | .flatNameKey, _, hx => FlatMapOK.mono h hx
  | .flatNativeModule, _, hx => FlatMapOK.mono h hx
  | .flatArtifact, _, hx => FlatMapOK.mono h hx
  | .flatCopies, _, hx => FlatMapOK.mono h hx

/-- Value predicate for each `CatchKind.OkVal` (error details and `nbe.Store` components). -/
def CatchOkValOK (P : PagesPred) : (k : CatchKind) → k.OkVal → Prop
  | .workerCursor, x =>
      CoreResultOK (fun _ => True) (ProdSndOK (ErrorAstOK (ErrorDetailsOK P))) x.1 ∧
      StoreOK P x.2.1
  | .workerShared, x =>
      CoreResultOK (fun _ => True) (ProdSndOK (ErrorAstOK (ErrorDetailsOK P))) x.1 ∧
      StoreOK P x.2.1
  | .recheck, x =>
      OptionOK (ProdSndOK (ErrorAstOK (ErrorDetailsOK P))) x.1 ∧
      StoreOK P x.2

theorem CatchOkValOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) :
    ∀ {k : CatchKind} {x : k.OkVal}, CatchOkValOK P k x → CatchOkValOK Q k x
  | .workerCursor, x, hx =>
      ⟨match x.1, hx.1 with
       | .Ok _, _ => trivial
       | .Err _, he => ErrorAstOK.mono (fun _ => ErrorDetailsOK.mono h) he,
       StoreOK.mono h hx.2⟩
  | .workerShared, x, hx =>
      ⟨match x.1, hx.1 with
       | .Ok _, _ => trivial
       | .Err _, he => ErrorAstOK.mono (fun _ => ErrorDetailsOK.mono h) he,
       StoreOK.mono h hx.2⟩
  | .recheck, _, hx =>
      ⟨OptionOK.mono (fun _ => ErrorAstOK.mono (fun _ => ErrorDetailsOK.mono h)) hx.1,
       StoreOK.mono h hx.2⟩

/-- Coarse site argument precondition under `P : PagesPred`. -/
def A_coarse (P : PagesPred) : (k : PureSite) → PureSite.Arg k → Prop
  | .checkersRun, (_, w) => WorkOK P w
  | .catchWorker .workerCursor, (s, _, _) => WorkerStateOK P s
  | .catchWorker .workerShared, (s, _, _) => WorkerStateOK P s
  | .catchWorker .recheck, (s, _, _) => RecheckStateOK P s
  | .arcGetMut k, a => PureArcValOK P k a
  | .pagesGet _, (p, _) => P p
  | .pagesTrim _, (p, _) => P p
  | .pagesShare _, p => P p
  | .pagesRenewed _, p => P p
  | .pagesBytes _, p => P p
  | .pagesIsShared _, p => P p
  | _, _ => True

/-- Coarse site reply postcondition under `P : PagesPred`. Covariant in `P` because `ArcReplyOK`
does not depend on `P`. -/
def R_coarse (P : PagesPred) : (k : PureSite) → PureSite.Arg k → PureSite.Reply k → Prop
  | .handleWait, _, r => CoreResultOK (WorkerValueOK P) (fun _ => True) r
  | .catchWorker ck, _, r => CoreResultOK (CatchOkValOK P ck) (fun _ => True) r.1
  | .arcGetMut _, a, r => ArcReplyOK a r
  | .pagesNew _, _, p => P p
  | .pagesTrim _, _, p => P p
  | .pagesShare _, _, p => P p
  | .pagesRenewed _, _, p => P p
  | _, _, _ => True

theorem CoreResultOK.mono {α ε : Type} {Q₁ Q₁' : α → Prop} {Q₂ Q₂' : ε → Prop}
    (h₁ : ∀ x, Q₁ x → Q₁' x) (h₂ : ∀ e, Q₂ e → Q₂' e) :
    ∀ {r : core.result.Result α ε}, CoreResultOK Q₁ Q₂ r → CoreResultOK Q₁' Q₂' r
  | .Ok a, ha => h₁ a ha
  | .Err e, he => h₂ e he

theorem R_coarse.mono {P Q : PagesPred} (h : PagesPred.Le P Q)
    (k : PureSite) (a : PureSite.Arg k) (v : PureSite.Reply k)
    (hr : R_coarse P k a v) : R_coarse Q k a v := by
  cases k with
  | handleWait => exact CoreResultOK.mono (fun _ => WorkerValueOK.mono h) (fun _ _ => trivial) hr
  | catchWorker ck => exact CoreResultOK.mono (fun _ => CatchOkValOK.mono h) (fun _ _ => trivial) hr
  | arcGetMut _ => exact hr
  | pagesNew _ | pagesTrim _ | pagesShare _ | pagesRenewed _ => exact h v hr
  | _ => trivial

theorem R_coarse.handleWait_prodOK (P : PagesPred) (a : PureSite.Arg .handleWait)
    (v : PureSite.Reply .handleWait) (h : R_coarse P .handleWait a v) :
    CoreResultOK
      (ProdOK (CoreResultOK (fun _ => True) (ProdSndOK (ErrorAstOK (ErrorDetailsOK P))))
        (ProdFstOK (StoreOK P)))
      (fun _ => True) v :=
  h

theorem R_coarse.catchWorker_workerCursor_prodOK (P : PagesPred)
    (a : PureSite.Arg (.catchWorker .workerCursor))
    (v : PureSite.Reply (.catchWorker .workerCursor))
    (h : R_coarse P (.catchWorker .workerCursor) a v) :
    ProdFstOK (CoreResultOK
      (ProdOK (CoreResultOK (fun _ => True) (ProdSndOK (ErrorAstOK (ErrorDetailsOK P))))
        (ProdFstOK (StoreOK P)))
      (fun _ => True)) v :=
  h

theorem R_coarse.catchWorker_workerShared_prodOK (P : PagesPred)
    (a : PureSite.Arg (.catchWorker .workerShared))
    (v : PureSite.Reply (.catchWorker .workerShared))
    (h : R_coarse P (.catchWorker .workerShared) a v) :
    ProdFstOK (CoreResultOK
      (ProdOK (CoreResultOK (fun _ => True) (ProdSndOK (ErrorAstOK (ErrorDetailsOK P))))
        (ProdFstOK (StoreOK P)))
      (fun _ => True)) v :=
  h

theorem R_coarse.catchWorker_recheck_prodOK (P : PagesPred)
    (a : PureSite.Arg (.catchWorker .recheck))
    (v : PureSite.Reply (.catchWorker .recheck))
    (h : R_coarse P (.catchWorker .recheck) a v) :
    ProdFstOK (CoreResultOK
      (ProdOK (OptionOK (ProdSndOK (ErrorAstOK (ErrorDetailsOK P)))) (StoreOK P))
      (fun _ => True)) v :=
  h

/-- Sites whose coarse precondition `A_coarse P` is unconditionally `True`. -/
def trivialArgSite : PureSite → Bool
  | .checkersRun | .catchWorker _ | .arcGetMut _
  | .pagesGet _ | .pagesTrim _ | .pagesShare _ | .pagesRenewed _
  | .pagesBytes _ | .pagesIsShared _ => false
  | _ => true

theorem trivialArgSite_A_coarse (P : PagesPred) (k : PureSite) (a : PureSite.Arg k)
    (ht : trivialArgSite k = true) : A_coarse P k a := by
  cases k <;> simp [trivialArgSite, A_coarse] at ht ⊢

/-! ### 2. `Body.RelOK` O(1) skip via `ReadsWithin` -/

theorem Body.ReachesWith.toReaches {σ : Signature} {α : Type}
    {R : ∀ k : σ.Site, σ.Arg k → σ.Reply k → Prop} {b : Body σ α} {f : b.Frame}
    (h : Body.ReachesWith R b f) : b.Reaches f := by
  induction h with
  | entry => exact .entry
  | reduce _ hn ih => exact .reduce ih hn
  | read _ hn _ ih => exact .read _ ih hn

/-- Any body whose reads all satisfy `trivialArgSite` and whose return predicate is `True`
satisfies `Body.RelOK (A_coarse P) (R_coarse P) (fun _ => True)` directly from `ReadsWithin`. -/
theorem Body.RelOK.of_readsWithin {α : Type} {b : Body pureSignature α} (P : PagesPred)
    (hrw : b.ReadsWithin (fun s => trivialArgSite s = true)) :
    Body.RelOK (A_coarse P) (R_coarse P) (fun _ => True) b :=
  ⟨fun f k a res hr hn =>
    trivialArgSite_A_coarse P k a (hrw f k a res (Body.ReachesWith.toReaches hr) hn),
   fun _ _ _ _ => trivial⟩

/-! ### 3. `ResultOK` combinators for pure `Funs.lean` proofs -/

theorem ResultOK.trivial.{u} {α : Type u} (r : Result α) : ResultOK (fun _ => True) r :=
  fun _ _ => True.intro

theorem ResultOK.weaken.{u} {α : Type u} {Q₁ Q₂ : α → Prop} {r : Result α}
    (hw : ∀ x, Q₁ x → Q₂ x) (hr : ResultOK Q₁ r) : ResultOK Q₂ r :=
  fun v hv => hw v (hr v hv)

theorem ResultOK.ok_intro.{u} {α : Type u} {Q : α → Prop} {x : α} (hx : Q x) :
    ResultOK Q (Result.ok x) := by
  intro v hv
  cases Result.ok_injective hv
  exact hx

theorem ResultOK.fail_intro.{u} {α : Type u} (Q : α → Prop) (e : Aeneas.Std.Error) :
    ResultOK Q (Result.fail e) := by
  intro v hv
  simp at hv

theorem ResultOK.lift_intro.{u} {α : Type u} {Q : α → Prop} {x : α} (hx : Q x) :
    ResultOK Q (lift x) := by
  intro v hv
  cases Result.ok_injective hv
  exact hx

theorem ResultOK.aeneas_bind_intro.{u, v} {α : Type u} {β : Type v} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {mx : Result α} {f : α → Result β}
    (hmx : ResultOK Q₁ mx) (hf : ∀ x, Q₁ x → ResultOK Q₂ (f x)) :
    ResultOK Q₂ (Aeneas.Std.bind mx f) := by
  intro w hw
  cases mx using Result.cases with
  | ret a => exact hf a (hmx a rfl) w (by simpa using hw)
  | vis i k => exact (vis_not_ok ((bind_vis i k f).symm.trans hw)).elim
  | div => exact (div_not_ok ((bind_div f).symm.trans hw)).elim

theorem ResultOK.bind_intro.{u} {α β : Type u} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {mx : Result α} {f : α → Result β}
    (hmx : ResultOK Q₁ mx) (hf : ∀ x, Q₁ x → ResultOK Q₂ (f x)) :
    ResultOK Q₂ (Bind.bind mx f) :=
  ResultOK.aeneas_bind_intro hmx hf

theorem ResultOK.dite_intro.{u} {α : Type u} {p : Prop} [Decidable p]
    {t : p → Result α} {e : ¬ p → Result α} {Q : α → Prop}
    (ht : ∀ hp, ResultOK Q (t hp)) (he : ∀ hnp, ResultOK Q (e hnp)) :
    ResultOK Q (dite p t e) := by
  by_cases hp : p
  · rw [dite_eq_left hp]; exact ht hp
  · rw [dite_eq_right hp]; exact he hp

theorem ResultOK.ite_intro.{u} {α : Type u} {p : Prop} [Decidable p]
    {t e : Result α} {Q : α → Prop}
    (ht : p → ResultOK Q t) (he : ¬ p → ResultOK Q e) :
    ResultOK Q (ite p t e) := by
  by_cases hp : p
  · rw [ite_eq_left hp]; exact ht hp
  · rw [ite_eq_right hp]; exact he hp

unseal Result in
/-- Admissibility of `ResultOK Q` in the flat `Result` CCPO for `partial_fixpoint` induction. -/
theorem admissible_ResultOK.{u} {α : Type u} (Q : α → Prop) :
    Lean.Order.admissible (fun r : Result α => ResultOK Q r) := by
  unfold ResultOK
  apply Lean.Order.admissible_pi
  intro v c hc h hs
  exact h _ (Data.Coinductive.ITree.csup_ret_mem hc hs) rfl

/-- Admissibility of `FunOK Q₁ Q₂` in the pointwise function CCPO for curried `Lean.Order.fix`. -/
theorem admissible_FunOK.{u, v} {α : Type u} {β : Type v} [Lean.Order.CCPO β]
    (Q₁ : α → Prop) (Q₂ : β → Prop)
    (h₂ : Lean.Order.admissible Q₂) :
    Lean.Order.admissible (FunOK Q₁ Q₂) := by
  unfold FunOK
  apply Lean.Order.admissible_pi
  intro x
  apply Lean.Order.admissible_pi
  intro _
  exact Lean.Order.admissible_apply (fun (_ : α) => Q₂) x h₂

/-! ### 4. Container and stdlib combinators -/

/-- Iterator-adapter predicates for standard Aeneas and `KernelModel` iterator types. -/
def IterMapOK {I F : Type} (QI : I → Prop) (QF : F → Prop)
    (m : core.iter.adapters.map.Map I F) : Prop :=
  QI m.iter ∧ QF m.f

def IterFilterOK {I P : Type} (QI : I → Prop) (QP : P → Prop)
    (m : _root_.core.iter.adapters.filter.Filter I P) : Prop :=
  QI m.1 ∧ QP m.2

def IterTakeWhileOK {I P : Type} (QI : I → Prop) (QP : P → Prop)
    (m : _root_.core.iter.adapters.take_while.TakeWhile I P) : Prop :=
  QI m.1 ∧ QP m.3

def IterChainOK {A B : Type} (QA : A → Prop) (QB : B → Prop)
    (m : _root_.core.iter.adapters.chain.Chain A B) : Prop :=
  OptionOK QA m.first ∧ QB m.second

def IterZipOK {A B : Type} (QA : A → Prop) (QB : B → Prop)
    (m : core.iter.adapters.zip.Zip A B) : Prop :=
  QA m.fst ∧ QB m.snd

def IterEnumerateOK {I : Type} (QI : I → Prop)
    (m : core.iter.adapters.enumerate.Enumerate I) : Prop :=
  QI m.iter

def IterTakeOK {I : Type} (QI : I → Prop)
    (m : core.iter.adapters.take.Take I) : Prop :=
  QI m.iter

def IterRevOK {I : Type} (QI : I → Prop)
    (m : core.iter.adapters.rev.Rev I) : Prop :=
  QI m.iter

def SliceIterOK {T : Type} (Q : T → Prop)
    (m : core.slice.iter.Iter T) : Prop :=
  SliceOK Q m.slice

/-- Branch-matched relational invariant for `Arc::get_mut` return values `(o, back)`:
when `o = none`, `back none` satisfies `Q`; when `o = some x`, `x` satisfies `Q` and
`back (some y)` preserves `Q`. -/
def ArcGetMutRetOK {α : Type} (Q : α → Prop)
    (r : Option α × (Option α → alloc.sync.Arc α)) : Prop :=
  (r.1 = none → Q (r.2 none)) ∧
  (∀ x, r.1 = some x → Q x ∧ ∀ y, Q y → Q (r.2 (some y)))

theorem ArcReplyOK.ret_ok {α : Type} {Q : α → Prop} {a : alloc.sync.Arc α}
    {r : Option α × (Option α → alloc.sync.Arc α)}
    (ha : Q a) (hrep : ArcReplyOK a r) : ArcGetMutRetOK Q r :=
  ⟨fun hn => by rw [hrep.2 hn]; exact ha,
   fun x hx => ⟨by rw [(hrep.1 x hx).1]; exact ha,
                fun y hy => by rw [(hrep.1 x hx).2 y]; exact hy⟩⟩

theorem VecOK.new_ok {α : Type} (Q : α → Prop) : VecOK Q (alloc.vec.Vec.new α) := by
  intro x hx; cases hx

theorem VecOK.with_capacity_ok {α : Type} (Q : α → Prop) (n : Usize) :
    VecOK Q (alloc.vec.Vec.with_capacity α n) := by
  intro x hx
  cases hx

theorem VecOK.clear_ok {α : Type} (Q : α → Prop) (A : Type) (v : alloc.vec.Vec α) :
    ResultOK (VecOK Q) (alloc.vec.Vec.clear A v) := by
  intro w hw
  unfold alloc.vec.Vec.clear at hw
  cases Result.ok_injective hw
  exact VecOK.new_ok Q

theorem VecOK.val_ok {α : Type} {Q : α → Prop} {v : alloc.vec.Vec α} (hv : VecOK Q v) :
    ListOK Q v.val := hv

theorem VecOK.slice_ok {α : Type} {Q : α → Prop} {v : alloc.vec.Vec α} (hv : VecOK Q v) :
    SliceOK Q v.slice := hv

theorem SliceOK.val_ok {α : Type} {Q : α → Prop} {s : Slice α} (hs : SliceOK Q s) :
    ListOK Q s.val := hs

theorem ListOK.nil_ok {α : Type} (Q : α → Prop) : ListOK Q [] := by
  intro _ h; cases h

theorem ListOK.cons_ok {α : Type} {Q : α → Prop} {x : α} {xs : List α}
    (hx : Q x) (hxs : ListOK Q xs) : ListOK Q (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hmem
  · exact hx
  · exact hxs y hmem

theorem ListOK.head_of_cons {α : Type} {Q : α → Prop} {x : α} {xs : List α}
    (h : ListOK Q (x :: xs)) : Q x :=
  h x List.mem_cons_self

theorem ListOK.tail_of_cons {α : Type} {Q : α → Prop} {x : α} {xs : List α}
    (h : ListOK Q (x :: xs)) : ListOK Q xs :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem ListOK.getLast?_ok {α : Type} {Q : α → Prop} {xs : List α} (h : ListOK Q xs) :
    OptionOK Q xs.getLast? := by
  cases hg : xs.getLast? with
  | none => trivial
  | some x => exact h x (List.mem_of_getLast? hg)

theorem SliceOK.last_ok {α : Type} {Q : α → Prop} {s : Slice α} (hs : SliceOK Q s) :
    ResultOK (OptionOK Q) (core.slice.Slice.last s) := by
  intro r hr
  unfold core.slice.Slice.last at hr
  cases Result.ok_injective hr
  exact ListOK.getLast?_ok hs

theorem VecOK.append_ok {α : Type} {Q : α → Prop} {A : Type} {v1 v2 : alloc.vec.Vec α}
    (h1 : VecOK Q v1) (h2 : VecOK Q v2) :
    ResultOK (ProdOK (VecOK Q) (VecOK Q)) (alloc.vec.Vec.append A v1 v2) := by
  intro r hr
  unfold alloc.vec.Vec.append at hr
  split at hr
  · cases Result.ok_injective hr
    refine ⟨?_, VecOK.new_ok Q⟩
    intro x hx
    simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, List.mem_append] at hx
    rcases hx with hin | hin
    · exact h1 x hin
    · exact h2 x hin
  · exact absurd hr.symm (by simp)

private theorem list_mem_of_mem_set {α : Type} :
    ∀ {xs : List α} {i : Nat} {y z : α}, z ∈ xs.set i y → z ∈ xs ∨ z = y
  | [], _, _, _, hz => by simp at hz
  | _ :: _, 0, _, _, hz => by
    simp only [List.set, List.mem_cons] at hz
    rcases hz with rfl | h
    · exact .inr rfl
    · exact .inl (List.mem_cons_of_mem _ h)
  | x :: xs, i + 1, y, z, hz => by
    simp only [List.set, List.mem_cons] at hz
    rcases hz with rfl | h
    · exact .inl List.mem_cons_self
    · rcases list_mem_of_mem_set h with hin | rfl
      · exact .inl (List.mem_cons_of_mem _ hin)
      · exact .inr rfl

theorem VecOK.push_ok {α : Type} {Q : α → Prop} {v : alloc.vec.Vec α} {x : α}
    (hv : VecOK Q v) (hx : Q x) : ResultOK (VecOK Q) (alloc.vec.Vec.push v x) := by
  intro w hw
  unfold alloc.vec.Vec.push at hw
  dsimp only at hw
  split at hw
  · cases Result.ok_injective hw
    intro y hy
    simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hy
    rcases hy with hin | rfl
    · exact hv y hin
    · exact hx
  · exact absurd hw.symm (by simp)

theorem VecOK.pop_ok {α : Type} {Q : α → Prop} {v : alloc.vec.Vec α}
    (hv : VecOK Q v) :
    ResultOK (ProdOK (OptionOK Q) (VecOK Q)) (alloc.vec.Vec.pop alloc.alloc.Global v) := by
  intro r hr
  unfold alloc.vec.Vec.pop at hr
  cases Result.ok_injective hr
  refine ⟨?_, ?_⟩
  · cases hlast : v.val.getLast? with
    | none => trivial
    | some x => exact hv x (List.mem_of_getLast? hlast)
  · intro x hx
    simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val] at hx
    exact hv x (List.mem_of_mem_take hx)

theorem VecOK.index_usize_ok {α : Type} {Q : α → Prop} {v : alloc.vec.Vec α} {i : Usize}
    (hv : VecOK Q v) : ResultOK Q (alloc.vec.Vec.index_usize v i) := by
  intro x hx
  unfold alloc.vec.Vec.index_usize at hx
  cases hg : v[i.val]? with
  | none =>
    simp only [hg] at hx
    exact absurd hx.symm (by simp)
  | some w =>
    simp only [hg] at hx
    cases Result.ok_injective hx
    exact hv x (List.mem_of_getElem? hg)

theorem VecOK.index_mut_usize_ok {α : Type} {Q : α → Prop} {v : alloc.vec.Vec α} {i : Usize}
    (hv : VecOK Q v) :
    ResultOK (ProdOK Q (FunOK Q (VecOK Q))) (alloc.vec.Vec.index_mut_usize v i) := by
  intro r hr
  unfold alloc.vec.Vec.index_mut_usize at hr
  obtain ⟨x', hx', hr⟩ := bind_eq_ok hr
  cases Result.ok_injective hr
  refine ⟨VecOK.index_usize_ok hv x' hx', fun y hy z hz => ?_⟩
  simp only [alloc.vec.Vec.set, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val] at hz
  rcases list_mem_of_mem_set hz with hin | rfl
  · exact hv z hin
  · exact hy

theorem VecOK.deref_ok {α : Type} {Q : α → Prop} {v : alloc.vec.Vec α}
    (hv : VecOK Q v) : SliceOK Q (alloc.vec.Vec.deref v) := by
  intro x hx
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hx
  exact hv x hx

theorem VecOK.deref_mut_ok {α : Type} {Q : α → Prop} {v : alloc.vec.Vec α}
    (hv : VecOK Q v) :
    ProdOK (SliceOK Q) (FunOK (SliceOK Q) (VecOK Q)) (alloc.vec.Vec.deref_mut v) := by
  unfold alloc.vec.Vec.deref_mut
  exact ⟨fun x hx => hv x hx, fun s hs x hx => hs x hx⟩

theorem SliceOK.index_usize_ok {α : Type} {Q : α → Prop} {s : Slice α} {i : Usize}
    (hs : SliceOK Q s) : ResultOK Q (Slice.index_usize s i) := by
  intro x hx
  unfold Slice.index_usize at hx
  cases hg : s[i]? with
  | none =>
    simp only [hg] at hx
    exact absurd hx.symm (by simp)
  | some w =>
    simp only [hg] at hx
    cases Result.ok_injective hx
    exact hs x (List.mem_of_getElem? hg)

theorem SliceOK.index_mut_usize_ok {α : Type} {Q : α → Prop} {s : Slice α} {i : Usize}
    (hs : SliceOK Q s) :
    ResultOK (ProdOK Q (FunOK Q (SliceOK Q))) (Slice.index_mut_usize s i) := by
  intro r hr
  unfold Slice.index_mut_usize at hr
  obtain ⟨x', hx', hr⟩ := bind_eq_ok hr
  cases Result.ok_injective hr
  refine ⟨SliceOK.index_usize_ok hs x' hx', fun y hy z hz => ?_⟩
  simp only [Slice.set, Slice.setAtNat, Slice.from_val] at hz
  rcases list_mem_of_mem_set hz with hin | rfl
  · exact hs z hin
  · exact hy

theorem OptionOK.as_ref_ok {α : Type} {Q : α → Prop} {o : Option α} (ho : OptionOK Q o) :
    ResultOK (OptionOK Q) (core.option.Option.as_ref o) := by
  intro v hv
  cases o with
  | none =>
    simp only [core.option.Option.as_ref] at hv
    cases Result.ok_injective hv; trivial
  | some x =>
    simp only [core.option.Option.as_ref] at hv
    cases Result.ok_injective hv; exact ho

theorem OptionOK.as_mut_ok {α : Type} {Q : α → Prop} {o : Option α} (ho : OptionOK Q o) :
    ResultOK (ProdOK (OptionOK Q) (FunOK (OptionOK Q) (OptionOK Q))) (core.option.Option.as_mut o) := by
  intro r hr
  cases o with
  | none =>
    simp only [core.option.Option.as_mut] at hr
    cases Result.ok_injective hr
    exact ⟨trivial, fun _ _ => trivial⟩
  | some x =>
    simp only [core.option.Option.as_mut] at hr
    cases Result.ok_injective hr
    refine ⟨ho, fun o' ho' => ?_⟩
    cases o' with
    | none => exact ho
    | some y => exact ho'

theorem OptionOK.unwrap_ok {α : Type} {Q : α → Prop} {o : Option α} (ho : OptionOK Q o) :
    ResultOK Q (core.option.Option.unwrap o) := by
  intro v hv
  cases o with
  | none => simp [core.option.Option.unwrap] at hv
  | some x =>
    simp only [core.option.Option.unwrap] at hv
    cases Result.ok_injective hv; exact ho

theorem OptionOK.take_ok {α : Type} {Q : α → Prop} {o : Option α} (ho : OptionOK Q o) :
    ProdOK (OptionOK Q) (OptionOK Q) (core.option.Option.take o) := by
  cases o with
  | none => exact ⟨trivial, trivial⟩
  | some x => exact ⟨ho, trivial⟩

theorem ResultOK.bind_unwrapMut0T0 {α β : Type} {Q : β → Prop}
    {o : Option α} {f : (α × (α → Option α)) → Result β}
    (h : ∀ x, o = some x → ResultOK Q (f (x, some))) :
    ResultOK Q (Bind.bind (core.option.Option.unwrapMut0T0 o) f) := by
  intro v hv
  obtain ⟨a, ha, hb⟩ := bind_eq_ok hv
  cases o with
  | none => simp [core.option.Option.unwrapMut0T0] at ha
  | some x =>
    simp only [core.option.Option.unwrapMut0T0] at ha
    cases Result.ok_injective ha
    exact h x rfl v hb

theorem ResultOK.aeneas_bind_unwrapMut0T0 {α β : Type} {Q : β → Prop}
    {o : Option α} {f : (α × (α → Option α)) → Result β}
    (h : ∀ x, o = some x → ResultOK Q (f (x, some))) :
    ResultOK Q (Aeneas.Std.bind (core.option.Option.unwrapMut0T0 o) f) :=
  ResultOK.bind_unwrapMut0T0 h

theorem ResultOK.bind_expect0Mut1T0 {α β : Type} {Q : β → Prop}
    {o : Option α} {msg : Str} {f : (α × (α → Option α)) → Result β}
    (h : ∀ x, o = some x → ResultOK Q (f (x, some))) :
    ResultOK Q (Bind.bind (core.option.Option.expect0Mut1T0 o msg) f) := by
  unfold core.option.Option.expect0Mut1T0
  exact ResultOK.bind_unwrapMut0T0 h

theorem ResultOK.aeneas_bind_expect0Mut1T0 {α β : Type} {Q : β → Prop}
    {o : Option α} {msg : Str} {f : (α × (α → Option α)) → Result β}
    (h : ∀ x, o = some x → ResultOK Q (f (x, some))) :
    ResultOK Q (Aeneas.Std.bind (core.option.Option.expect0Mut1T0 o msg) f) :=
  ResultOK.bind_expect0Mut1T0 h

theorem ResultOK.sum_casesOn.{u, v, w} {α : Type u} {β : Type v} {γ : Type w}
    {Q₁ : α → Prop} {Q₂ : β → Prop} {Q : γ → Prop}
    {x : α ⊕ β} {f : α → Result γ} {g : β → Result γ}
    (hx : SumOK Q₁ Q₂ x)
    (hf : ∀ a, Q₁ a → ResultOK Q (f a))
    (hg : ∀ b, Q₂ b → ResultOK Q (g b)) :
    ResultOK Q (Sum.casesOn (motive := fun _ => Result γ) x f g) := by
  cases x with
  | inl a => exact hf a hx
  | inr b => exact hg b hx

theorem Body.RelOK.sum_casesOn {σ : Signature} {α β γ : Type}
    {A : ∀ k : σ.Site, σ.Arg k → Prop} {R : ∀ k : σ.Site, σ.Arg k → σ.Reply k → Prop}
    {Q₁ : α → Prop} {Q₂ : β → Prop} {Q : γ → Prop}
    {x : α ⊕ β} {f : α → Body σ γ} {g : β → Body σ γ}
    (hx : SumOK Q₁ Q₂ x)
    (hf : ∀ a, Q₁ a → Body.RelOK A R Q (f a))
    (hg : ∀ b, Q₂ b → Body.RelOK A R Q (g b)) :
    Body.RelOK A R Q (Sum.casesOn (motive := fun _ => Body σ γ) x f g) := by
  cases x with
  | inl a => exact hf a hx
  | inr b => exact hg b hx

theorem MBody.RelOK.sum_casesOn {σ : Signature} {I : Type} {In Out : I → Type} {α β γ : Type}
    {A : ∀ k : σ.Site, σ.Arg k → Prop} {R : ∀ k : σ.Site, σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ i : I, In i → Prop} {OutOK : ∀ i : I, Out i → Prop}
    {Q₁ : α → Prop} {Q₂ : β → Prop} {Q : γ → Prop}
    {x : α ⊕ β} {f : α → MBody σ I In Out γ} {g : β → MBody σ I In Out γ}
    (hx : SumOK Q₁ Q₂ x)
    (hf : ∀ a, Q₁ a → MBody.RelOK A R InOK OutOK Q (f a))
    (hg : ∀ b, Q₂ b → MBody.RelOK A R InOK OutOK Q (g b)) :
    MBody.RelOK A R InOK OutOK Q (Sum.casesOn (motive := fun _ => MBody σ I In Out γ) x f g) := by
  cases x with
  | inl a => exact hf a hx
  | inr b => exact hg b hx

theorem ResultOK.option_casesOn.{u, w} {α : Type u} {γ : Type w}
    {Q₁ : α → Prop} {Q : γ → Prop}
    {x : Option α} {fn : Result γ} {fs : α → Result γ}
    (hx : OptionOK Q₁ x)
    (hfn : ResultOK Q fn)
    (hfs : ∀ a, Q₁ a → ResultOK Q (fs a)) :
    ResultOK Q (Option.casesOn (motive := fun _ => Result γ) x fn fs) := by
  cases x with
  | none => exact hfn
  | some a => exact hfs a hx

theorem Body.RelOK.option_casesOn {σ : Signature} {α γ : Type}
    {A : ∀ k : σ.Site, σ.Arg k → Prop} {R : ∀ k : σ.Site, σ.Arg k → σ.Reply k → Prop}
    {Q₁ : α → Prop} {Q : γ → Prop}
    {x : Option α} {fn : Body σ γ} {fs : α → Body σ γ}
    (hx : OptionOK Q₁ x)
    (hfn : Body.RelOK A R Q fn)
    (hfs : ∀ a, Q₁ a → Body.RelOK A R Q (fs a)) :
    Body.RelOK A R Q (Option.casesOn (motive := fun _ => Body σ γ) x fn fs) := by
  cases x with
  | none => exact hfn
  | some a => exact hfs a hx

theorem MBody.RelOK.option_casesOn {σ : Signature} {I : Type} {In Out : I → Type} {α γ : Type}
    {A : ∀ k : σ.Site, σ.Arg k → Prop} {R : ∀ k : σ.Site, σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ i : I, In i → Prop} {OutOK : ∀ i : I, Out i → Prop}
    {Q₁ : α → Prop} {Q : γ → Prop}
    {x : Option α} {fn : MBody σ I In Out γ} {fs : α → MBody σ I In Out γ}
    (hx : OptionOK Q₁ x)
    (hfn : MBody.RelOK A R InOK OutOK Q fn)
    (hfs : ∀ a, Q₁ a → MBody.RelOK A R InOK OutOK Q (fs a)) :
    MBody.RelOK A R InOK OutOK Q (Option.casesOn (motive := fun _ => MBody σ I In Out γ) x fn fs) := by
  cases x with
  | none => exact hfn
  | some a => exact hfs a hx

theorem ResultOK.coreResult_casesOn.{u, v, w} {α : Type u} {ε : Type v} {γ : Type w}
    {Q₁ : α → Prop} {Q₂ : ε → Prop} {Q : γ → Prop}
    {x : core.result.Result α ε} {f : α → Result γ} {g : ε → Result γ}
    (hx : CoreResultOK Q₁ Q₂ x)
    (hf : ∀ a, Q₁ a → ResultOK Q (f a))
    (hg : ∀ e, Q₂ e → ResultOK Q (g e)) :
    ResultOK Q (core.result.Result.casesOn (motive := fun _ => Result γ) x f g) := by
  cases x with
  | Ok a => exact hf a hx
  | Err e => exact hg e hx

theorem Body.RelOK.coreResult_casesOn {σ : Signature} {α ε γ : Type}
    {A : ∀ k : σ.Site, σ.Arg k → Prop} {R : ∀ k : σ.Site, σ.Arg k → σ.Reply k → Prop}
    {Q₁ : α → Prop} {Q₂ : ε → Prop} {Q : γ → Prop}
    {x : core.result.Result α ε} {f : α → Body σ γ} {g : ε → Body σ γ}
    (hx : CoreResultOK Q₁ Q₂ x)
    (hf : ∀ a, Q₁ a → Body.RelOK A R Q (f a))
    (hg : ∀ e, Q₂ e → Body.RelOK A R Q (g e)) :
    Body.RelOK A R Q (core.result.Result.casesOn (motive := fun _ => Body σ γ) x f g) := by
  cases x with
  | Ok a => exact hf a hx
  | Err e => exact hg e hx

theorem MBody.RelOK.coreResult_casesOn {σ : Signature} {I : Type} {In Out : I → Type} {α ε γ : Type}
    {A : ∀ k : σ.Site, σ.Arg k → Prop} {R : ∀ k : σ.Site, σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ i : I, In i → Prop} {OutOK : ∀ i : I, Out i → Prop}
    {Q₁ : α → Prop} {Q₂ : ε → Prop} {Q : γ → Prop}
    {x : core.result.Result α ε} {f : α → MBody σ I In Out γ} {g : ε → MBody σ I In Out γ}
    (hx : CoreResultOK Q₁ Q₂ x)
    (hf : ∀ a, Q₁ a → MBody.RelOK A R InOK OutOK Q (f a))
    (hg : ∀ e, Q₂ e → MBody.RelOK A R InOK OutOK Q (g e)) :
    MBody.RelOK A R InOK OutOK Q (core.result.Result.casesOn (motive := fun _ => MBody σ I In Out γ) x f g) := by
  cases x with
  | Ok a => exact hf a hx
  | Err e => exact hg e hx

theorem fin_eq_of_bounds {m k : Nat} (hk : k < m) {i : Fin m}
    (hlo : k ≤ i.val) (hhi : i.val < k + 1) : i = ⟨k, hk⟩ :=
  Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo)

end Leap.Host.PagesRel
