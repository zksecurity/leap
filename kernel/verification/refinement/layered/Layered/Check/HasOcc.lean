import Layered.Check.Uniform
import Layered.Check.EnvInsert

/-!
# Occurrences of a Block's Types

`inductive::has_occ` (`inductive.rs:58-83`) walks a term for a constant or projection owner among
`names`, or a literal whose support names meet them (ideas/inductive-admission.md §5). An accepted
walk that finds none certifies that the decoded term has no such occurrence.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- An occurrence of `names` in a term: a constant or projection owner in `names`, or a literal
whose support meets them. -/
inductive Occ (names : List U32) (natOcc strOcc : Prop) : RawTerm → Prop where
  | const {n : U32} {us : List U32} : n ∈ names → Occ names natOcc strOcc (.const n us)
  | projOwner {n i : U32} {s : RawTerm} : n ∈ names → Occ names natOcc strOcc (.proj n i s)
  | natLit {k : Nat} : natOcc → Occ names natOcc strOcc (.natLit k)
  | strLit {s : String} : strOcc → Occ names natOcc strOcc (.strLit s)
  | appF {f a : RawTerm} : Occ names natOcc strOcc f → Occ names natOcc strOcc (.app f a)
  | appA {f a : RawTerm} : Occ names natOcc strOcc a → Occ names natOcc strOcc (.app f a)
  | lamT {t b : RawTerm} : Occ names natOcc strOcc t → Occ names natOcc strOcc (.lam t b)
  | lamB {t b : RawTerm} : Occ names natOcc strOcc b → Occ names natOcc strOcc (.lam t b)
  | piT {t b : RawTerm} : Occ names natOcc strOcc t → Occ names natOcc strOcc (.pi t b)
  | piB {t b : RawTerm} : Occ names natOcc strOcc b → Occ names natOcc strOcc (.pi t b)
  | letT {t v b : RawTerm} : Occ names natOcc strOcc t → Occ names natOcc strOcc (.letE t v b)
  | letV {t v b : RawTerm} : Occ names natOcc strOcc v → Occ names natOcc strOcc (.letE t v b)
  | letB {t v b : RawTerm} : Occ names natOcc strOcc b → Occ names natOcc strOcc (.letE t v b)
  | projS {n i : U32} {s : RawTerm} : Occ names natOcc strOcc s → Occ names natOcc strOcc (.proj n i s)

/-- A node that is not itself an occurrence. -/
def NodeClean (names : List U32) (natClean strClean : Prop) : expr_ast.Node → Prop
  | .Const n _ => n ∉ names
  | .Proj n _ _ => n ∉ names
  | .Nat _ => natClean
  | .Str _ => strClean
  | _ => True

/-- The handles a node points to. -/
def nodeChildren : expr_ast.Node → List U32
  | .App a b => [a, b]
  | .Lam a b => [a, b]
  | .Pi a b => [a, b]
  | .Let a b c => [a, b, c]
  | .Proj _ _ a => [a]
  | _ => []

/-- A set of clean nodes closed under children. -/
def ClosedClean (N : Nat → Option expr_ast.Node) (clean : expr_ast.Node → Prop) (F : U32 → Prop) : Prop :=
  ∀ x, F x → ∃ n, N x.val = some n ∧ clean n ∧ ∀ c ∈ nodeChildren n, F c

theorem closedClean_no_occ {N : Nat → Option expr_ast.Node} {names : List U32} {natOcc strOcc : Prop}
    {F : U32 → Prop} (hF : ClosedClean N (NodeClean names (¬ natOcc) (¬ strOcc)) F) :
    ∀ {x : U32} {raw : RawTerm}, RawTermDenotes N x raw → F x → ¬ Occ names natOcc strOcc raw := by
  intro x raw hr
  induction hr with
  | bound hc => intro _ ho; cases ho
  | free hc => intro _ ho; cases ho
  | sort hc => intro _ ho; cases ho
  | const hc =>
    intro hx ho
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with | const h => exact hcl h
  | app hc _ _ ih1 ih2 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | appF h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | appA h => exact ih2 (hch _ (by simp [nodeChildren])) h
  | lam hc _ _ ih1 ih2 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | lamT h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | lamB h => exact ih2 (hch _ (by simp [nodeChildren])) h
  | pi hc _ _ ih1 ih2 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | piT h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | piB h => exact ih2 (hch _ (by simp [nodeChildren])) h
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | letT h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | letV h => exact ih2 (hch _ (by simp [nodeChildren])) h
    | letB h => exact ih3 (hch _ (by simp [nodeChildren])) h
  | proj hc _ ih =>
    intro hx ho
    obtain ⟨n, hn, hcl, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | projOwner h => exact hcl h
    | projS h => exact ih (hch _ (by simp [nodeChildren])) h
  | natLit hc =>
    intro hx ho
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with | natLit h => exact hcl h
  | strLit hc =>
    intro hx ho
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with | strLit h => exact hcl h

theorem contains_val {names : Slice U32} {x : U32} {b : Bool}
    (h : core.slice.Slice.contains core.cmp.PartialEqU32 names x = ok b) : b = decide (x ∈ names.val) := by
  rw [Leap.Refinement.Levels.slice_contains_u32_spec] at h
  exact (Result.ok_injective h).symm

private theorem literal_seen {ev : env.Environment} {ctx : synthetic.Context} {lits : Slice Str}
    {names : Slice U32} {b : Bool} (h : inductive.literal_has_occ ev ctx lits names = ok b) :
    (inductive.literal_has_occ ev ctx lits names = ok true ↔ b = true) := by
  rw [h]
  exact ⟨fun e => (Result.ok_injective e), fun e => by rw [e]⟩

/-- The walk's invariant: every seen node is clean and its children are seen or still to visit. -/
def WalkOK (N : Nat → Option expr_ast.Node) (clean : expr_ast.Node → Prop)
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (todo : List U32) : Prop :=
  ∀ x, SetMem seen x → ∃ n, N x.val = some n ∧ clean n ∧ ∀ c ∈ nodeChildren n, SetMem seen c ∨ c ∈ todo

theorem vec_pop_spec {v v' : alloc.vec.Vec U32} {o : Option U32}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = ok (o, v')) :
    (o = none ∧ v.val = []) ∨ ∃ e, o = some e ∧ v.val = v'.val ++ [e] := by
  unfold alloc.vec.Vec.pop at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rcases List.eq_nil_or_concat v.val with hv | ⟨l, e, hv⟩
  · exact .inl ⟨by rw [hv]; rfl, hv⟩
  · refine .inr ⟨e, by rw [hv]; simp, ?_⟩
    simp only [alloc.vec.Vec.from_val]
    rw [hv]
    simp

private theorem has_occ_loop_ok {names : Slice U32} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} (hw : InMemoryArenaWF t.scope.nodes) :
    ∀ (todo : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) (r : Bool),
      inductive.has_occ_loop names todo t ev ctx seen = ok r → r = false →
      WalkOK (arenaCell t.scope.nodes) (NodeClean names.val
        (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
        (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true))
        seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (arenaCell t.scope.nodes) (NodeClean names.val
          (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
          (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true)) F := by
  partial_induct inductive.has_occ_loop
  intro loop ih todo seen r h hr hinv
  beta_reduce at h
  obtain ⟨⟨o, todo1⟩, hpop, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases vec_pop_spec hpop with ⟨rfl, hnil⟩ | ⟨e, rfl, hsplit⟩
  · refine ⟨SetMem seen, fun _ h => h, by simp [hnil], fun x hx => ?_⟩
    obtain ⟨n, hn, hc, hch⟩ := hinv x hx
    exact ⟨n, hn, hc, fun c hc' => by simpa [hnil] using hch c hc'⟩
  dsimp only at h
  obtain ⟨⟨b, seen1⟩, hins, h⟩ := bind_eq_ok h
  obtain ⟨hbt, hbf, hmem⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hins
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  have he1 : SetMem seen1 e := (hmem e).mpr (.inl rfl)
  have finish : ∀ (todo2 : alloc.vec.Vec U32), loop todo2 seen1 = ok r →
      WalkOK (arenaCell t.scope.nodes) (NodeClean names.val
        (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
        (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true))
        seen1 todo2.val → (∀ x ∈ todo1.val, x ∈ todo2.val) →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (arenaCell t.scope.nodes) (NodeClean names.val
          (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
          (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true)) F := by
    intro todo2 hl hw2 hsub
    obtain ⟨F, hF1, hF2, hF3⟩ := ih _ _ _ hl hr hw2
    refine ⟨F, fun x hx => hF1 x ((hmem x).mpr (.inr hx)), fun x hx => ?_, hF3⟩
    rw [hsplit] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hF2 x (hsub x hx)
    · simp only [List.mem_singleton] at hx
      subst hx
      exact hF1 _ he1
  have hold : ∀ (extra : List U32) x, SetMem seen x →
      ∃ n, arenaCell t.scope.nodes x.val = some n ∧ NodeClean names.val
        (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
        (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true) n ∧
        ∀ c ∈ nodeChildren n, SetMem seen1 c ∨ c ∈ todo1.val ++ extra := by
    intro extra x hx
    obtain ⟨n, hn, hc, hch⟩ := hinv x hx
    refine ⟨n, hn, hc, fun c hc' => ?_⟩
    rcases hch c hc' with h1 | h1
    · exact .inl ((hmem c).mpr (.inr h1))
    · rw [hsplit] at h1
      rcases List.mem_append.mp h1 with h2 | h2
      · exact .inr (List.mem_append_left _ h2)
      · simp only [List.mem_singleton] at h2
        subst h2
        exact .inl he1
  split at h
  · rename_i hb
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    have hcell := arena_index_cell hw hn
    rw [cast_usize_val] at hcell
    have hwalk : ∀ (extra : List U32), NodeClean names.val
        (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
        (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true) n →
        (∀ c ∈ nodeChildren n, c ∈ extra) →
        WalkOK (arenaCell t.scope.nodes) (NodeClean names.val
          (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
          (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true))
          seen1 (todo1.val ++ extra) := by
      intro extra hcl hch x hx
      rcases (hmem x).mp hx with rfl | hx
      · exact ⟨n, hcell, hcl, fun c hc => .inr (List.mem_append_right _ (hch c hc))⟩
      · exact hold extra x hx
    have key : ∀ (todo2 : alloc.vec.Vec U32) (extra : List U32), loop todo2 seen1 = ok r →
        todo2.val = todo1.val ++ extra → NodeClean names.val
          (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
          (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true) n →
        (∀ c ∈ nodeChildren n, c ∈ extra) →
        ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
          ClosedClean (arenaCell t.scope.nodes) (NodeClean names.val
            (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
            (¬ inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true)) F :=
      fun todo2 extra hl hv hcl hch =>
        finish todo2 hl (by rw [hv]; exact hwalk extra hcl hch)
          (fun x hx => by rw [hv]; exact List.mem_append_left _ hx)
    cases n with
    | App a b1 =>
      unwind h using [Layered.Nbe.vec_push]
      exact key _ [a, b1] h (by clear_steps; simp_all) trivial
        (by simp [nodeChildren])
    | Lam a b1 =>
      unwind h using [Layered.Nbe.vec_push]
      exact key _ [a, b1] h (by clear_steps; simp_all) trivial
        (by simp [nodeChildren])
    | Pi a b1 =>
      unwind h using [Layered.Nbe.vec_push]
      exact key _ [a, b1] h (by clear_steps; simp_all) trivial
        (by simp [nodeChildren])
    | Let a b1 c =>
      unwind h using [Layered.Nbe.vec_push]
      exact key _ [a, b1, c] h
        (by clear_steps; simp_all) trivial
        (by simp [nodeChildren])
    | Proj n1 i a =>
      unwind h using [contains_val, Layered.Nbe.vec_push]
      all_goals first
        | (cases Result.ok_injective h; cases hr)
        | exact key _ [a] h (by clear_steps; simp_all) (by clear_steps; simp_all [NodeClean])
            (by simp [nodeChildren])
    | _ =>
      unwind h using [contains_val, literal_seen]
      all_goals first
        | (cases Result.ok_injective h; cases hr)
        | exact key _ [] h (by simp) (by clear_steps; simp_all [NodeClean]) (by simp [nodeChildren])
  · rename_i hb
    have hin := hbf (by simpa using hb)
    refine finish todo1 h (fun x hx => ?_) (fun _ hx => hx)
    rcases (hmem x).mp hx with rfl | hx
    · simpa using hold [] x hin
    · simpa using hold [] x hx

/-- `inductive::has_occ` (`inductive.rs:58-83`): a walk that finds no occurrence of `names`
certifies that the decoded term has none. -/
theorem has_occ_false {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {e : U32}
    {names : Slice U32} {raw : RawTerm} (hw : InMemoryArenaWF t.scope.nodes)
    (hr : RawTermDenotes (arenaCell t.scope.nodes) e raw)
    (h : inductive.has_occ t ev ctx e names = ok false) :
    ¬ Occ names.val (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
      (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true) raw := by
  unfold inductive.has_occ at h
  simp only [lift, bind_ok] at h
  obtain ⟨seen, hs, h⟩ := bind_eq_ok h
  have hnone : ∀ k, ¬ SetMem seen k := by
    simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hs
    unwind hs
    all_goals (cases Result.ok_injective hs; simp [SetMem, KernelModel.FiniteMap.empty])
  obtain ⟨F, -, hF2, hF3⟩ := has_occ_loop_ok hw _ _ _ h rfl (fun x hx => absurd hx (hnone x))
  exact closedClean_no_occ hF3 hr (hF2 e (List.mem_singleton_self e))

#print axioms has_occ_false

end Layered.Check
