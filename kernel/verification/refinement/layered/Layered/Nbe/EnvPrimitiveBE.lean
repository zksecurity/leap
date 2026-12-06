import Layered.Nbe.EnvIndex
import Layered.Nbe.SpineNeutralBE
import Layered.Nbe.LevelPrimitiveBE
import Layered.Nbe.Judgments

/-!
# Environment Extension, View Helpers, and Control Primitives (`EnvPrimitiveBE`)

Proves backend specifications for the outside-`Core` helpers used by the six
physical-gate evaluator functions (`eval_leaf`, `eval_memo`, `apply`, `project`,
`step`, `whnf` / `scoped_whnf`):
- `nbe.Engine.extend` (both `cons` and dense-collapsed frame branches of pin `9f5a5d8b4d`),
- `nbe.View.{val, node, meta, free, has_free, root_of, reducible}`,
- `nbe.Engine.{heartbeat, charge_probe, guarded, can_reclaim, projection_error}`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe

private theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-! ### 1. Environment invariants: `EnvChainOK`, `ExtendedOK`, `SubstRootsOK` -/

/-- Structural invariant on `cons`-chain environment nodes: every non-root,
non-frame (`frame_start = NONE`, `len ≠ 0`) node points via `base` to an
ancestor of strictly smaller length that is either a root (`len = 0`) or a
frame (`frame_start ≠ NONE`), and its `parent` is either `base` itself (at
length `bn.len + 1`) or a `cons`-chain node with `bn.len < pn.len`,
`pn.len + 1 = node.len`, and the same `base`. -/
def EnvChainOK (R : Rd) : Prop :=
  ∀ e node, R.envAt e = some node →
    node.frame_start = nbe.NONE → node.len ≠ 0#u32 →
    ∃ bn, R.envAt node.base = some bn ∧
      bn.len.val < node.len.val ∧
      (bn.len = 0#u32 ∨ bn.frame_start ≠ nbe.NONE) ∧
      ((node.parent = node.base ∧ bn.len.val + 1 = node.len.val) ∨
        ∃ pn, R.envAt node.parent = some pn ∧ pn.frame_start = nbe.NONE ∧
          bn.len.val < pn.len.val ∧ pn.len.val + 1 = node.len.val ∧ pn.base = node.base)

/-- Semantic invariant on the `s.extended` open-addressing index: every indexed
environment handle exists in `s.envs` and represents `σ.push a` in any future
extension `R'` whenever its stored `(parent, value)` represent `(σ, a)`. Covers
both `cons` and dense-frame nodes created by `extend`. -/
def ExtendedOK (R : Rd) : Prop :=
  ∀ e, EnvIndexHas R.s.extended e →
    ∃ node, R.envAt e = some node ∧
      ∀ R' : Rd, StoreExtends R R' →
        ∀ σ a, EnvRep R' node.parent σ → ReadsVal R' node.value a → EnvRep R' e (σ.push a)

/-- Structural invariant for `nbe.ROOT` and every substitution root `sb.root`:
each is a length-0 non-frame root carrying its corresponding substitution handle. -/
def SubstRootsOK (R : Rd) : Prop :=
  (∃ rn, R.envAt nbe.ROOT = some rn ∧ rn.frame_start = nbe.NONE ∧
    rn.len = 0#u32 ∧ rn.subst = nbe.NONE) ∧
  ∀ idx sb, R.s.substs.val[idx]? = some sb →
    ∃ rn, R.envAt sb.root = some rn ∧ rn.frame_start = nbe.NONE ∧
      rn.len = 0#u32 ∧ rn.subst.val = idx

theorem EnvChainOK.mono_same_envs {R R' : Rd}
    (henvs : R'.s.envs = R.s.envs) (hok : EnvChainOK R) : EnvChainOK R' := by
  intro e node he hf hl
  have he' : R.envAt e = some node := by simpa [Rd.envAt, henvs] using he
  obtain ⟨bn, hbn, hlt, hbf, hpar⟩ := hok e node he' hf hl
  refine ⟨bn, by simpa [Rd.envAt, henvs] using hbn, hlt, hbf, ?_⟩
  rcases hpar with ⟨h1, h2⟩ | ⟨pn, hpn, hpf, hltp, hpl, hpb⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨pn, by simpa [Rd.envAt, henvs] using hpn, hpf, hltp, hpl, hpb⟩

theorem ExtendedOK.mono {R R1 : Rd} (hx : StoreExtends R R1)
    (hidx : ∀ e, EnvIndexHas R1.s.extended e → EnvIndexHas R.s.extended e)
    (hok : ExtendedOK R) : ExtendedOK R1 := by
  intro e he
  obtain ⟨node, hnode, hpush⟩ := hok e (hidx e he)
  exact ⟨node, hx.envs _ _ hnode, fun R' hx' => hpush R' (hx.trans hx')⟩

theorem SubstRootsOK.mono {R R' : Rd} (hx : StoreExtends R R')
    (hsubsts : R'.s.substs = R.s.substs)
    (hok : SubstRootsOK R) : SubstRootsOK R' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨rn, hrn, hf, hl, hs⟩ := hok.1
    exact ⟨rn, hx.envs _ _ hrn, hf, hl, hs⟩
  · intro idx sb hsb
    rw [hsubsts] at hsb
    obtain ⟨rn, hrn, hf, hl, hs⟩ := hok.2 idx sb hsb
    exact ⟨rn, hx.envs _ _ hrn, hf, hl, hs⟩

/-- Physical cell-membership relation on an environment store: `EnvHasCell R e i v`
holds when looking up de Bruijn index `i` in environment handle `e` reaches the
value handle `v` (via `cons`, `dense`, `frame`, or `chain` nodes). -/
inductive EnvHasCell (R : Rd) : nbe.EnvId → Nat → nbe.V → Prop where
  | consZero {e : nbe.EnvId} {node : Rd.EnvCore} :
      R.envAt e = some node →
      node.frame_start = nbe.NONE →
      node.len ≠ 0#u32 →
      EnvHasCell R e 0 node.value
  | consSucc {e : nbe.EnvId} {node : Rd.EnvCore} {i : Nat} {v : nbe.V} :
      R.envAt e = some node →
      node.frame_start = nbe.NONE →
      node.len ≠ 0#u32 →
      EnvHasCell R node.parent i v →
      EnvHasCell R e (i + 1) v
  | dense {e : nbe.EnvId} {node : Rd.EnvCore} {i : Nat} {v : nbe.V} :
      R.envAt e = some node →
      node.frame_start ≠ nbe.NONE →
      isDenseFrameWord node.frame_start = true →
      i < node.len.val →
      denseFrameValue R.s node.frame_start i = some v →
      EnvHasCell R e i v
  | frame {e : nbe.EnvId} {node : Rd.EnvCore} {i : Nat} {v : nbe.V} :
      R.envAt e = some node →
      node.frame_start ≠ nbe.NONE →
      isDenseFrameWord node.frame_start = false →
      i < 64 →
      i < node.len.val →
      node.presence.val.testBit i = true →
      frameValue R.s node.region i = some v →
      EnvHasCell R e i v
  | chain {e : nbe.EnvId} {node pnode : Rd.EnvCore} {i : Nat} {v : nbe.V} :
      R.envAt e = some node →
      node.frame_start ≠ nbe.NONE →
      isDenseFrameWord node.frame_start = false →
      R.envAt node.parent = some pnode →
      0 < pnode.len.val →
      64 + pnode.len.val ≤ node.len.val →
      EnvHasCell R node.parent i v →
      EnvHasCell R e (i + (node.len.val - pnode.len.val)) v

theorem EnvHasCell.mono {R R' : Rd} (hx : StoreExtends R R')
    {e : nbe.EnvId} {i : Nat} {v : nbe.V} (h : EnvHasCell R e i v) :
    EnvHasCell R' e i v := by
  induction h with
  | consZero he hf hl => exact .consZero (hx.envs _ _ he) hf hl
  | consSucc he hf hl _ ih => exact .consSucc (hx.envs _ _ he) hf hl ih
  | dense he hf hd hlt hfv => exact .dense (hx.envs _ _ he) hf hd hlt (hx.frame_values _ _ hfv)
  | frame he hf hd hi64 hlt htb hfv =>
    exact .frame (hx.envs _ _ he) hf hd hi64 hlt htb (hx.frame_values _ _ hfv)
  | chain he hf hd hp hpos hge _ ih =>
    exact .chain (hx.envs _ _ he) hf hd (hx.envs _ _ hp) hpos hge ih

theorem EnvHasCell.reads {R : Rd} {e : nbe.EnvId} {i : Nat} {v : nbe.V}
    (h : EnvHasCell R e i v) :
    ∀ {σ : CEnv}, EnvRep R e σ → ∃ a, σ.cell i = some a ∧ ReadsVal R v a := by
  induction h with
  | @consZero e node he hf hl =>
    intro σ hσ
    cases hσ with
    | root he0 _ hl0 _ => rw [he] at he0; cases he0; exact absurd hl0 hl
    | cons he0 _ _ _ ha _ =>
      rw [he] at he0; cases he0
      exact ⟨_, rfl, ha⟩
    | dense he0 hf0 _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
  | @consSucc e node i v he hf hl _ ih =>
    intro σ hσ
    cases hσ with
    | root he0 _ hl0 _ => rw [he] at he0; cases he0; exact absurd hl0 hl
    | cons he0 _ _ _ _ hpar =>
      rw [he] at he0; cases he0
      obtain ⟨a, hcell, ha⟩ := ih hpar
      exact ⟨a, hcell, ha⟩
    | dense he0 hf0 _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
  | @dense e node i v he hf hd hlt hfv =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | frame he0 _ hd0 _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; rw [hd] at hd0; cases hd0
    | chain he0 _ hd0 _ _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; rw [hd] at hd0; cases hd0
    | @dense _ _ f vs vals he0 _ _ _ _ hvsLen hvalsLen hfv0 hreads =>
      rw [he] at he0; cases he0
      have hiVs : i < vs.length := by omega
      have hfv1 := hfv0 i hiVs
      rw [hfv] at hfv1; cases hfv1
      refine ⟨vals[i]'(hvalsLen ▸ hiVs), ?_, hreads i hiVs⟩
      simp only [CEnv.cell, CEnv.cells, List.getElem?_map, List.getElem?_eq_getElem (hvalsLen ▸ hiVs),
        Option.map_some, Option.join_some]
  | @frame e node i v he hf hd hi64 hlt htb hfv =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | dense he0 _ hd0 _ _ _ _ _ _ => rw [he] at he0; cases he0; rw [hd] at hd0; cases hd0
    | @frame _ _ fr f cells he0 _ _ hreg _ _ hclen hnone _ hreads _ =>
      rw [he] at he0; cases he0
      subst hreg
      have hiC : i < cells.length := by omega
      cases hci : cells[i]? with
      | none =>
        rw [List.getElem?_eq_getElem hiC] at hci; cases hci
      | some oc =>
        cases oc with
        | none =>
          have htbF := (hnone i hiC).mp hci
          change node.presence.val.testBit i = false at htbF
          rw [htb] at htbF; cases htbF
        | some a =>
          exact ⟨a, by simp [CEnv.cell, CEnv.cells, hci], hreads i a hci v hfv⟩
    | @chain _ _ fr f g cells tail width he0 _ _ hreg h64 _ _ _ hclen _ hnone _ hreads =>
      rw [he] at he0; cases he0
      subst hreg
      have hiC : i < cells.length := by omega
      cases hci : cells[i]? with
      | none =>
        rw [List.getElem?_eq_getElem hiC] at hci; cases hci
      | some oc =>
        cases oc with
        | none =>
          have htbF := (hnone i hiC).mp hci
          change node.presence.val.testBit i = false at htbF
          rw [htb] at htbF; cases htbF
        | some a =>
          refine ⟨a, ?_, hreads i a hci v hfv⟩
          simp [CEnv.cell, CEnv.cells, List.getElem?_append_left hiC, hci]
  | @chain e node pnode i v he hf hd hp hpos hge _ ih =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | dense he0 _ hd0 _ _ _ _ _ _ => rw [he] at he0; cases he0; rw [hd] at hd0; cases hd0
    | frame he0 _ _ _ _ _ _ _ _ _ hle64 =>
      rw [he] at he0; cases he0; omega
    | @chain _ _ fr f g cells tail width he0 _ _ _ _ _ hpar _ hclen hlen _ _ _ =>
      rw [he] at he0; cases he0
      obtain ⟨pn0, hpn0, _, hpLen⟩ := EnvRep.node hpar
      rw [hp] at hpn0; cases hpn0
      have hw : node.len.val - pnode.len.val = cells.length := by
        simp only [CEnv.cells] at hpLen; omega
      obtain ⟨a, hcell, ha⟩ := ih hpar
      refine ⟨a, ?_, ha⟩
      simp only [CEnv.cell, CEnv.cells] at hcell ⊢
      rw [hw, List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
      exact hcell

theorem EnvHasCell.back_of_envRep {R R' : Rd} (hx : StoreExtends R R')
    {e : nbe.EnvId} {i : Nat} {v : nbe.V} (h : EnvHasCell R' e i v) :
    ∀ {σ : CEnv}, EnvRep R e σ → EnvHasCell R e i v := by
  induction h with
  | @consZero e node he hf hl =>
    intro σ hσ
    obtain ⟨nd, hnd, _, _⟩ := hσ.node
    have hnd' := hx.envs _ _ hnd
    rw [he] at hnd'; cases hnd'
    exact .consZero hnd hf hl
  | @consSucc e node i v he hf hl _ ih =>
    intro σ hσ
    cases hσ with
    | root he0 _ hl0 _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hl0 hl
    | cons he0 _ _ _ _ hpar =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0
      exact .consSucc he0 hf hl (ih hpar)
    | dense he0 hf0 _ _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf hf0
    | frame he0 hf0 _ _ _ _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf hf0
    | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf hf0
  | @dense e node i v he hf hd hlt hfv =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | frame he0 _ hd0 _ _ _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; rw [hd] at hd0; cases hd0
    | chain he0 _ hd0 _ _ _ _ _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; rw [hd] at hd0; cases hd0
    | @dense _ _ f vs vals he0 _ _ _ _ hvsLen _ hfv0 _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0
      have hiVs : i < vs.length := by omega
      have hfvR := hfv0 i hiVs
      have hfvR' : denseFrameValue R'.s node.frame_start i = some (vs[i]'hiVs) :=
        hx.frame_values _ _ hfvR
      rw [hfv] at hfvR'; cases hfvR'
      exact .dense he0 hf hd hlt hfvR
  | @frame e node i v he hf hd hi64 hlt htb hfv =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | dense he0 _ hd0 _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; rw [hd] at hd0; cases hd0
    | @frame _ _ fr f cells he0 _ _ hreg _ _ hclen hnone hsome _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0
      subst hreg
      have hiC : i < cells.length := by omega
      cases hci : cells[i]? with
      | none => rw [List.getElem?_eq_getElem hiC] at hci; cases hci
      | some oc =>
        cases oc with
        | none =>
          have htbF := (hnone i hiC).mp hci
          change node.presence.val.testBit i = false at htbF
          rw [htb] at htbF; cases htbF
        | some a =>
          have hfvIs := hsome i a hci
          cases hfvR : frameValue R.s node.region i with
          | none => rw [hfvR] at hfvIs; cases hfvIs
          | some v0 =>
            have hfvR' : frameValue R'.s node.region i = some v0 := hx.frame_values _ _ hfvR
            rw [hfv] at hfvR'; cases hfvR'
            exact .frame he0 hf hd hi64 hlt htb hfvR
    | @chain _ _ fr f g cells tail width he0 _ _ hreg h64 _ _ _ hclen _ hnone hsome _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0
      subst hreg
      have hiC : i < cells.length := by omega
      cases hci : cells[i]? with
      | none => rw [List.getElem?_eq_getElem hiC] at hci; cases hci
      | some oc =>
        cases oc with
        | none =>
          have htbF := (hnone i hiC).mp hci
          change node.presence.val.testBit i = false at htbF
          rw [htb] at htbF; cases htbF
        | some a =>
          have hfvIs := hsome i a hci
          cases hfvR : frameValue R.s node.region i with
          | none => rw [hfvR] at hfvIs; cases hfvIs
          | some v0 =>
            have hfvR' : frameValue R'.s node.region i = some v0 := hx.frame_values _ _ hfvR
            rw [hfv] at hfvR'; cases hfvR'
            exact .frame he0 hf hd hi64 hlt htb hfvR
  | @chain e node pnode i v he hf hd hp hpos hge _ ih =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | dense he0 _ hd0 _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; rw [hd] at hd0; cases hd0
    | frame he0 _ _ _ _ _ _ _ _ _ hle64 =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; omega
    | @chain _ _ _ _ _ _ _ _ he0 _ _ _ _ _ hpar _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0
      obtain ⟨pn0, hpn0, _, _⟩ := EnvRep.node hpar
      have hpn0' := hx.envs _ _ hpn0
      rw [hp] at hpn0'; cases hpn0'
      exact .chain he0 hf hd hpn0 hpos hge (ih hpar)

/-- Walking a `cons` chain from `e` down to `node.base` via `EnvChainOK`: gives
both `EnvRep` on `node.base` (with `σ.cells.drop (node.len - bn.len)`) and lifts
any `EnvHasCell` on `node.base` back up to `e` shifted by `node.len - bn.len`. -/
theorem envChain_base_walk {R : Rd} (hch : EnvChainOK R) :
    ∀ (k : Nat) {e : nbe.EnvId} {node bn : Rd.EnvCore} {σ : CEnv},
      R.envAt e = some node →
      node.frame_start = nbe.NONE →
      node.len ≠ 0#u32 →
      R.envAt node.base = some bn →
      node.len.val - bn.len.val = k →
      EnvRep R e σ →
      (∃ g', EnvRep R node.base (.mk g' (σ.cells.drop k))) ∧
      (∀ i v, EnvHasCell R node.base i v → EnvHasCell R e (i + k) v) := by
  intro k
  induction k with
  | zero =>
    intro e node bn σ he hf hl hbn hk _
    obtain ⟨bn0, hbn0, hlt, _, _⟩ := hch e node he hf hl
    rw [hbn] at hbn0; cases hbn0; omega
  | succ k ih =>
    intro e node bn σ he hf hl hbn hk hrep
    obtain ⟨bn0, hbn0, hlt, _, hpar⟩ := hch e node he hf hl
    rw [hbn] at hbn0; cases hbn0
    cases hrep with
    | root he0 _ hl0 _ => rw [he] at he0; cases he0; exact absurd hl0 hl
    | dense he0 hf0 _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | @cons _ _ f g a cells he0 _ _ _ _ hparRep =>
      rw [he] at he0; cases he0
      rcases hpar with ⟨hpb, hlen1⟩ | ⟨pn, hpn, hpf, hltp, hpl, hpb⟩
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [hpb] at hparRep
        refine ⟨⟨g, by simpa [CEnv.cells] using hparRep⟩, fun i v hv => ?_⟩
        exact .consSucc he hf hl (hpb ▸ hv)
      · have hpne0 : pn.len ≠ 0#u32 := by
          intro h0; rw [h0] at hltp; exact Nat.not_lt_zero _ hltp
        have hbnP : R.envAt pn.base = some bn := hpb ▸ hbn
        obtain ⟨⟨g', hbaseRep⟩, hlift⟩ :=
          ih hpn hpf hpne0 hbnP (by omega) hparRep
        rw [hpb] at hbaseRep
        refine ⟨⟨g', by simpa [CEnv.cells, List.drop_succ_cons] using hbaseRep⟩, fun i v hv => ?_⟩
        have hparCell : EnvHasCell R node.parent (i + k) v := hlift i v (hpb ▸ hv)
        exact .consSucc he hf hl hparCell

/-! ### 2. `nbe.Engine.extend` helpers (bit ops, `extend_loop`, `cons`, `dense`) -/

theorem dense_frame_val : nbe.DENSE_FRAME = ok DENSE_FRAME_MASK := by
  unfold nbe.DENSE_FRAME DENSE_FRAME_MASK
  rfl

theorem is_dense_frame_spec {fs : U32} {b : Bool}
    (h : nbe.is_dense_frame fs = ok b) : b = isDenseFrameWord fs := by
  unfold nbe.is_dense_frame at h
  rw [dense_frame_val] at h
  by_cases hne : fs = nbe.NONE
  · simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    simp [isDenseFrameWord, hne]
  · simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte, lift, bind_ok] at h
    cases Result.ok_injective h
    simp [isDenseFrameWord, hne]

private theorem nbe_none_eq : nbe.NONE = 4294967295#u32 := by
  unfold nbe.NONE; decide

private theorem nat_or_two_pow_eq_add {a k : Nat} (hlt : a < 2 ^ k) :
    a ||| 2 ^ k = a + 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i < k
  · have hne : ¬ (k = i) := by omega
    simp only [hne, decide_false, Bool.or_false]
    simp only [Nat.testBit]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have heven : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      conv_lhs => rw [show k - i = (k - i - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hpow,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), heven]
    rw [Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod,
      Nat.add_mul_mod_self_left]
  · by_cases heq : i = k
    · subst heq
      simp only [decide_true, Bool.or_true, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (a + 2 ^ i) / 2 ^ i = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt]
      rw [hdiv]; rfl
    · have hgt : k < i := by omega
      have hne : ¬ (k = i) := by omega
      have haLt : a < 2 ^ i := Nat.lt_trans hlt (Nat.pow_lt_pow_right (by omega) hgt)
      have hsumLt : a + 2 ^ k < 2 ^ i := by
        have h1 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ] at h1; omega
      simp [hne, Nat.testBit_lt_two_pow haLt, Nat.testBit_lt_two_pow hsumLt]

private theorem dense_word_or_props {start : U32} (hlt : start.val + 1 < DENSE_FRAME_MASK.val) :
    let w := start ||| DENSE_FRAME_MASK
    w ≠ nbe.NONE ∧
    isDenseFrameWord w = true ∧
    DENSE_FRAME_MASK.val ≤ w.val ∧
    w.val - DENSE_FRAME_MASK.val = start.val := by
  have hmask : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
  have hnone : nbe.NONE.val = 2 ^ 32 - 1 := by rw [nbe_none_eq]; decide
  have hlt2 : start.val < 2 ^ 31 := by omega
  have hwval : (start ||| DENSE_FRAME_MASK).val = start.val + DENSE_FRAME_MASK.val := by
    rw [UScalar.val_or, hmask, nat_or_two_pow_eq_add hlt2]
  have hne : (start ||| DENSE_FRAME_MASK) ≠ nbe.NONE := by
    intro heq
    have := congrArg UScalar.val heq
    omega
  have hand : ((start ||| DENSE_FRAME_MASK) &&& DENSE_FRAME_MASK).val = DENSE_FRAME_MASK.val := by
    rw [UScalar.val_and, UScalar.val_or]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_or]
    cases (DENSE_FRAME_MASK.val.testBit i) <;> simp
  have handNe : (start ||| DENSE_FRAME_MASK) &&& DENSE_FRAME_MASK ≠ 0#u32 := by
    intro h0
    have := congrArg UScalar.val h0
    rw [hand, hmask] at this
    change 2 ^ 31 = 0 at this
    omega
  refine ⟨hne, ?_, by omega, by omega⟩
  simp [isDenseFrameWord, hne, handNe]

theorem dense_word_clear_mask {fs : U32} (hge : DENSE_FRAME_MASK.val ≤ fs.val) :
    (fs &&& ~~~DENSE_FRAME_MASK).val = fs.val - DENSE_FRAME_MASK.val := by
  have hmask : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
  have hlt : fs.val < 2 ^ 32 := fs.hBounds
  have hnot : (~~~DENSE_FRAME_MASK).val = 2 ^ 31 - 1 := rfl
  rw [UScalar.val_and, hnot, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem frame_id_spec {n : Usize} {r : U32} (h : nbe.frame_id n = ok r) :
    r.val = n.val ∧ r.val < DENSE_FRAME_MASK.val := by
  unfold nbe.frame_id at h
  rw [dense_frame_val] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | Err _ => simp at h
  | Ok i =>
    simp only [bind_ok, massert] at h
    by_cases hlt : i < DENSE_FRAME_MASK
    · simp only [hlt, ↓reduceIte, bind_ok] at h
      cases Result.ok_injective h
      have hr : r.val = n.val := by
        unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at ho
        split at ho
        · cases Result.ok_injective ho; scalar_tac
        · cases Result.ok_injective ho
      exact ⟨hr, hlt⟩
    · simp only [hlt, ↓reduceIte] at h
      simp at h

private theorem range_next_u32_ge {iter : core.ops.range.Range U32}
    (hge : iter.«end».val ≤ iter.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = ok (none, iter) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32 core.iter.range.UScalarStep
    core.cmp.PartialOrdU32 core.cmp.impls.PartialOrdU32.lt
  simp [Nat.not_lt.mpr hge]

private theorem range_next_u32_lt {iter iter1 : core.ops.range.Range U32} {o : Option U32}
    (hlt : iter.start.val < iter.«end».val)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = ok (o, iter1)) :
    ∃ nxt : U32, o = some iter.start ∧ iter1 = { start := nxt, «end» := iter.«end» } ∧
      nxt.val = iter.start.val + 1 := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32 core.iter.range.UScalarStep
    core.cmp.PartialOrdU32 core.cmp.impls.PartialOrdU32.lt
    core.clone.CloneU32 core.clone.impls.CloneU32.clone at h
  simp only [hlt, decide_true, ↓reduceIte, bind_ok] at h
  obtain ⟨nxtOpt, hnxtOpt, h⟩ := bind_eq_ok h
  cases nxtOpt with
  | none => simp at h
  | some nxt =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨nxt, rfl, rfl, ?_⟩
    unfold core.iter.range.UScalarStep.forward_checked at hnxtOpt
    split at hnxtOpt
    · have heq := Option.some.inj (Result.ok_injective hnxtOpt)
      subst heq
      rfl
    · cases Option.some_ne_none _ (Result.ok_injective hnxtOpt).symm

/-- `extend_loop` walks `k` steps along a `cons`-chain from `cur` to `baseId`,
appending the `k` encountered `n.value` handles to `s.frame_values`.
In any reader `R'` whose `envs` extends `s.envs`, whenever `cur` reads as `σ`,
those `k` handles read as the top `k` cells of `σ` and `baseId` reads as the tail. -/
private theorem extend_loop_spec {baseId : nbe.EnvId} {bn : Rd.EnvCore} {env : env.Environment} :
    ∀ (k : Nat) (iter : core.ops.range.Range U32) (s s' : nbe.Store) (cur : nbe.EnvId)
      (cn : Rd.EnvCore),
      iter.start.val + k = iter.«end».val →
      EnvChainOK ⟨s, env⟩ →
      (⟨s, env⟩ : Rd).envAt baseId = some bn →
      (⟨s, env⟩ : Rd).envAt cur = some cn →
      (k = 0 → cur = baseId) →
      (0 < k → cn.frame_start = nbe.NONE ∧ cn.len.val = bn.len.val + k ∧ cn.base = baseId) →
      nbe.Engine.extend_loop iter s cur = ok s' →
      ∃ vs : List nbe.V,
        vs.length = k ∧
        s' = { s with frame_values := s'.frame_values } ∧
        s'.frame_values.val = s.frame_values.val ++ vs ∧
        ∀ (R' : Rd), (∀ e x, (⟨s, env⟩ : Rd).envAt e = some x → R'.envAt e = some x) →
          (∀ j v, vs[j]? = some v → EnvHasCell R' cur j v) ∧
          (∀ j v, EnvHasCell R' baseId j v → EnvHasCell R' cur (j + k) v) ∧
          ∀ σ, EnvRep R' cur σ →
            ∃ (vals : List CVal) (g : Option (Assign → Assign)) (tail : List (Option CVal)),
              vals.length = k ∧
              σ.cells = vals.map some ++ tail ∧
              (∀ (i : Nat) (hi1 : i < vs.length) (hi2 : i < vals.length),
                ReadsVal R' (vs[i]'hi1) (vals[i]'hi2)) ∧
              EnvRep R' baseId (.mk g tail) := by
  intro k
  induction k with
  | zero =>
    intro iter s s' cur cn hk _ _ _ hcur0 _ h
    rw [nbe.Engine.extend_loop.eq_def] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    rw [range_next_u32_ge (by omega)] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    refine ⟨[], rfl, rfl, by simp, fun R' _ => ⟨fun _ _ h0 => by simp at h0,
      fun j v hv => by rw [hcur0 rfl]; simpa using hv, fun σ hσ => ?_⟩⟩
    obtain ⟨f, cells⟩ := σ
    rw [hcur0 rfl] at hσ
    exact ⟨[], f, cells, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), hσ⟩
  | succ k ih =>
    intro iter s s' cur cn hk hch hbn hcur _ hpos h
    obtain ⟨hcf, hclen, hcbase⟩ := hpos (Nat.succ_pos k)
    rw [nbe.Engine.extend_loop.eq_def] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨nxt, rfl, rfl, hnxtVal⟩ := range_next_u32_lt (by omega) hnext
    obtain ⟨i0, hi0, h⟩ := bind_eq_ok h
    simp only [lift] at hi0
    cases Result.ok_injective hi0
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    rw [alloc.vec.Vec.index_slice_index] at hn
    unfold alloc.vec.Vec.index_usize at hn
    split at hn
    · simp at hn
    · rename_i hnGet
      cases Result.ok_injective hn
      rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hnGet
      have hcurEq : Rd.EnvCore.ofNode n = cn := by
        have : (⟨s, env⟩ : Rd).envAt cur = some (Rd.EnvCore.ofNode n) := by
          simp [Rd.envAt, hnGet]
        rw [hcur] at this
        exact Option.some.inj this.symm
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      have hv1Val : v1.val = s.frame_values.val ++ [n.value] := vec_push_val hv1
      have hne0 : cn.len ≠ 0#u32 := by
        intro h0; rw [h0] at hclen; change 0 = bn.len.val + (k + 1) at hclen; omega
      obtain ⟨bn', hbn', _, _, hpar⟩ := hch cur cn hcur hcf hne0
      rw [hcbase, hbn] at hbn'
      cases hbn'
      have hnp : n.parent = cn.parent := congrArg Rd.EnvCore.parent hcurEq
      have hnv : n.value = cn.value := congrArg Rd.EnvCore.value hcurEq
      have hparAt : ∃ pn', (⟨s, env⟩ : Rd).envAt n.parent = some pn' ∧
          (k = 0 → n.parent = baseId) ∧
          (0 < k → pn'.frame_start = nbe.NONE ∧ pn'.len.val = bn.len.val + k ∧ pn'.base = baseId) := by
        rw [hnp]
        rcases hpar with ⟨hpb, hlen1⟩ | ⟨pn, hpn, hpf, hltp, hpl, hpb⟩
        · rw [hpb, hcbase]
          exact ⟨bn, hbn, fun _ => rfl, fun hkp => by omega⟩
        · exact ⟨pn, hpn, fun hk0 => by omega, fun _ => ⟨hpf, by omega, by rw [hpb, hcbase]⟩⟩
      obtain ⟨pn', hpn', hk0, hkpos⟩ := hparAt
      have hs1Ch : EnvChainOK ⟨{ s with frame_values := v1 }, env⟩ :=
        hch.mono_same_envs rfl
      obtain ⟨vsRest, hvsLen, hs'Eq, hfv', hrep⟩ :=
        ih { start := nxt, «end» := iter.«end» } { s with frame_values := v1 } s'
          n.parent pn' (by dsimp only; omega) hs1Ch hbn hpn' hk0 hkpos h
      refine ⟨n.value :: vsRest, by simp [hvsLen], ?_, ?_, ?_⟩
      · rw [hs'Eq]
      · rw [hfv', hv1Val, List.append_assoc, List.singleton_append]
      · intro R' henvsR'
        have hcurR' : R'.envAt cur = some cn := henvsR' _ _ hcur
        obtain ⟨hcellRest, hliftRest, hrepRest⟩ := hrep R' henvsR'
        refine ⟨fun j v hj => ?_, fun j v hj => ?_, fun σ hσ => ?_⟩
        · cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
            rw [← hj, hnv]
            exact .consZero hcurR' hcf hne0
          | succ j =>
            simp only [List.getElem?_cons_succ] at hj
            exact .consSucc hcurR' hcf hne0 (hnp ▸ hcellRest j v hj)
        · exact .consSucc hcurR' hcf hne0 (hnp ▸ hliftRest j v hj)
        · cases hσ with
          | root he _ hl _ =>
            rw [hcurR'] at he; cases he; exact absurd hl hne0
          | dense he hf _ _ _ _ _ _ _ =>
            rw [hcurR'] at he; cases he; exact absurd hcf hf
          | frame he hf _ _ _ _ _ _ _ _ _ =>
            rw [hcurR'] at he; cases he; exact absurd hcf hf
          | chain he hf _ _ _ _ _ _ _ _ _ _ _ =>
            rw [hcurR'] at he; cases he; exact absurd hcf hf
          | @cons _ _ _ g a cells he _ _ _ ha hparRep =>
            rw [hcurR'] at he; cases he
            rw [← hnp] at hparRep
            obtain ⟨valsRest, g0, tail, hvalsLen, hcellsEq, hreadsRest, hbaseRep⟩ :=
              hrepRest (.mk g cells) hparRep
            refine ⟨a :: valsRest, g0, tail, by simp [hvalsLen], ?_, ?_, hbaseRep⟩
            · change some a :: cells = some a :: (valsRest.map some ++ tail)
              exact congrArg (some a :: ·) hcellsEq
            · intro i hi1 hi2
              cases i with
              | zero =>
                change ReadsVal R' n.value a
                rw [hnv]; exact ha
              | succ i =>
                exact hreadsRest i (by simpa using hi1) (by simpa using hi2)

/-- The `extend` index comparison closure extracts `(parent, value)` from a hit node. -/
private theorem extend_index_match {envs parent value handle}
    (compared : nbe.Engine.extend.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call
      (envs, parent, value) handle = ok true) :
    ∃ node, envs.val[handle.val]? = some node ∧ node.parent = parent ∧ node.value = value := by
  unfold nbe.Engine.extend.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call at compared
  simp only [lift, bind_ok] at compared
  obtain ⟨node, selected, compared⟩ := bind_eq_ok compared
  rw [alloc.vec.Vec.index_slice_index] at selected
  unfold alloc.vec.Vec.index_usize at selected
  split at selected
  · simp at selected
  · rename_i hget
    cases Result.ok_injective selected
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hget
    simp only [nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq, nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok] at compared
    split at compared
    · rename_i parentEq
      have parentEq' : node.parent = parent := of_decide_eq_true parentEq
      have valueEq := of_decide_eq_true (Result.ok_injective compared)
      exact ⟨node, hget, parentEq', valueEq⟩
    · cases Result.ok_injective compared

/-- Helper for the three `cons`-pushing exit paths of `nbe.Engine.extend`. -/
private theorem extend_cons_finish {e e' : nbe.Engine} {parent base_id i3 : nbe.EnvId}
    {value : nbe.V} {p1 : nbe.EnvNode} {bn : Rd.EnvCore} {σ : CEnv} {a : CVal}
    {ei : nbe.env_index.EnvIndex} {slot : Usize} {hash : U32} {r : nbe.EnvId}
    (hp1Get : e.s.envs.val[parent.val]? = some p1)
    (hi3Val : i3.val = e.s.envs.val.length)
    (hbnGet : (EngineRd e).envAt base_id = some bn)
    (hbaseChoice : (base_id = parent ∧ (p1.len = 0#u32 ∨ p1.frame_start ≠ nbe.NONE)) ∨
      (p1.frame_start = nbe.NONE ∧ p1.len ≠ 0#u32 ∧ base_id = p1.base ∧
       bn.len.val < p1.len.val ∧ (bn.len = 0#u32 ∨ bn.frame_start ≠ nbe.NONE)))
    (hch : EnvChainOK (EngineRd e))
    (hext0 : ExtendedOK (EngineRd e))
    (hready : EnvIndexReady ei)
    (hsub : ∀ handle, EnvIndexHas ei handle → EnvIndexHas e.s.extended handle)
    (hvac : ei.slots.val[slot.val]? = some 0#u32)
    (henv : EnvRep (EngineRd e) parent σ)
    (ha : ReadsVal (EngineRd e) value a)
    (h : (do
      let i4 ← p1.len + 1#u32
      let i5 ← p1.presence <<< 1#i32
      let envs ← alloc.vec.Vec.push e.s.envs
        { p1 with parent := parent, value := value, len := i4, frame_start := nbe.NONE,
                  base := base_id, presence := i5 ||| 1#u64, pruned := nbe.ROOT, pruned_before := nbe.ROOT }
      let ei1 ← nbe.env_index.EnvIndex.insert_at ei slot hash i3
      ok (i3, { e with s := { e.s with envs := envs, extended := ei1 } })) = ok (r, e')) :
    StoreExtends (EngineRd e) (EngineRd e') ∧
    EnvIndexReady e'.s.extended ∧
    EnvChainOK (EngineRd e') ∧
    ExtendedOK (EngineRd e') ∧
    EnvRep (EngineRd e') r (σ.push a) ∧
    e' = { e with s := { e.s with envs := e'.s.envs, frame_values := e'.s.frame_values,
                                  extended := e'.s.extended } } ∧
    ((EnvIndexHas e.s.extended r ∧
      (∀ e0, EnvIndexHas e'.s.extended e0 → EnvIndexHas e.s.extended e0) ∧
      e'.s.envs = e.s.envs ∧ e'.s.frame_values = e.s.frame_values ∧
      ∃ nd, (EngineRd e).envAt r = some nd ∧ nd.parent = parent ∧ nd.value = value) ∨
     ((EngineRd e).envAt r = none ∧
      (∀ e0, EnvIndexHas e'.s.extended e0 → e0 = r ∨ EnvIndexHas e.s.extended e0) ∧
      (∀ e0 nd, (EngineRd e').envAt e0 = some nd → e0 = r ∨ (EngineRd e).envAt e0 = some nd) ∧
      (∀ (e0 : nbe.EnvId) raw, e'.s.envs.val[e0.val]? = some raw →
        e.s.envs.val[e0.val]? = some raw ∨
        (raw.pruned = nbe.ROOT ∧ raw.pruned_before = nbe.ROOT ∧
          (raw.frame_start = nbe.NONE ∨ isDenseFrameWord raw.frame_start = true))) ∧
      (∀ j v, EnvHasCell (EngineRd e') r j v →
        (j = 0 ∧ v = value) ∨ ∃ k, j = k + 1 ∧ EnvHasCell (EngineRd e) parent k v) ∧
      ∃ nd, (EngineRd e').envAt r = some nd ∧ nd.parent = parent ∧ nd.value = value)) := by
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
  have hi4Val : i4.val = p1.len.val + 1 := by
    have := UScalar.add_equiv p1.len 1#u32
    rw [hi4] at this; exact this.2.1
  obtain ⟨i5, _, h⟩ := bind_eq_ok h
  obtain ⟨envs1, henvs1, h⟩ := bind_eq_ok h
  have henvs1Val : envs1.val = e.s.envs.val ++ [_] := vec_push_val henvs1
  obtain ⟨ei1, hei1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hready1, hentries⟩ := env_index_insert_spec hready hvac hei1
  have henvsExt : ∀ e0 x, (EngineRd e).envAt e0 = some x →
      (EngineRd { e with s := { e.s with envs := envs1, extended := ei1 } }).envAt e0 = some x := by
    intro e0 x hx
    simp only [Rd.envAt, Option.map_eq_some_iff] at hx ⊢
    obtain ⟨n, hn, rfl⟩ := hx
    have hlt : e0.val < e.s.envs.val.length := (List.getElem?_eq_some_iff.mp hn).1
    refine ⟨n, ?_, rfl⟩
    rw [henvs1Val, List.getElem?_append_left hlt]; exact hn
  have hstExt : StoreExtends (EngineRd e)
      (EngineRd { e with s := { e.s with envs := envs1, extended := ei1 } }) :=
    ⟨fun _ _ h => h, fun _ _ h => h, henvsExt, fun _ _ h => h, fun _ _ h => h,
     fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  have hnewAt : (EngineRd { e with s := { e.s with envs := envs1, extended := ei1 } }).envAt i3 =
      some ⟨parent, value, i4, p1.subst, nbe.NONE, base_id, i5 ||| 1#u64⟩ := by
    simp only [Rd.envAt]
    rw [henvs1Val, hi3Val, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have hp1At : (EngineRd e).envAt parent = some (Rd.EnvCore.ofNode p1) := by
    simp [Rd.envAt, hp1Get]
  have hpushAny : ∀ (R' : Rd), StoreExtends
      (EngineRd { e with s := { e.s with envs := envs1, extended := ei1 } }) R' →
      ∀ σ' a', EnvRep R' parent σ' → ReadsVal R' value a' → EnvRep R' i3 (σ'.push a') := by
    intro R' hx' σ' a' hσ' ha'
    obtain ⟨pn, hpn, hsub, hplen⟩ := hσ'.nodeOpt
    have hp1R' : R'.envAt parent = some (Rd.EnvCore.ofNode p1) := hx'.envs _ _ (henvsExt _ _ hp1At)
    rw [hp1R'] at hpn; cases hpn
    obtain ⟨g, cells⟩ := σ'
    simp only [CEnv.cells] at hplen
    change p1.len.val = cells.length at hplen
    exact .cons (hx'.envs _ _ hnewAt) rfl (by change i4.val = cells.length + 1; omega) hsub ha' hσ'
  have hch1 : EnvChainOK (EngineRd { e with s := { e.s with envs := envs1, extended := ei1 } }) := by
    intro e0 nd he0 hf0 hl0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he0
    obtain ⟨raw, hraw, rfl⟩ := he0
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < e.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      obtain ⟨bn0, hbn0, h1, h2, h3⟩ := hch e0 (Rd.EnvCore.ofNode raw) (by simp [Rd.envAt, hraw]) hf0 hl0
      refine ⟨bn0, henvsExt _ _ hbn0, h1, h2, ?_⟩
      rcases h3 with h3l | ⟨pn0, hpn0, h4, h5, h6, h7⟩
      · exact .inl h3l
      · exact .inr ⟨pn0, henvsExt _ _ hpn0, h4, h5, h6, h7⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
      have h0 : e0.val - e.s.envs.val.length = 0 := by
        have hlen := (List.getElem?_eq_some_iff.mp hraw).1
        simp only [List.length_singleton] at hlen; omega
      rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
      subst hraw
      refine ⟨bn, henvsExt _ _ hbnGet, ?_, ?_, ?_⟩
      · rcases hbaseChoice with ⟨rfl, _⟩ | ⟨_, _, _, hltp, _⟩
        · rw [hp1At] at hbnGet; cases hbnGet; change p1.len.val < i4.val; omega
        · change bn.len.val < i4.val; omega
      · rcases hbaseChoice with ⟨rfl, hbr⟩ | ⟨_, _, _, _, hbr⟩
        · rw [hp1At] at hbnGet; cases hbnGet; exact hbr
        · exact hbr
      · rcases hbaseChoice with ⟨rfl, _⟩ | ⟨hpf, _, rfl, hltp, _⟩
        · rw [hp1At] at hbnGet; cases hbnGet
          exact .inl ⟨rfl, by change p1.len.val + 1 = i4.val; omega⟩
        · exact .inr ⟨Rd.EnvCore.ofNode p1, henvsExt _ _ hp1At, hpf, hltp,
            by change p1.len.val + 1 = i4.val; omega, rfl⟩
  have hext1 : ExtendedOK (EngineRd { e with s := { e.s with envs := envs1, extended := ei1 } }) := by
    intro e0 he0
    rcases hentries e0 he0 with hold | rfl
    · obtain ⟨nd, hnd, hp⟩ := hext0 e0 (hsub e0 hold)
      exact ⟨nd, henvsExt _ _ hnd, fun R' hx' => hp R' (hstExt.trans hx')⟩
    · exact ⟨_, hnewAt, hpushAny⟩
  have hnewAtOnly : ∀ e0 nd,
      (EngineRd { e with s := { e.s with envs := envs1, extended := ei1 } }).envAt e0 = some nd →
      e0 = i3 ∨ (EngineRd e).envAt e0 = some nd := by
    intro e0 nd he0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he0
    obtain ⟨raw, hraw, rfl⟩ := he0
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < e.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      exact .inr (by simp [Rd.envAt, hraw])
    · have hlen := (List.getElem?_eq_some_iff.mp hraw).1
      simp only [List.length_append, List.length_singleton] at hlen
      exact .inl (UScalar.eq_of_val_eq (by omega))
  have hnewCell : ∀ j v,
      EnvHasCell (EngineRd { e with s := { e.s with envs := envs1, extended := ei1 } }) i3 j v →
      (j = 0 ∧ v = value) ∨ ∃ k, j = k + 1 ∧ EnvHasCell (EngineRd e) parent k v := by
    intro j v hc
    cases hc with
    | consZero he0 _ _ =>
      rw [hnewAt] at he0; cases he0; exact .inl ⟨rfl, rfl⟩
    | consSucc he0 _ _ hpar =>
      rw [hnewAt] at he0; cases he0
      exact .inr ⟨_, rfl, hpar.back_of_envRep hstExt henv⟩
    | dense he0 hf _ _ _ => rw [hnewAt] at he0; cases he0; exact absurd rfl hf
    | frame he0 hf _ _ _ _ _ => rw [hnewAt] at he0; cases he0; exact absurd rfl hf
    | chain he0 hf _ _ _ _ _ => rw [hnewAt] at he0; cases he0; exact absurd rfl hf
  exact ⟨hstExt, hready1, hch1, hext1, hpushAny _ (.refl _) σ a (henv.mono hstExt) (ha.mono hstExt), rfl,
    .inr ⟨by simp [Rd.envAt, List.getElem?_eq_none (by omega : e.s.envs.val.length ≤ i3.val)],
      fun e0 he0 => by rcases hentries e0 he0 with hold | rfl; exact .inr (hsub e0 hold); exact .inl rfl,
      hnewAtOnly,
      fun e0 raw hraw => by
        change envs1.val[e0.val]? = some raw at hraw
        rw [henvs1Val] at hraw
        by_cases hlt : e0.val < e.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw; exact .inl hraw
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
          have hlen := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_singleton] at hlen
          have h0 : e0.val - e.s.envs.val.length = 0 := by omega
          rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
          subst hraw; exact .inr ⟨rfl, rfl, .inl rfl⟩,
      hnewCell, _, hnewAt, rfl, rfl⟩⟩

/-- `nbe.Engine.extend` interns `(parent, value)` into `s.envs`, creating either
a `cons` node or a dense-collapsed frame, while preserving `StoreExtends`,
`EnvIndexReady`, `EnvChainOK`, `ExtendedOK`, and reading as `σ.push a`. -/
theorem extend_spec {e e' : nbe.Engine} {parent r : nbe.EnvId} {value : nbe.V}
    {σ : CEnv} {a : CVal}
    (hready : EnvIndexReady e.s.extended)
    (hch : EnvChainOK (EngineRd e))
    (hext0 : ExtendedOK (EngineRd e))
    (henv : EnvRep (EngineRd e) parent σ)
    (ha : ReadsVal (EngineRd e) value a)
    (h : nbe.Engine.extend e parent value = ok (r, e')) :
    StoreExtends (EngineRd e) (EngineRd e') ∧
    EnvIndexReady e'.s.extended ∧
    EnvChainOK (EngineRd e') ∧
    ExtendedOK (EngineRd e') ∧
    EnvRep (EngineRd e') r (σ.push a) ∧
    e' = { e with s := { e.s with envs := e'.s.envs, frame_values := e'.s.frame_values,
                                  extended := e'.s.extended } } ∧
    ((EnvIndexHas e.s.extended r ∧
      (∀ e0, EnvIndexHas e'.s.extended e0 → EnvIndexHas e.s.extended e0) ∧
      e'.s.envs = e.s.envs ∧ e'.s.frame_values = e.s.frame_values ∧
      ∃ nd, (EngineRd e).envAt r = some nd ∧ nd.parent = parent ∧ nd.value = value) ∨
     ((EngineRd e).envAt r = none ∧
      (∀ e0, EnvIndexHas e'.s.extended e0 → e0 = r ∨ EnvIndexHas e.s.extended e0) ∧
      (∀ e0 nd, (EngineRd e').envAt e0 = some nd → e0 = r ∨ (EngineRd e).envAt e0 = some nd) ∧
      (∀ (e0 : nbe.EnvId) raw, e'.s.envs.val[e0.val]? = some raw →
        e.s.envs.val[e0.val]? = some raw ∨
        (raw.pruned = nbe.ROOT ∧ raw.pruned_before = nbe.ROOT ∧
          (raw.frame_start = nbe.NONE ∨ isDenseFrameWord raw.frame_start = true))) ∧
      (∀ j v, EnvHasCell (EngineRd e') r j v →
        (j = 0 ∧ v = value) ∨ ∃ k, j = k + 1 ∧ EnvHasCell (EngineRd e) parent k v) ∧
      ∃ nd, (EngineRd e').envAt r = some nd ∧ nd.parent = parent ∧ nd.value = value)) := by
  unfold nbe.Engine.extend at h
  obtain ⟨hash, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨p, ei⟩, hprobe, h⟩ := bind_eq_ok h
  obtain ⟨hready1, hsub, hres⟩ := env_index_probe_spec _ _ hready hprobe
  cases p with
  | Found foundId =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hstExt : StoreExtends (EngineRd e) (EngineRd { e with s := { e.s with extended := ei } }) :=
      StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨raw, hraw, hparEq, hvalEq⟩ := extend_index_match hres.2
    obtain ⟨nd, hnd, hpush⟩ := hext0 foundId (hsub foundId hres.1)
    have hndEq : nd = Rd.EnvCore.ofNode raw := by
      have : (EngineRd e).envAt foundId = some (Rd.EnvCore.ofNode raw) := by simp [Rd.envAt, hraw]
      rw [this] at hnd; exact Option.some.inj hnd.symm
    have hparNd : nd.parent = parent := by rw [hndEq]; exact hparEq
    have hvalNd : nd.value = value := by rw [hndEq]; exact hvalEq
    have hrep := hpush (EngineRd { e with s := { e.s with extended := ei } }) hstExt σ a
      (hparNd ▸ henv.mono hstExt) (hvalNd ▸ ha.mono hstExt)
    exact ⟨hstExt, hready1, hch.mono_same_envs rfl, hext0.mono hstExt hsub, hrep, rfl,
      .inl ⟨hsub foundId hres.1, hsub, rfl, rfl, nd, hnd, hparNd, hvalNd⟩⟩
  | Vacant slot =>
    simp only [lift, bind_ok] at h
    obtain ⟨p1, hp1, h⟩ := bind_eq_ok h
    rw [alloc.vec.Vec.index_slice_index] at hp1
    unfold alloc.vec.Vec.index_usize at hp1
    split at hp1
    · simp at hp1
    · rename_i hp1Get
      cases Result.ok_injective hp1
      rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hp1Get
      have hp1At : (EngineRd e).envAt parent = some (Rd.EnvCore.ofNode p1) := by
        simp [Rd.envAt, hp1Get]
      obtain ⟨base_id, hbaseDef, h⟩ := bind_eq_ok h
      obtain ⟨base_node, hbnCall, h⟩ := bind_eq_ok h
      rw [alloc.vec.Vec.index_slice_index] at hbnCall
      unfold alloc.vec.Vec.index_usize at hbnCall
      split at hbnCall
      · simp at hbnCall
      · rename_i hbnGet
        cases Result.ok_injective hbnCall
        rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hbnGet
        have hbnAt : (EngineRd e).envAt base_id = some (Rd.EnvCore.ofNode base_node) := by
          simp [Rd.envAt, hbnGet]
        have hbaseChoice : (base_id = parent ∧ (p1.len = 0#u32 ∨ p1.frame_start ≠ nbe.NONE)) ∨
            (p1.frame_start = nbe.NONE ∧ p1.len ≠ 0#u32 ∧ base_id = p1.base ∧
             base_node.len.val < p1.len.val ∧ (base_node.len = 0#u32 ∨ base_node.frame_start ≠ nbe.NONE)) := by
          by_cases hpf : p1.frame_start = nbe.NONE
          · simp only [hpf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbaseDef
            by_cases hpl : p1.len = 0#u32
            · simp only [hpl, ↓reduceIte] at hbaseDef
              exact .inl ⟨(Result.ok_injective hbaseDef).symm, .inl hpl⟩
            · simp only [hpl, ↓reduceIte] at hbaseDef
              have hbeq : base_id = p1.base := (Result.ok_injective hbaseDef).symm
              obtain ⟨bn0, hbn0, hlt0, hbf0, _⟩ := hch parent (Rd.EnvCore.ofNode p1) hp1At hpf hpl
              change (EngineRd e).envAt p1.base = some bn0 at hbn0
              rw [← hbeq, hbnAt] at hbn0; cases hbn0
              exact .inr ⟨hpf, hpl, hbeq, hlt0, hbf0⟩
          · simp only [bne_iff_ne, ne_eq, hpf, not_false_eq_true, ↓reduceIte] at hbaseDef
            exact .inl ⟨(Result.ok_injective hbaseDef).symm, .inr hpf⟩
        obtain ⟨run, hrun, h⟩ := bind_eq_ok h
        have hrunVal : run.val = p1.len.val - base_node.len.val := by
          change UScalar.sub p1.len base_node.len = ok run at hrun
          unfold UScalar.sub at hrun
          split at hrun
          · simp at hrun
          · cases Result.ok_injective hrun
            have hb : p1.len.val < 2 ^ 32 := p1.len.hBounds
            change (p1.len.val - base_node.len.val) % 2 ^ 32 = p1.len.val - base_node.len.val
            exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        have hi3Val : i3.val = e.s.envs.val.length := (nbe_id_spec hi3).1
        split at h
        · rename_i hrunGe
          have hrun63 : 63 ≤ run.val := hrunGe
          have hnotBaseParent : ¬ (base_id = parent ∧ (p1.len = 0#u32 ∨ p1.frame_start ≠ nbe.NONE)) := by
            rintro ⟨rfl, _⟩
            have hlenEq := congrArg Rd.EnvCore.len (Option.some.inj (hp1At.symm.trans hbnAt))
            change p1.len = base_node.len at hlenEq
            rw [hlenEq] at hrunVal; omega
          have hchainP1 : p1.frame_start = nbe.NONE ∧ p1.len ≠ 0#u32 ∧ base_id = p1.base ∧
              base_node.len.val < p1.len.val ∧
              (base_node.len = 0#u32 ∨ base_node.frame_start ≠ nbe.NONE) := by
            rcases hbaseChoice with hbad | hgood
            · exact absurd hbad hnotBaseParent
            · exact hgood
          obtain ⟨sumVal, hsum, h⟩ := bind_eq_ok h
          cases sumVal with
          | inr pair =>
            have hpEq : pair = (r, e') := Result.ok_injective h
            subst hpEq
            split at hsum
            · cases Result.ok_injective hsum
            · obtain ⟨bDense, hbDense, hsum⟩ := bind_eq_ok hsum
              split at hsum
              · cases Result.ok_injective hsum
              · -- `Sum.inr` cons branch!
                obtain ⟨i4, hi4, hsum⟩ := bind_eq_ok hsum
                obtain ⟨i5, hi5, hsum⟩ := bind_eq_ok hsum
                obtain ⟨envs1, henvs1, hsum⟩ := bind_eq_ok hsum
                obtain ⟨ei1, hei1, hsum⟩ := bind_eq_ok hsum
                have hpair := Sum.inr.inj (Result.ok_injective hsum)
                exact extend_cons_finish hp1Get hi3Val hbnAt hbaseChoice hch hext0 hready1 hsub hres henv ha
                  (by rw [hi4, bind_ok, hi5, bind_ok, henvs1, bind_ok, hei1, bind_ok, hpair])
          | inl _ =>
            have hbaseDenseOrZero : base_node.len = 0#u32 ∨ isDenseFrameWord base_node.frame_start = true := by
              split at hsum
              · rename_i h0; exact .inl h0
              · obtain ⟨bDense, hbDense, hsum⟩ := bind_eq_ok hsum
                split at hsum
                · rename_i hbt; exact .inr ((is_dense_frame_spec hbDense).symm.trans hbt)
                · obtain ⟨_, _, hsum⟩ := bind_eq_ok hsum
                  obtain ⟨_, _, hsum⟩ := bind_eq_ok hsum
                  obtain ⟨_, _, hsum⟩ := bind_eq_ok hsum
                  obtain ⟨_, _, hsum⟩ := bind_eq_ok hsum
                  cases Result.ok_injective hsum
            obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
            have hi6Val : i6.val = p1.len.val + 1 := by
              have := UScalar.add_equiv (UScalar.cast .Usize p1.len) 1#usize
              rw [hi6] at this; simpa [cast_u32_usize_val] using this.2.1
            obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
            rw [dense_frame_val] at hi8; cases Result.ok_injective hi8
            split at h
            · rename_i hfits
              have hfitsNat : e.s.frame_values.val.length + (p1.len.val + 1) < DENSE_FRAME_MASK.val := by
                have hsat : (core.num.Usize.saturating_add (alloc.vec.Vec.len e.s.frame_values) i6).val =
                    min (e.s.frame_values.val.length + i6.val) (UScalar.max .Usize) := by
                  unfold core.num.Usize.saturating_add UScalar.saturating_add
                  simp only [alloc.vec.Vec.len]
                  change (min (UScalar.max .Usize) (e.s.frame_values.val.length + i6.val)) %
                    2 ^ UScalarTy.Usize.numBits =
                    min (e.s.frame_values.val.length + i6.val) (UScalar.max .Usize)
                  rw [Nat.min_comm]
                  have hle : min (e.s.frame_values.val.length + i6.val) (UScalar.max .Usize) ≤
                      UScalar.max .Usize := Nat.min_le_right _ _
                  have hltPow : UScalar.max .Usize < 2 ^ UScalarTy.Usize.numBits := by
                    simp only [UScalar.max]
                    have := Nat.two_pow_pos UScalarTy.Usize.numBits
                    omega
                  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hltPow)
                have hfits' : (core.num.Usize.saturating_add (alloc.vec.Vec.len e.s.frame_values) i6).val <
                    DENSE_FRAME_MASK.val := by
                  simpa [cast_u32_usize_val] using hfits
                rw [hsat, hi6Val] at hfits'
                have hmax : DENSE_FRAME_MASK.val ≤ UScalar.max .Usize := by
                  have h1 : DENSE_FRAME_MASK.val = 2147483648 := rfl
                  scalar_tac
                omega
              obtain ⟨start, hstart, h⟩ := bind_eq_ok h
              obtain ⟨hstartVal, _⟩ := frame_id_spec hstart
              have hstartLen : start.val = e.s.frame_values.val.length := by
                simpa [alloc.vec.Vec.len] using hstartVal
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
              have hv0Val : v0.val = e.s.frame_values.val := by
                unfold alloc.vec.Vec.reserve at hv0
                obtain ⟨_, _, hv0⟩ := bind_eq_ok hv0
                dsimp only at hv0
                split at hv0
                · cases Result.ok_injective hv0; rfl
                · simp at hv0
              obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
              have hv1Val : v1.val = e.s.frame_values.val ++ [value] := by
                rw [vec_push_val hv1, hv0Val]
              obtain ⟨s1, hs1Loop, h⟩ := bind_eq_ok h
              have hs1Ch0 : EnvChainOK ⟨{ e.s with frame_values := v1, extended := ei }, e.env⟩ :=
                hch.mono_same_envs rfl
              obtain ⟨vsMid, hvsMidLen, hs1Eq, hs1Fv, hmidRep⟩ :=
                extend_loop_spec run.val { start := 0#u32, «end» := run }
                  { e.s with frame_values := v1, extended := ei } s1 parent (Rd.EnvCore.ofNode p1)
                  (by simp) hs1Ch0 hbnAt hp1At
                  (fun h0 => by omega)
                  (fun _ => ⟨hchainP1.1, by change p1.len.val = base_node.len.val + run.val; omega, hchainP1.2.2.1.symm⟩)
                  hs1Loop
              have hdenseWord := dense_word_or_props (start := start) (by omega)
              have hs1Envs : s1.envs = e.s.envs := by rw [hs1Eq]
              have hs1Ext : s1.extended = ei := by rw [hs1Eq]
              -- Build dense frame finish uniformly for `base_node.len > 0` vs `base_node.len = 0`!
              split at h
              · rename_i hbnPos
                have hbnGt0 : 0 < base_node.len.val := hbnPos
                have hbnDense : isDenseFrameWord base_node.frame_start = true := by
                  rcases hbaseDenseOrZero with h0 | hd
                  · rw [h0] at hbnGt0; cases hbnGt0
                  · exact hd
                obtain ⟨i15, hi15, h⟩ := bind_eq_ok h
                have hi15Val : i15.val = (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val + base_node.len.val := by
                  have := UScalar.add_equiv
                    (UScalar.cast .Usize (base_node.frame_start &&& ~~~DENSE_FRAME_MASK))
                    (UScalar.cast .Usize base_node.len)
                  rw [hi15] at this; simpa [cast_u32_usize_val] using this.2.1
                obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
                obtain ⟨_, hbound15, hv2Val⟩ := vec_extend_from_within_v hv2
                obtain ⟨i16, hi16, h⟩ := bind_eq_ok h
                have hi16Val : i16.val = p1.len.val + 1 := by
                  have := UScalar.add_equiv p1.len 1#u32
                  rw [hi16] at this; exact this.2.1
                obtain ⟨envs1, henvs1, h⟩ := bind_eq_ok h
                have henvs1Val := vec_push_val henvs1
                rw [hs1Envs] at henvs1Val
                obtain ⟨ei1, hei1, h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                rw [hs1Ext] at hei1
                obtain ⟨hready2, hentries⟩ := env_index_insert_spec hready1 hres hei1
                have he'Eq : ({ e with s := { s1 with envs := envs1, frame_values := v2, extended := ei1 } } : nbe.Engine) =
                    { e with s := { e.s with envs := envs1, frame_values := v2, extended := ei1 } } := by
                  rw [hs1Eq]
                have hfvTotal : v2.val = e.s.frame_values.val ++ (value :: vsMid) ++
                    ((s1.frame_values.val.drop
                      (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val).take
                      (i15.val - (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val)) := by
                  rw [hv2Val]
                  simp [hs1Fv, hv1Val, List.append_assoc]
                have henvsExt : ∀ e0 x, (EngineRd e).envAt e0 = some x →
                    (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := ei1 } }).envAt e0 = some x := by
                  intro e0 x hx
                  rw [he'Eq]
                  simp only [Rd.envAt, Option.map_eq_some_iff] at hx ⊢
                  obtain ⟨n, hn, rfl⟩ := hx
                  have hlt : e0.val < e.s.envs.val.length := (List.getElem?_eq_some_iff.mp hn).1
                  refine ⟨n, ?_, rfl⟩
                  rw [henvs1Val, List.getElem?_append_left hlt]; exact hn
                have hfvExt : ∀ (j : Nat) x, e.s.frame_values.val[j]? = some x → v2.val[j]? = some x := by
                  intro j x hj
                  have hlt : j < e.s.frame_values.val.length := (List.getElem?_eq_some_iff.mp hj).1
                  rw [hfvTotal, List.append_assoc, List.getElem?_append_left hlt]; exact hj
                have hstExt : StoreExtends (EngineRd e)
                    (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := ei1 } }) := by
                  rw [he'Eq]
                  exact ⟨fun _ _ h => h, fun _ _ h => h,
                    fun e0 x hx => by rw [← he'Eq]; exact henvsExt e0 x hx,
                    fun _ _ h => h, fun _ _ h => h, hfvExt,
                    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
                have hnewAt : (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := ei1 } }).envAt i3 =
                    some ⟨parent, value, i16, p1.subst, start ||| DENSE_FRAME_MASK, i3, scope_backend.ALL_VARIABLES⟩ := by
                  rw [he'Eq]; simp only [Rd.envAt]
                  rw [henvs1Val, hi3Val, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                have hpushAny : ∀ (R' : Rd), StoreExtends
                    (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := ei1 } }) R' →
                    ∀ σ' a', EnvRep R' parent σ' → ReadsVal R' value a' → EnvRep R' i3 (σ'.push a') := by
                  intro R' hx' σ' a' hσ' ha'
                  obtain ⟨pn, hpn, hsub, _⟩ := hσ'.nodeOpt
                  have hp1R' : R'.envAt parent = some (Rd.EnvCore.ofNode p1) := hx'.envs _ _ (henvsExt _ _ hp1At)
                  rw [hp1R'] at hpn; cases hpn
                  have henvsForMid : ∀ e0 x, (⟨{ e.s with frame_values := v1, extended := ei }, e.env⟩ : Rd).envAt e0 = some x →
                      R'.envAt e0 = some x := fun e0 x hx => hx'.envs _ _ (henvsExt _ _ hx)
                  obtain ⟨_, _, hmidRepR'⟩ := hmidRep R' henvsForMid
                  obtain ⟨valsMid, g0, tail, hvalsMidLen, hcellsEq, hreadsMid, hbaseRep⟩ :=
                    hmidRepR' σ' hσ'
                  have hbnR' : R'.envAt base_id = some (Rd.EnvCore.ofNode base_node) :=
                    hx'.envs _ _ (henvsExt _ _ hbnAt)
                  cases hbaseRep with
                  | root he _ hl _ =>
                    rw [hbnR'] at he; cases he
                    change base_node.len = 0#u32 at hl; rw [hl] at hbnGt0; cases hbnGt0
                  | cons he hf _ _ _ _ =>
                    rw [hbnR'] at he; cases he
                    change base_node.frame_start = nbe.NONE at hf
                    simp [isDenseFrameWord, hf] at hbnDense
                  | frame he _ hd _ _ _ _ _ _ _ _ =>
                    rw [hbnR'] at he; cases he
                    change isDenseFrameWord base_node.frame_start = false at hd
                    rw [hbnDense] at hd; cases hd
                  | chain he _ hd _ _ _ _ _ _ _ _ _ _ =>
                    rw [hbnR'] at he; cases he
                    change isDenseFrameWord base_node.frame_start = false at hd
                    rw [hbnDense] at hd; cases hd
                  | @dense _ _ _ vsBase valsBase he _ _ hgeBase _ hvsBaseLen hlenBase hvalsBase hreadsBase =>
                    rw [hbnR'] at he; cases he
                    change vsBase.length = base_node.len.val at hvsBaseLen
                    have hbstartEq : (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val =
                        base_node.frame_start.val - DENSE_FRAME_MASK.val :=
                      dense_word_clear_mask hgeBase
                    have hbaseSliceLen : ((s1.frame_values.val.drop
                        (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val).take
                        (i15.val - (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val)).length = base_node.len.val := by
                      rw [List.length_take, List.length_drop]; omega
                    have hbaseSliceAt : ∀ (j : Nat) (hj : j < base_node.len.val),
                        ((s1.frame_values.val.drop
                          (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val).take
                          (i15.val - (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val))[j]? =
                        some (vsBase[j]'(by omega)) := by
                      intro j hj
                      rw [List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]
                      have hR'val : denseFrameValue R'.s base_node.frame_start j = some (vsBase[j]'(by omega)) :=
                        hvalsBase j (by omega)
                      have hltS1 : (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val + j < s1.frame_values.val.length := by
                        omega
                      have hs1Some : s1.frame_values.val[(base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val + j]? =
                          some (s1.frame_values.val[(base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val + j]'hltS1) :=
                        List.getElem?_eq_getElem hltS1
                      have hv2At : v2.val[(base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val + j]? =
                          some (s1.frame_values.val[(base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val + j]'hltS1) := by
                        rw [hv2Val, List.getElem?_append_left hltS1]; exact hs1Some
                      have hR'At : R'.s.frame_values.val[(base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val + j]? =
                          some (s1.frame_values.val[(base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val + j]'hltS1) :=
                        hx'.frame_values _ _ hv2At
                      simp only [denseFrameValue] at hR'val
                      rw [← hbstartEq] at hR'val
                      rw [hR'val] at hR'At
                      exact congrArg some (Option.some.inj hR'At).symm
                    let vsAll : List nbe.V := (value :: vsMid) ++ vsBase
                    let valsAll : List CVal := (a' :: valsMid) ++ valsBase
                    have hvsAllLen : vsAll.length = i16.val := by
                      simp only [vsAll, List.length_append, List.length_cons, hvsMidLen, hvsBaseLen]; omega
                    have hvalsAllLen : vsAll.length = valsAll.length := by
                      simp only [vsAll, valsAll, List.length_append, List.length_cons, hvsMidLen, hvalsMidLen, hlenBase]
                    have hσPushEq : σ'.push a' = .mk σ'.substOpt (valsAll.map some) := by
                      obtain ⟨fσ, cellsσ⟩ := σ'
                      change CEnv.mk fσ (some a' :: cellsσ) = CEnv.mk fσ (((a' :: valsMid) ++ valsBase).map some)
                      simp only [CEnv.cells] at hcellsEq
                      rw [hcellsEq, List.map_append, List.map_cons, List.cons_append]
                    rw [hσPushEq]
                    refine .dense (hx'.envs _ _ hnewAt) hdenseWord.1 hdenseWord.2.1 hdenseWord.2.2.1
                      hsub hvsAllLen hvalsAllLen ?_ ?_
                    · intro j hj
                      apply hx'.frame_values
                      change v2.val[((start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val) + j]? = some (vsAll[j]'hj)
                      rw [hdenseWord.2.2.2, hstartLen, hfvTotal, List.append_assoc,
                        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                      by_cases hjMid : j < (value :: vsMid).length
                      · rw [List.getElem?_append_left hjMid]
                        have hj1 : j < (value :: vsMid).length := hjMid
                        rw [List.getElem?_eq_getElem hj1]
                        congr 1
                        exact (List.getElem_append_left hj1).symm
                      · rw [List.getElem?_append_right (Nat.le_of_not_lt hjMid)]
                        have hj2 : j - (value :: vsMid).length < base_node.len.val := by
                          have h1 : vsAll.length = (value :: vsMid).length + base_node.len.val := by
                            simp only [vsAll, List.length_append, hvsBaseLen]
                          omega
                        have heq := hbaseSliceAt (j - (value :: vsMid).length) hj2
                        rw [heq]; congr 1
                        exact (List.getElem_append_right (Nat.le_of_not_lt hjMid)).symm
                    · intro j hj
                      cases j with
                      | zero => exact ha'
                      | succ j =>
                        by_cases hjMid : j < vsMid.length
                        · have h1 : vsAll[j + 1]'hj = vsMid[j]'hjMid := by
                            simp only [vsAll, List.cons_append, List.getElem_cons_succ]
                            exact List.getElem_append_left hjMid
                          have h2 : valsAll[j + 1]'(hvalsAllLen ▸ hj) = valsMid[j]'(by omega) := by
                            simp only [valsAll, List.cons_append, List.getElem_cons_succ]
                            exact List.getElem_append_left (by omega)
                          rw [h1, h2]
                          exact hreadsMid j hjMid (by omega)
                        · have h1 : vsAll[j + 1]'hj = vsBase[j - vsMid.length]'(by
                              simp only [vsAll, List.length_cons, List.length_append] at hj; omega) := by
                            simp only [vsAll, List.cons_append, List.getElem_cons_succ]
                            exact List.getElem_append_right (Nat.le_of_not_lt hjMid)
                          have h2 : valsAll[j + 1]'(hvalsAllLen ▸ hj) = valsBase[j - vsMid.length]'(by
                              simp only [vsAll, List.length_cons, List.length_append, hvsMidLen, hvsBaseLen] at hj
                              omega) := by
                            simp only [valsAll, List.cons_append, List.getElem_cons_succ]
                            have hge : valsMid.length ≤ j := by omega
                            simpa [hvsMidLen, hvalsMidLen] using List.getElem_append_right hge
                          rw [h1, h2]
                          exact hreadsBase (j - vsMid.length) (by
                            simp only [vsAll, List.length_cons, List.length_append] at hj; omega)
                have hch2 : EnvChainOK (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := ei1 } }) := by
                  intro e0 nd he0 hf0 hl0
                  rw [he'Eq] at he0
                  simp only [Rd.envAt, Option.map_eq_some_iff] at he0
                  obtain ⟨raw, hraw, rfl⟩ := he0
                  rw [henvs1Val] at hraw
                  by_cases hlt : e0.val < e.s.envs.val.length
                  · rw [List.getElem?_append_left hlt] at hraw
                    obtain ⟨bn0, hbn0, h1, h2, h3⟩ := hch e0 (Rd.EnvCore.ofNode raw) (by simp [Rd.envAt, hraw]) hf0 hl0
                    refine ⟨bn0, henvsExt _ _ hbn0, h1, h2, ?_⟩
                    rcases h3 with h3l | ⟨pn0, hpn0, h4, h5, h6, h7⟩
                    · exact .inl h3l
                    · exact .inr ⟨pn0, henvsExt _ _ hpn0, h4, h5, h6, h7⟩
                  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
                    have h0 : e0.val - e.s.envs.val.length = 0 := by
                      have hlen := (List.getElem?_eq_some_iff.mp hraw).1
                      simp only [List.length_singleton] at hlen; omega
                    rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
                    subst hraw
                    exact absurd hf0 hdenseWord.1
                have hext2 : ExtendedOK (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := ei1 } }) := by
                  intro e0 he0
                  rcases hentries e0 he0 with hold | rfl
                  · obtain ⟨nd, hnd, hp⟩ := hext0 e0 (hsub e0 hold)
                    exact ⟨nd, henvsExt _ _ hnd, fun R' hx' => hp R' (hstExt.trans hx')⟩
                  · exact ⟨_, hnewAt, hpushAny⟩
                have hnewAtOnly : ∀ e0 nd,
                    (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := ei1 } }).envAt e0 = some nd →
                    e0 = i3 ∨ (EngineRd e).envAt e0 = some nd := by
                  intro e0 nd he0
                  rw [he'Eq] at he0
                  simp only [Rd.envAt, Option.map_eq_some_iff] at he0
                  obtain ⟨raw, hraw, rfl⟩ := he0
                  rw [henvs1Val] at hraw
                  by_cases hlt : e0.val < e.s.envs.val.length
                  · rw [List.getElem?_append_left hlt] at hraw
                    exact .inr (by simp [Rd.envAt, hraw])
                  · have hlen := (List.getElem?_eq_some_iff.mp hraw).1
                    simp only [List.length_append, List.length_singleton] at hlen
                    exact .inl (UScalar.eq_of_val_eq (by omega))
                have hnewCell : ∀ j v,
                    EnvHasCell (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := ei1 } }) i3 j v →
                    (j = 0 ∧ v = value) ∨ ∃ k, j = k + 1 ∧ EnvHasCell (EngineRd e) parent k v := by
                  intro j v hc
                  cases hc with
                  | consZero he0 hf _ => rw [hnewAt] at he0; cases he0; exact absurd hf hdenseWord.1
                  | consSucc he0 hf _ _ => rw [hnewAt] at he0; cases he0; exact absurd hf hdenseWord.1
                  | frame he0 _ hd _ _ _ _ =>
                    rw [hnewAt] at he0; cases he0
                    have hd' := hdenseWord.2.1; rw [hd'] at hd; cases hd
                  | chain he0 _ hd _ _ _ _ =>
                    rw [hnewAt] at he0; cases he0
                    have hd' := hdenseWord.2.1; rw [hd'] at hd; cases hd
                  | dense he0 _ _ hltJ hfvJ =>
                    rw [hnewAt] at he0; cases he0
                    change j < i16.val at hltJ
                    change v2.val[((start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val) + j]? = some v at hfvJ
                    rw [hdenseWord.2.2.2, hstartLen, hfvTotal, List.append_assoc,
                      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hfvJ
                    obtain ⟨hmidCellE, hmidLiftE, hmidRepE⟩ := hmidRep (EngineRd e) (fun _ _ hx => hx)
                    cases j with
                    | zero =>
                      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hfvJ
                      exact .inl ⟨rfl, hfvJ.symm⟩
                    | succ j =>
                      refine .inr ⟨j, rfl, ?_⟩
                      simp only [List.cons_append, List.getElem?_cons_succ] at hfvJ
                      by_cases hjMid : j < vsMid.length
                      · rw [List.getElem?_append_left hjMid] at hfvJ
                        exact hmidCellE j v hfvJ
                      · rw [List.getElem?_append_right (Nat.le_of_not_lt hjMid)] at hfvJ
                        obtain ⟨_, _, _, _, _, _, hbaseRepE⟩ := hmidRepE σ henv
                        cases hbaseRepE with
                        | root heB _ hlB _ =>
                          rw [hbnAt] at heB; cases heB
                          change base_node.len = 0#u32 at hlB; rw [hlB] at hbnGt0; cases hbnGt0
                        | cons heB hfB _ _ _ _ =>
                          rw [hbnAt] at heB; cases heB
                          change base_node.frame_start = nbe.NONE at hfB
                          simp [isDenseFrameWord, hfB] at hbnDense
                        | frame heB _ hdB _ _ _ _ _ _ _ _ =>
                          rw [hbnAt] at heB; cases heB
                          change isDenseFrameWord base_node.frame_start = false at hdB
                          rw [hbnDense] at hdB; cases hdB
                        | chain heB _ hdB _ _ _ _ _ _ _ _ _ _ =>
                          rw [hbnAt] at heB; cases heB
                          change isDenseFrameWord base_node.frame_start = false at hdB
                          rw [hbnDense] at hdB; cases hdB
                        | @dense _ _ _ vsBase _ heB hfB _ hgeBase _ hvsBaseLen _ hfvBase _ =>
                          rw [hbnAt] at heB; cases heB
                          change vsBase.length = base_node.len.val at hvsBaseLen
                          have hbstartEq : (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val =
                              base_node.frame_start.val - DENSE_FRAME_MASK.val :=
                            dense_word_clear_mask hgeBase
                          have hjBase : j - vsMid.length < base_node.len.val := by omega
                          have hltDrop : (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val + (j - vsMid.length) <
                              s1.frame_values.val.length := by omega
                          rw [List.getElem?_eq_getElem (by rw [List.length_take, List.length_drop]; omega),
                            List.getElem_take, List.getElem_drop, Option.some.injEq] at hfvJ
                          have hfvE : denseFrameValue e.s base_node.frame_start (j - vsMid.length) =
                              some (vsBase[j - vsMid.length]'(by omega)) :=
                            hfvBase (j - vsMid.length) (by omega)
                          have hfvS1 : s1.frame_values.val[(base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val + (j - vsMid.length)]? =
                              some (vsBase[j - vsMid.length]'(by omega)) := by
                            simp only [denseFrameValue] at hfvE
                            rw [← hbstartEq] at hfvE
                            have hltE : (base_node.frame_start &&& ~~~DENSE_FRAME_MASK).val + (j - vsMid.length) <
                                e.s.frame_values.val.length := (List.getElem?_eq_some_iff.mp hfvE).1
                            rw [hs1Fv, hv1Val, List.append_assoc, List.getElem?_append_left hltE]
                            exact hfvE
                          rw [List.getElem?_eq_getElem hltDrop, Option.some.injEq] at hfvS1
                          have hvEq : v = vsBase[j - vsMid.length]'(by omega) := hfvJ.symm.trans hfvS1
                          have hbaseCell : EnvHasCell (EngineRd e) base_id (j - vsMid.length) v :=
                            .dense hbnAt hfB hbnDense hjBase (hvEq ▸ hfvE)
                          have hparCell := hmidLiftE (j - vsMid.length) v hbaseCell
                          have hjEq : j - vsMid.length + run.val = j := by omega
                          rwa [hjEq] at hparCell
                exact ⟨hstExt, hready2, hch2, hext2,
                  hpushAny _ (.refl _) σ a (henv.mono hstExt) (ha.mono hstExt), he'Eq,
                  .inr ⟨by simp [Rd.envAt, List.getElem?_eq_none (by omega : e.s.envs.val.length ≤ i3.val)],
                    fun e0 he0 => by rcases hentries e0 he0 with hold | rfl; exact .inr (hsub e0 hold); exact .inl rfl,
                    hnewAtOnly,
                    fun e0 raw hraw => by
                      change envs1.val[e0.val]? = some raw at hraw
                      rw [henvs1Val] at hraw
                      by_cases hlt : e0.val < e.s.envs.val.length
                      · rw [List.getElem?_append_left hlt] at hraw; exact .inl hraw
                      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
                        have hlen := (List.getElem?_eq_some_iff.mp hraw).1
                        simp only [List.length_singleton] at hlen
                        have h0 : e0.val - e.s.envs.val.length = 0 := by omega
                        rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
                        subst hraw; exact .inr ⟨rfl, rfl, .inr hdenseWord.2.1⟩,
                    hnewCell, _, hnewAt, rfl, rfl⟩⟩
              · rename_i hbnZero
                have hbnLen0 : base_node.len = 0#u32 := by
                  apply UScalar.eq_of_val_eq
                  change ¬ (0 < base_node.len.val) at hbnZero
                  change base_node.len.val = 0
                  omega
                obtain ⟨i13, hi13, h⟩ := bind_eq_ok h
                have hi13Val : i13.val = p1.len.val + 1 := by
                  have := UScalar.add_equiv p1.len 1#u32
                  rw [hi13] at this; exact this.2.1
                obtain ⟨envs1, henvs1, h⟩ := bind_eq_ok h
                have henvs1Val := vec_push_val henvs1
                rw [hs1Envs] at henvs1Val
                obtain ⟨ei1, hei1, h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                rw [hs1Ext] at hei1
                obtain ⟨hready2, hentries⟩ := env_index_insert_spec hready1 hres hei1
                have he'Eq : ({ e with s := { s1 with envs := envs1, extended := ei1 } } : nbe.Engine) =
                    { e with s := { e.s with envs := envs1, frame_values := s1.frame_values, extended := ei1 } } := by
                  rw [hs1Eq]
                have hfvTotal : s1.frame_values.val = e.s.frame_values.val ++ (value :: vsMid) := by
                  rw [hs1Fv, hv1Val, List.append_assoc, List.singleton_append]
                have henvsExt : ∀ e0 x, (EngineRd e).envAt e0 = some x →
                    (EngineRd { e with s := { s1 with envs := envs1, extended := ei1 } }).envAt e0 = some x := by
                  intro e0 x hx
                  rw [he'Eq]
                  simp only [Rd.envAt, Option.map_eq_some_iff] at hx ⊢
                  obtain ⟨n, hn, rfl⟩ := hx
                  have hlt : e0.val < e.s.envs.val.length := (List.getElem?_eq_some_iff.mp hn).1
                  refine ⟨n, ?_, rfl⟩
                  rw [henvs1Val, List.getElem?_append_left hlt]; exact hn
                have hfvExt : ∀ (j : Nat) x, e.s.frame_values.val[j]? = some x → s1.frame_values.val[j]? = some x := by
                  intro j x hj
                  have hlt : j < e.s.frame_values.val.length := (List.getElem?_eq_some_iff.mp hj).1
                  rw [hfvTotal, List.getElem?_append_left hlt]; exact hj
                have hstExt : StoreExtends (EngineRd e)
                    (EngineRd { e with s := { s1 with envs := envs1, extended := ei1 } }) := by
                  rw [he'Eq]
                  exact ⟨fun _ _ h => h, fun _ _ h => h,
                    fun e0 x hx => by rw [← he'Eq]; exact henvsExt e0 x hx,
                    fun _ _ h => h, fun _ _ h => h, hfvExt,
                    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
                have hnewAt : (EngineRd { e with s := { s1 with envs := envs1, extended := ei1 } }).envAt i3 =
                    some ⟨parent, value, i13, p1.subst, start ||| DENSE_FRAME_MASK, i3, scope_backend.ALL_VARIABLES⟩ := by
                  rw [he'Eq]; simp only [Rd.envAt]
                  rw [henvs1Val, hi3Val, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                have hpushAny : ∀ (R' : Rd), StoreExtends
                    (EngineRd { e with s := { s1 with envs := envs1, extended := ei1 } }) R' →
                    ∀ σ' a', EnvRep R' parent σ' → ReadsVal R' value a' → EnvRep R' i3 (σ'.push a') := by
                  intro R' hx' σ' a' hσ' ha'
                  obtain ⟨pn, hpn, hsub, _⟩ := hσ'.nodeOpt
                  have hp1R' : R'.envAt parent = some (Rd.EnvCore.ofNode p1) := hx'.envs _ _ (henvsExt _ _ hp1At)
                  rw [hp1R'] at hpn; cases hpn
                  have henvsForMid : ∀ e0 x, (⟨{ e.s with frame_values := v1, extended := ei }, e.env⟩ : Rd).envAt e0 = some x →
                      R'.envAt e0 = some x := fun e0 x hx => hx'.envs _ _ (henvsExt _ _ hx)
                  obtain ⟨_, _, hmidRepR'⟩ := hmidRep R' henvsForMid
                  obtain ⟨valsMid, g0, tail, hvalsMidLen, hcellsEq, hreadsMid, hbaseRep⟩ :=
                    hmidRepR' σ' hσ'
                  obtain ⟨bn', hbn', _, htailLen⟩ := hbaseRep.node
                  have hbnR' : R'.envAt base_id = some (Rd.EnvCore.ofNode base_node) :=
                    hx'.envs _ _ (henvsExt _ _ hbnAt)
                  rw [hbnR'] at hbn'; cases hbn'
                  have htailNil : tail = [] := by
                    change base_node.len.val = tail.length at htailLen
                    have : tail.length = 0 := by rw [← htailLen]; simp [hbnLen0]
                    exact List.eq_nil_of_length_eq_zero this
                  subst htailNil
                  have hσPushEq : σ'.push a' = .mk σ'.substOpt ((a' :: valsMid).map some) := by
                    obtain ⟨fσ, cellsσ⟩ := σ'
                    change CEnv.mk fσ (some a' :: cellsσ) = CEnv.mk fσ ((a' :: valsMid).map some)
                    simp only [CEnv.cells] at hcellsEq
                    rw [hcellsEq, List.append_nil, List.map_cons]
                  rw [hσPushEq]
                  have hbn0Val : base_node.len.val = 0 := by simp [hbnLen0]
                  refine .dense (vs := value :: vsMid) (vals := a' :: valsMid)
                    (hx'.envs _ _ hnewAt) hdenseWord.1 hdenseWord.2.1 hdenseWord.2.2.1
                    hsub (by simp only [List.length_cons, hvsMidLen]; omega)
                    (by simp only [List.length_cons, hvsMidLen, hvalsMidLen]) ?_ ?_
                  · intro j hj
                    apply hx'.frame_values
                    change s1.frame_values.val[((start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val) + j]? =
                      some ((value :: vsMid)[j]'hj)
                    rw [hdenseWord.2.2.2, hstartLen, hfvTotal,
                      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                    exact List.getElem?_eq_getElem hj
                  · intro j hj
                    cases j with
                    | zero => exact ha'
                    | succ j =>
                      exact hreadsMid j (by simp only [List.length_cons] at hj; omega)
                        (by simp only [List.length_cons, hvsMidLen] at hj; omega)
                have hch2 : EnvChainOK (EngineRd { e with s := { s1 with envs := envs1, extended := ei1 } }) := by
                  intro e0 nd he0 hf0 hl0
                  rw [he'Eq] at he0
                  simp only [Rd.envAt, Option.map_eq_some_iff] at he0
                  obtain ⟨raw, hraw, rfl⟩ := he0
                  rw [henvs1Val] at hraw
                  by_cases hlt : e0.val < e.s.envs.val.length
                  · rw [List.getElem?_append_left hlt] at hraw
                    obtain ⟨bn0, hbn0, h1, h2, h3⟩ := hch e0 (Rd.EnvCore.ofNode raw) (by simp [Rd.envAt, hraw]) hf0 hl0
                    refine ⟨bn0, henvsExt _ _ hbn0, h1, h2, ?_⟩
                    rcases h3 with h3l | ⟨pn0, hpn0, h4, h5, h6, h7⟩
                    · exact .inl h3l
                    · exact .inr ⟨pn0, henvsExt _ _ hpn0, h4, h5, h6, h7⟩
                  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
                    have h0 : e0.val - e.s.envs.val.length = 0 := by
                      have hlen := (List.getElem?_eq_some_iff.mp hraw).1
                      simp only [List.length_singleton] at hlen; omega
                    rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
                    subst hraw
                    exact absurd hf0 hdenseWord.1
                have hext2 : ExtendedOK (EngineRd { e with s := { s1 with envs := envs1, extended := ei1 } }) := by
                  intro e0 he0
                  rcases hentries e0 he0 with hold | rfl
                  · obtain ⟨nd, hnd, hp⟩ := hext0 e0 (hsub e0 hold)
                    exact ⟨nd, henvsExt _ _ hnd, fun R' hx' => hp R' (hstExt.trans hx')⟩
                  · exact ⟨_, hnewAt, hpushAny⟩
                have hnewAtOnly : ∀ e0 nd,
                    (EngineRd { e with s := { s1 with envs := envs1, extended := ei1 } }).envAt e0 = some nd →
                    e0 = i3 ∨ (EngineRd e).envAt e0 = some nd := by
                  intro e0 nd he0
                  rw [he'Eq] at he0
                  simp only [Rd.envAt, Option.map_eq_some_iff] at he0
                  obtain ⟨raw, hraw, rfl⟩ := he0
                  rw [henvs1Val] at hraw
                  by_cases hlt : e0.val < e.s.envs.val.length
                  · rw [List.getElem?_append_left hlt] at hraw
                    exact .inr (by simp [Rd.envAt, hraw])
                  · have hlen := (List.getElem?_eq_some_iff.mp hraw).1
                    simp only [List.length_append, List.length_singleton] at hlen
                    exact .inl (UScalar.eq_of_val_eq (by omega))
                have hnewCell : ∀ j v,
                    EnvHasCell (EngineRd { e with s := { s1 with envs := envs1, extended := ei1 } }) i3 j v →
                    (j = 0 ∧ v = value) ∨ ∃ k, j = k + 1 ∧ EnvHasCell (EngineRd e) parent k v := by
                  intro j v hc
                  cases hc with
                  | consZero he0 hf _ => rw [hnewAt] at he0; cases he0; exact absurd hf hdenseWord.1
                  | consSucc he0 hf _ _ => rw [hnewAt] at he0; cases he0; exact absurd hf hdenseWord.1
                  | frame he0 _ hd _ _ _ _ =>
                    rw [hnewAt] at he0; cases he0
                    have hd' := hdenseWord.2.1; rw [hd'] at hd; cases hd
                  | chain he0 _ hd _ _ _ _ =>
                    rw [hnewAt] at he0; cases he0
                    have hd' := hdenseWord.2.1; rw [hd'] at hd; cases hd
                  | dense he0 _ _ _ hfvJ =>
                    rw [hnewAt] at he0; cases he0
                    change s1.frame_values.val[((start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val) + j]? = some v at hfvJ
                    rw [hdenseWord.2.2.2, hstartLen, hfvTotal,
                      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hfvJ
                    obtain ⟨hmidCellE, _, _⟩ := hmidRep (EngineRd e) (fun _ _ hx => hx)
                    cases j with
                    | zero =>
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hfvJ
                      exact .inl ⟨rfl, hfvJ.symm⟩
                    | succ j =>
                      simp only [List.getElem?_cons_succ] at hfvJ
                      exact .inr ⟨j, rfl, hmidCellE j v hfvJ⟩
                exact ⟨hstExt, hready2, hch2, hext2,
                  hpushAny _ (.refl _) σ a (henv.mono hstExt) (ha.mono hstExt), he'Eq,
                  .inr ⟨by simp [Rd.envAt, List.getElem?_eq_none (by omega : e.s.envs.val.length ≤ i3.val)],
                    fun e0 he0 => by rcases hentries e0 he0 with hold | rfl; exact .inr (hsub e0 hold); exact .inl rfl,
                    hnewAtOnly,
                    fun e0 raw hraw => by
                      change envs1.val[e0.val]? = some raw at hraw
                      rw [henvs1Val] at hraw
                      by_cases hlt : e0.val < e.s.envs.val.length
                      · rw [List.getElem?_append_left hlt] at hraw; exact .inl hraw
                      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
                        have hlen := (List.getElem?_eq_some_iff.mp hraw).1
                        simp only [List.length_singleton] at hlen
                        have h0 : e0.val - e.s.envs.val.length = 0 := by omega
                        rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
                        subst hraw; exact .inr ⟨rfl, rfl, .inr hdenseWord.2.1⟩,
                    hnewCell, _, hnewAt, rfl, rfl⟩⟩
            · -- `i7 >= DENSE_FRAME` cons branch!
              exact extend_cons_finish hp1Get hi3Val hbnAt hbaseChoice hch hext0 hready1 hsub hres henv ha h
        · -- `run < 63` cons branch!
          exact extend_cons_finish hp1Get hi3Val hbnAt hbaseChoice hch hext0 hready1 hsub hres henv ha h

/-! ### 3. View helpers: `val`, `root_of`, `reducible`, `node`, `meta`, `has_free` -/

theorem view_val_slot {e : nbe.Engine} {vw : nbe.View} {v : nbe.V} {node : nbe.Val}
    (hvw : nbe.Engine.view e = ok vw) (hn : nbe.View.val vw v = ok node) :
    (EngineRd e).slotVal v = some node := by
  cases Result.ok_injective hvw
  unfold nbe.View.val at hn
  simp only [lift, bind_ok] at hn
  obtain ⟨slot, hslot, hn⟩ := bind_eq_ok hn
  cases Result.ok_injective hn
  rw [alloc.vec.Vec.index_slice_index] at hslot
  unfold alloc.vec.Vec.index_usize at hslot
  split at hslot
  · simp at hslot
  · rename_i hget
    cases Result.ok_injective hslot
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hget
    exact Option.map_eq_some_iff.mpr ⟨slot, hget, rfl⟩

theorem view_root_of_spec {e : nbe.Engine} {vw : nbe.View} {env1 root : nbe.EnvId} {σ : CEnv}
    (hvw : nbe.Engine.view e = ok vw)
    (hroots : SubstRootsOK (EngineRd e))
    (henv : EnvRep (EngineRd e) env1 σ)
    (h : nbe.View.root_of vw env1 = ok root) :
    EnvRep (EngineRd e) root (.mk σ.substOpt []) := by
  cases Result.ok_injective hvw
  unfold nbe.View.root_of at h
  simp only [lift, bind_ok] at h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  rw [alloc.vec.Vec.index_slice_index] at hen
  unfold alloc.vec.Vec.index_usize at hen
  split at hen
  · simp at hen
  · rename_i henGet
    cases Result.ok_injective hen
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at henGet
    obtain ⟨n, hnAt, hsubR, _⟩ := henv.nodeOpt
    have henAt : (EngineRd e).envAt env1 = some (Rd.EnvCore.ofNode en) := by
      simp [Rd.envAt, henGet]
    rw [henAt] at hnAt; cases hnAt
    by_cases hnone : en.subst = nbe.NONE
    · have h429 : en.subst = 4294967295#u32 := hnone.trans nbe_none_eq
      rw [h429] at h
      cases Result.ok_injective h
      have hid : σ.substOpt = none := hsubR.functional (.inl ⟨hnone, rfl⟩)
      obtain ⟨rn, hrn, hf, hl, hs⟩ := hroots.1
      rw [hid]
      exact .root hrn hf hl (.inl ⟨hs, rfl⟩)
    · have hne429 : en.subst ≠ 4294967295#u32 := fun heq => hnone (heq.trans nbe_none_eq.symm)
      split at h
      · rename_i heq; exact absurd heq hne429
      · obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        rw [alloc.vec.Vec.index_slice_index] at hsb
        unfold alloc.vec.Vec.index_usize at hsb
        split at hsb
        · simp at hsb
        · rename_i hsbGet
          cases Result.ok_injective hsb
          rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hsbGet
          obtain ⟨rn, hrn, hf, hl, hs⟩ := hroots.2 en.subst.val sb hsbGet
          have hsEq : rn.subst = en.subst := UScalar.eq_of_val_eq hs
          exact .root hrn hf hl (hsEq ▸ hsubR)

theorem view_has_free_spec {e : nbe.Engine} {vw : nbe.View} {id : U32} {b : Bool}
    (_hvw : nbe.Engine.view e = ok vw)
    (h : nbe.View.has_free vw id = ok b) :
    (b = false → ∃ m, nbe.View.impl.meta vw id = ok m ∧ m.free = 0#u32) := by
  intro hb
  unfold nbe.View.has_free at h
  obtain ⟨fr, hfr, h⟩ := bind_eq_ok h
  have hdec := Result.ok_injective h
  rw [hb] at hdec
  have hnot : ¬ (0 < fr.val) := by
    intro hlt; have : decide (fr > 0#u32) = true := decide_eq_true hlt
    rw [this] at hdec; cases hdec
  have hfr0 : fr = 0#u32 := UScalar.eq_of_val_eq (by change fr.val = 0; omega)
  unfold nbe.View.free at hfr
  obtain ⟨m, hm, hfr⟩ := bind_eq_ok hfr
  cases Result.ok_injective hfr
  exact ⟨m, hm, hfr0⟩

/-! ### 4. Control primitives: `heartbeat`, `charge_probe`, `guarded`, `can_reclaim`, `projection_error` -/

theorem heartbeat_spec {e e' : nbe.Engine} {r : core.result.Result Unit nbe.Failure}
    (h : nbe.Engine.heartbeat e = ok (r, e')) :
    e' = { e with budget := e'.budget } := by
  unfold nbe.Engine.heartbeat at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

theorem charge_probe_spec {e e' : nbe.Engine} {r : core.result.Result Unit nbe.Failure}
    (h : nbe.Engine.charge_probe e = ok (r, e')) :
    e' = { e with budget := e'.budget, probe := e'.probe, aborted := e'.aborted } := by
  unfold nbe.Engine.charge_probe at h
  obtain ⟨⟨r1, e1⟩, hhb, h⟩ := bind_eq_ok h
  have he1 := heartbeat_spec hhb
  cases r1 with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [he1]
  | Ok _ =>
    change (match e1.probe with
      | none => ok (core.result.Result.Ok (), e1)
      | some left =>
        if left = 0#u32 then do
          let d ← core.convert.IntoFrom.into error.Diagnostic.Insts.CoreConvertFromShared0Str
            (toStr "argument probe exhausted")
          let f ← core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromErrorDiagnostic
            (error_ast.Error.Unsupported d)
          ok (core.result.Result.Err f, { e1 with aborted := true })
        else do
          let i ← left - 1#u32
          ok (core.result.Result.Ok (), { e1 with probe := some i })) = ok (r, e') at h
    cases hp : e1.probe with
    | none =>
      rw [hp] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [he1]
    | some left =>
      rw [hp] at h
      dsimp only at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        rw [he1]
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        rw [he1]

theorem guarded_spec {T T2 : Type}
    (inst : core.ops.function.FnOnce T2 nbe.Engine ((core.result.Result T nbe.Failure) × nbe.Engine))
    {e e' : nbe.Engine} {f : T2} {r : core.result.Result T nbe.Failure}
    (h : nbe.Engine.guarded inst e f = ok (r, e')) :
    (∃ fail, r = .Err fail ∧ e' = { e with depth := e'.depth }) ∨
    (∃ i e1, e.depth + 1#u32 = ok i ∧
      inst.call_once f { e with depth := i } = ok (r, e1) ∧
      e' = { e1 with depth := e'.depth }) := by
  unfold nbe.Engine.guarded at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨fail, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨fail, rfl, rfl⟩
  · obtain ⟨⟨r1, e1⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr ⟨i, e1, hi, hcall, rfl⟩

theorem can_reclaim_spec {e : nbe.Engine} {start : Usize}
    {res : core.result.Result nbe.V nbe.Failure} {b : Bool}
    (h : nbe.Engine.can_reclaim e start res = ok b) :
    b = true → ∃ v : nbe.V, res = .Ok v ∧ v.val < start.val := by
  intro hb
  unfold nbe.Engine.can_reclaim at h
  have hasRef : core.result.Result.as_ref res = ok res := by cases res <;> rfl
  rw [hasRef, bind_ok] at h
  obtain ⟨okB, hokB, h⟩ := bind_eq_ok h
  cases okB with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h; cases hb
  | true =>
    unfold core.result.Result.is_ok_and at hokB
    cases res with
    | Err _ => cases Result.ok_injective hokB
    | Ok v =>
      dsimp only at hokB
      unfold nbe.Engine.can_reclaim.closure.Insts.CoreOpsFunctionFnOnceTupleShared1VBool.call_once at hokB
      simp only [lift, bind_ok] at hokB
      have hlt : (UScalar.cast .Usize v) < start := of_decide_eq_true (Result.ok_injective hokB)
      exact ⟨v, rfl, by simpa [cast_u32_usize_val] using hlt⟩

theorem projection_error_spec {e e' : nbe.Engine} {s : nbe.V} {n i : U32} {msg : Str}
    {f : nbe.Failure}
    (h : nbe.Engine.projection_error e s n i msg = ok (f, e')) :
    e' = e := by
  unfold nbe.Engine.projection_error at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

end Layered.Nbe
