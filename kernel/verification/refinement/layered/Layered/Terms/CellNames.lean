import Layered.Terms.Intern

/-!
# Name handles stored in term cells

`AllCellNames N s`: every `Const` and `Proj` cell of the store names a handle below `N`. Pushing a
node whose names are below `N` keeps it, and a node read back from a raw term whose names are below
`N` has its names below `N`. The term builders thread it alongside `StoreOK`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- The name handles stored directly in a node are below `N`. -/
def CellNamesIn (N : Nat) : expr_ast.Node → Prop
  | .Const n _ => n.val < N
  | .Proj n _ _ => n.val < N
  | _ => True

/-- Every cell of the store keeps its name handles below `N`. -/
def AllCellNames (N : Nat) (s : scope_backend.Storage) : Prop :=
  ∀ k x, termCell s k = some x → CellNamesIn N x

/-- Every name handle of a raw term is below `N`. -/
def RawNamesIn (N : Nat) : RawTerm → Prop
  | .const n _ => n.val < N
  | .app f a => RawNamesIn N f ∧ RawNamesIn N a
  | .lam t b => RawNamesIn N t ∧ RawNamesIn N b
  | .pi t b => RawNamesIn N t ∧ RawNamesIn N b
  | .letE t v b => RawNamesIn N t ∧ RawNamesIn N v ∧ RawNamesIn N b
  | .proj n _ s => n.val < N ∧ RawNamesIn N s
  | _ => True

theorem AllCellNames.congr {N : Nat} {s s' : scope_backend.Storage} (h : AllCellNames N s)
    (hc : termCell s' = termCell s) : AllCellNames N s' := fun k x hk => h k x (hc ▸ hk)

theorem rawNamesIn_of_cells {N : Nat} {s : scope_backend.Storage} (h : AllCellNames N s)
    {e : U32} {r : RawTerm} (hr : RawTermDenotes (termCell s) e r) : RawNamesIn N r := by
  induction hr with
  | const hc => exact h _ _ hc
  | app _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | lam _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | pi _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | proj hc _ ih => exact ⟨h _ _ hc, ih⟩
  | _ => trivial

theorem cellNamesIn_of_rawOfNode {N : Nat} {nodes : Nat → Option expr_ast.Node}
    {node : expr_ast.Node} {r : RawTerm} (h : RawOfNode nodes node r) (hr : RawNamesIn N r) :
    CellNamesIn N node := by
  cases node with
  | Const n us => simp only [RawOfNode] at h; subst h; exact hr
  | Proj n i x =>
    obtain ⟨rx, rfl, -⟩ := h
    exact hr.1
  | _ => trivial

theorem cellNamesIn_of_same {N : Nat} {old nd : expr_ast.Node} (h : NodeSame old nd)
    (hn : CellNamesIn N nd) : CellNamesIn N old := by
  cases old <;> cases nd <;> simp_all [NodeSame, CellNamesIn]

theorem RawNamesIn.close {N : Nat} (v : U32) : ∀ {t : RawTerm} (d : Nat), RawNamesIn N t →
    RawNamesIn N (t.close v d)
  | .bound _, _, _ => trivial
  | .free w, _, _ => by simp only [RawTerm.close]; split <;> trivial
  | .sort _, _, _ => trivial
  | .const _ _, _, h => h
  | .app _ _, d, h => ⟨RawNamesIn.close v d h.1, RawNamesIn.close v d h.2⟩
  | .lam _ _, d, h => ⟨RawNamesIn.close v d h.1, RawNamesIn.close v (d + 1) h.2⟩
  | .pi _ _, d, h => ⟨RawNamesIn.close v d h.1, RawNamesIn.close v (d + 1) h.2⟩
  | .letE _ _ _, d, h =>
    ⟨RawNamesIn.close v d h.1, RawNamesIn.close v d h.2.1, RawNamesIn.close v (d + 1) h.2.2⟩
  | .proj _ _ _, d, h => ⟨h.1, RawNamesIn.close v d h.2⟩
  | .natLit _, _, _ => trivial
  | .strLit _, _, _ => trivial
  | .byteArrayLit _, _, _ => trivial

/-- Every handle below `termLen` holds a cell. -/
theorem termCell_some_of_lt {L : verified_arena.Arena level_ast.Univ} {sc : scope_backend.Storage}
    (hok : StoreOK L sc) {k : Nat} (hk : k < termLen sc) : ∃ x, termCell sc k = some x := by
  have hb := hok.terms.store.packedBound
  have hk32 : k < 2 ^ UScalarTy.U32.numBits := by
    have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits, UScalarTy.numBits]
    have : termLen sc = arenaLen sc.packed := rfl
    omega
  have hval : (UScalar.ofNatCore k hk32 : U32).val = k := UScalar.ofNatCore_val_eq hk32
  obtain ⟨raw, hraw⟩ := hok.terms.decodes (UScalar.ofNatCore k hk32) (by rw [hval]; exact hk)
  have := rawTermDenotes_cell hraw
  rwa [hval] at this

/-- In a store satisfying `StoreOK`, every term cell decodes. -/
theorem StoreOK.cellsDecode {L : verified_arena.Arena level_ast.Univ} {sc : scope_backend.Storage}
    (hok : StoreOK L sc) : TermCellsDecode sc :=
  fun _ hk => termCell_some_of_lt hok hk

/-- A write described by `NodeSpec` keeps every cell's names below `N` when the node's are. -/
theorem AllCellNames.write {L : verified_arena.Arena level_ast.Univ} {N : Nat}
    {sc : scope_backend.Storage} {nd : expr_ast.Node} {r : Option U32 × scope_backend.Storage}
    (hok : StoreOK L sc) (hspec : NodeSpec sc nd r) (hn : AllCellNames N sc) (hnd : CellNamesIn N nd) :
    AllCellNames N r.2 := by
  obtain ⟨o, sc'⟩ := r
  cases o with
  | none =>
    have hs : sc' = sc := hspec
    subst hs
    exact hn
  | some i =>
    obtain ⟨hwf', hx, ⟨old, hold, hsame⟩, hnew⟩ := hspec
    intro k x hk
    by_cases hlt : k < termLen sc
    · obtain ⟨y, hy⟩ := termCell_some_of_lt hok hlt
      rw [hx.cells k y hy] at hk
      cases hk
      exact hn k _ hy
    · have hk' := termCell_some_lt hwf'.packed hk
      have hki := hnew k (by omega) hk'
      rw [hki, hold] at hk
      cases hk
      exact cellNamesIn_of_same hsame hnd

/-- `Store::intern` of a shape with a node writes that node (`NodeSpec`). -/
theorem intern_nodeSpec {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {sh : scope_store.Shape} {node : expr_ast.Node} {r : Option U32 × scope_backend.Storage}
    (hok : StoreOK L s) (hmk : scope_backend.make_node sh = ok (some node))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = ok r) :
    NodeSpec s node r := by
  have hwf := hok.terms.store
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  cases sh with
  | Bound i =>
    cases Result.ok_injective hmk
    exact intern_bound_spec hwf h
  | Rigid k => cases Result.ok_injective hmk
  | App a b =>
    cases Result.ok_injective hmk
    have hf : BinFlags .App false := .inl ⟨rfl, rfl⟩
    exact intern_binary_spec hf.kind hwf h
  | Bind k a b =>
    cases k with
    | true =>
      cases Result.ok_injective hmk
      have hf : BinFlags .Lam true := .inr (.inl ⟨rfl, rfl⟩)
      exact intern_binary_spec hf.kind hwf h
    | false =>
      cases Result.ok_injective hmk
      have hf : BinFlags .Pi true := .inr (.inr ⟨rfl, rfl⟩)
      exact intern_binary_spec hf.kind hwf h
  | Let x v y =>
    rw [hmk] at h
    simp only [bind_ok] at h
    exact storage_node_spec hwf h
  | Proj x y a =>
    rw [hmk] at h
    simp only [bind_ok] at h
    exact storage_node_spec hwf h

end Layered.Terms
