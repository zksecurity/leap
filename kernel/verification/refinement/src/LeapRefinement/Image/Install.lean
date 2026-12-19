module

public import LeapRefinement.Image.FreezeThaw
public import LeapRefinement.Terms.MapBacking

/-!
# The declaration map's shape across local changes

`Map::insert`, `Map::remove` and the transaction steps `Map::begin`, `Map::commit` and
`Map::rollback` change only a map's local entries, removed set, length and undo log
(`map_insert_flat`, `map_remove_flat`, `map_begin_flat`, `map_commit_flat`, `map_rollback_flat`), so a map keeps its flat part, and with it `DeclsShape`
(`DeclsShape.of_flat`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

theorem DeclsShape.of_flat {img : alloc.sync.Arc Kernel.flat.Image} {n : Usize}
    {m m' : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} (hf : m'.flat = m.flat)
    (h : DeclsShape img n m) : DeclsShape img n m' := by
  unfold DeclsShape at h ⊢
  rw [hf]; exact h

section
open Lean Meta Elab Tactic

set_option hygiene false

/-- Walk `h : body = ok out` to its returns, closing each with `fin`. -/
meta partial def leafRun (fin : TacticM Unit) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  withMainContext do
    let some hd := (← getLCtx).findFromUserName? `h | throwError "leafRun: no h"
    let some (_, lhs, _) := (← instantiateMVars (← whnfR hd.type)).eq? | throwError "leafRun: not an equation"
    let lhs := lhs.consumeMData
    if lhs.isAppOf ``Aeneas.Std.Result.ok then fin; return
    if lhs.isLet || lhs.isMData then
      evalTactic (← `(tactic| dsimp only at h))
      return
    let x? := if lhs.isAppOfArity ``Bind.bind 6 then some lhs.getAppArgs[4]!
      else if lhs.isAppOfArity ``Aeneas.Std.bind 4 then some lhs.getAppArgs[2]! else none
    if let some x := x? then
      let isMatch ← match x.getAppFn.constName? with
        | some n => isMatcher n
        | none => pure false
      if isMatch || x.isAppOf ``ite || x.isAppOf ``dite || x.isLet then
        evalTactic (← `(tactic| first | split at h | dsimp only at h))
      else
        evalTactic (← `(tactic| obtain ⟨_, _, h⟩ := bind_eq_ok h))
      return
    if let some n := lhs.getAppFn.constName? then
      if n.getString! == "uncurry" then
        let args := lhs.getAppArgs
        let some last := args.back? | throwError "leafRun: uncurry"
        if last.isFVar then
          let gs ← (← getMainGoal).cases last.fvarId!
          replaceMainGoal (gs.map (·.mvarId)).toList
          evalTactic (← `(tactic| simp only [uncurry_apply_pair] at h))
          return
        evalTactic (← `(tactic| simp only [uncurry_apply_pair] at h))
        return
    evalTactic (← `(tactic| first | split at h | dsimp only at h))
  let gs ← getGoals
  let mut rest := []
  for gl in gs do
    setGoals [gl]
    leafRun fin
    rest := rest ++ (← getGoals)
  setGoals rest

elab "flat_leaves" : tactic => leafRun (do
  evalTactic (← `(tactic| first
    | (have e := Result.ok_injective h; subst e; rfl)
    | (have e := Result.ok_injective h
       simp only [Sum.inr.injEq] at e
       subst e; rfl)
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨-, e⟩ := e
       subst e; rfl)
    | (have e := Result.ok_injective h
       simp only [Sum.inr.injEq, Prod.mk.injEq] at e
       obtain ⟨-, e⟩ := e
       subst e; rfl)
    | exact absurd (Result.ok_injective h) (by simp))))

end

theorem map_rollback_flat {K V : Type} {hh : core.hash.Hash K} {he : core.cmp.Eq K}
    {hs : Kernel.storage.StableHash K} {hc : core.clone.Clone K} {m m' : Kernel.storage.Map K V}
    (h : Kernel.storage.Map.rollback hh he hs hc m = Result.ok m') : m'.flat = m.flat := by
  unfold Kernel.storage.Map.rollback at h
  flat_leaves

theorem map_commit_flat {K V : Type} {hh : core.hash.Hash K} {he : core.cmp.Eq K}
    {hs : Kernel.storage.StableHash K} {m m' : Kernel.storage.Map K V}
    (h : Kernel.storage.Map.commit hh he hs m = Result.ok m') : m'.flat = m.flat := by
  unfold Kernel.storage.Map.commit at h
  flat_leaves

theorem map_begin_flat {K V : Type} {hh : core.hash.Hash K} {he : core.cmp.Eq K}
    {hs : Kernel.storage.StableHash K} {m m' : Kernel.storage.Map K V}
    (h : Kernel.storage.Map.begin hh he hs m = Result.ok m') : m'.flat = m.flat := by
  unfold Kernel.storage.Map.begin at h
  flat_leaves

/-- Renewing a declaration map's pages keeps its shape: the renewed cache is in the family. -/
theorem DeclsShape.renew {img : alloc.sync.Arc Kernel.flat.Image} {n : Usize}
    {m m' : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} (hs : DeclsShape img n m)
    (h : renewDecls m = Result.ok m') : DeclsShape img n m' := by
  rcases hs with hnone | ⟨fa, p, di, hfa, hl, hb, hp⟩
  · left
    unfold renewDecls Kernel.storage.Map.renew_pages at h
    rw [hnone] at h
    cases Result.ok_injective h
    exact hnone
  · obtain ⟨q, b', ⟨p1, hp1, hq⟩, hb', rfl⟩ := renew_dense hfa hb hl h
    exact Or.inr ⟨_, q, di, rfl, rfl, hb', PagesHandle.renewed (PagesHandle.share hp hp1) hq⟩

end Leap.Image
