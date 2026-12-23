import Layered.Check.PackageContext
import Layered.Check.VerdictProvenance

/-! # Transport of verifier maps at their recorded keys -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Check

theorem known_spelling {text : Str} (member : text ∈ knownTexts.map toStr) :
    SpellingText text := by
  have inside : text ∈ synthetic.SPELLINGS.val := by
    simp only [knownTexts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [synthetic.SPELLINGS, Array.make_val]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals repeat' first | exact Or.inl rfl | apply Or.inr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem inside
  exact ⟨i, List.getElem?_eq_getElem hi⟩

/-- A dead synthetic context can realize every positive resolution in a verifier cache key. -/
theorem exists_headsAt (ev : env.Environment) (key : nbe.Known) :
    ∃ ctx, HeadsAt ev ctx key := by
  let slot := fun text : Str => (knownOptions key)[(knownTexts.map toStr).idxOf text]?.join
  let names := Array.make spellingSlotCount (synthetic.SPELLINGS.val.map slot)
    (by simp [synthetic.SPELLINGS.property])
  let ctx := { synthetic.Context.LIVE with live := false, names }
  refine ⟨ctx, ?_⟩
  intro i text m atText atKey
  obtain ⟨p, pos, spelling⟩ := spelling_position (known_spelling (List.mem_of_getElem? atText))
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp atText
  have unique : (knownTexts.map toStr).Nodup := by
    have fits : ∀ s ∈ knownTexts, s.toByteArray.size ≤ U32.max := by
      rw [U32.max_eq]
      decide
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    have h : knownTexts.Nodup := by decide
    exact List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {a b} ha hb hne he => hne ((toStr_eq_iff (fits a ha) (fits b hb)).mp he)) h
  have index : (knownTexts.map toStr).idxOf text = i := eq ▸ unique.idxOf_getElem i bound
  have read : ctx.names.val[p.val]? = some (some m) := by
    simp [ctx, names, Array.make_val, List.getElem?_map, spelling, slot, index, atKey]
  unfold synthetic.resolve
  rw [pos, bind_ok]
  have dead : ctx.live = false := rfl
  simp [dead, core.option.Option.and_then,
    synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once,
    Array.index_usize, read]

private noncomputable def positiveSlot (ev : env.Environment) (ctx : synthetic.Context) (text : Str) :
    Option U32 := by
  classical
  exact if h : ∃ n, synthetic.resolve ev ctx text = Result.ok (some n) then some h.choose else none

/-- Freeze the positive resolutions of a context in a slot array. Only positive
resolutions are observed by either `HeadsAt` or `HeadsKept`. -/
private noncomputable def positiveContext (ev : env.Environment) (ctx : synthetic.Context) :
    synthetic.Context := by
  let names := Array.make spellingSlotCount (synthetic.SPELLINGS.val.map (positiveSlot ev ctx))
    (by simp [synthetic.SPELLINGS.property])
  exact { ctx with live := false, names }

private theorem positiveContext_resolves {ev ev' : env.Environment} {ctx : synthetic.Context}
    {text : Str} (member : text ∈ knownTexts.map toStr) {m : U32} :
    synthetic.resolve ev (positiveContext ev' ctx) text = Result.ok (some m) ↔
      synthetic.resolve ev' ctx text = Result.ok (some m) := by
  obtain ⟨i, pos, atText⟩ := spelling_position (known_spelling member)
  have read : (positiveContext ev' ctx).names.val[i.val]? = some (positiveSlot ev' ctx text) := by
    simp only [positiveContext, Array.make_val, List.getElem?_map, atText, Option.map_some]
  conv_lhs => unfold synthetic.resolve
  rw [pos, bind_ok]
  have dead : (positiveContext ev' ctx).live = false := rfl
  simp [dead, core.option.Option.and_then,
    synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once,
    Array.index_usize, read]
  unfold positiveSlot
  split
  · rename_i h
    exact ⟨fun eq => (h.choose_spec.trans (congrArg Result.ok eq)), fun eq => Result.ok_injective (h.choose_spec.symm.trans eq)⟩
  · rename_i h
    exact ⟨(fun eq => nomatch eq), fun eq => (h ⟨m, eq⟩).elim⟩

/-- A holder can be instantiated in the source at the target's positive resolutions.
Its existing receipts then grow along the term, name and declaration tables. -/
theorem HolderOK.grow {ts tt : term.Terms} {evs evt : env.Environment} {key : nbe.Known}
    {vs : NativeVerdicts} (h : HolderOK ts evs key vs)
    (nodes : TermArenasExtend ts.scope tt.scope) (levels : ArenaExtends ts.u.levels tt.u.levels)
    (keys : IndexExtends evs.name_keys evt.name_keys) (names : IndexExtends evs.names evt.names)
    (rows : RowsKept evs evt) : HolderOK tt evt key vs := by
  intro ctx heads
  have source : HeadsAt evs (positiveContext evt ctx) key := by
    intro i text m atText atKey
    exact (positiveContext_resolves (List.mem_of_getElem? atText)).2 (heads i text m atText atKey)
  exact (h _ source).grow nodes levels keys names
    (fun _ member _ resolved => (positiveContext_resolves member).1 resolved) rows

end Layered.Check
