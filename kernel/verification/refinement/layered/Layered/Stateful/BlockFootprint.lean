import Layered.Stateful.Inductive
import SessionTheory.ListLemmas

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Layered.Check Layered.Sim
open Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Stateful

/-! ### Rows, names and mentions at the installed block -/

theorem EnvRows.unique {ev : env.Environment} {r₁ r₂ : U32 → Option env.Decl}
    (h₁ : EnvRows ev r₁) (h₂ : EnvRows ev r₂) : r₁ = r₂ :=
  funext fun n => Result.ok_injective ((h₁.map n).symm.trans (h₂.map n))

theorem zip_mem_of_mem_left {α β : Type} {l₁ : List α} {l₂ : List β} (hlen : l₂.length = l₁.length)
    {a : α} (ha : a ∈ l₁) : ∃ b, (a, b) ∈ l₁.zip l₂ := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hz : j < (l₁.zip l₂).length := by simp; omega
  exact ⟨l₂[j]'(by omega), by simpa [List.getElem_zip] using List.getElem_mem hz⟩

theorem rowsAfter_isSome {rows : U32 → Option env.Decl} :
    ∀ (L : List env.Decl) {n : U32}, (rows n).isSome → (rowsAfter rows L n).isSome := by
  intro L
  induction L generalizing rows with
  | nil => intro n h; exact h
  | cons x L ih =>
    intro n h
    refine ih (rows := Function.update rows x.«name» (some x)) ?_
    by_cases hx : n = x.«name»
    · subst hx; simp
    · rw [Function.update_of_ne hx]; exact h

theorem denotesTerm_raw {s : parse.Input} {e : U32} {tm : Model.Term} (h : DenotesTerm s e tm) :
    ∃ raw, RawTermDenotes (termCell s.t.scope) e raw := by
  induction h with
  | bound c => exact ⟨_, .bound c⟩
  | free c => exact ⟨_, .free c⟩
  | sort c _ => exact ⟨_, .sort c⟩
  | const c _ _ => exact ⟨_, .const c⟩
  | app c _ _ ihf iha =>
    obtain ⟨_, f⟩ := ihf; obtain ⟨_, a⟩ := iha; exact ⟨_, .app c f a⟩
  | lam c _ _ iht ihb =>
    obtain ⟨_, t⟩ := iht; obtain ⟨_, b⟩ := ihb; exact ⟨_, .lam c t b⟩
  | pi c _ _ iht ihb =>
    obtain ⟨_, t⟩ := iht; obtain ⟨_, b⟩ := ihb; exact ⟨_, .pi c t b⟩
  | letE c _ _ _ iht ihv ihb =>
    obtain ⟨_, t⟩ := iht; obtain ⟨_, v⟩ := ihv; obtain ⟨_, b⟩ := ihb; exact ⟨_, .letE c t v b⟩
  | proj c _ _ iha =>
    obtain ⟨_, a⟩ := iha; exact ⟨_, .proj c a⟩
  | natLit c => exact ⟨_, .natLit c⟩
  | strLit c => exact ⟨_, .strLit c⟩
  | byteArrayLit c => exact ⟨_, .byteArrayLit c⟩

/-- The handles of a raw row's type and rule right-hand sides. -/
def rowTermHandles (raw : env.Decl) : List U32 :=
  raw.ty :: (match raw.kind with
    | .Recursor _ _ _ _ rules _ _ => rules.val.map (·.rhs)
    | _ => List.nil)

/-- A model row's type or rule right-hand side is denoted by one of the raw row's handles. -/
theorem row_term_handles {s : parse.Input} {raw : env.Decl} {r : Model.Row} (h : DenotesRow s raw r)
    {e : Model.Term} (he : e ∈ r.type :: (match r.kind with
      | .recursor _ _ _ _ rules _ _ => rules.map (·.rhs)
      | _ => List.nil)) :
    ∃ eh ∈ rowTermHandles raw, DenotesTerm s eh e := by
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨raw.ty, List.mem_cons_self, h.type⟩
  · have hk := h.kind
    cases hrk : r.kind with
    | recursor np ni nm nmin rules kf ind =>
      rw [hrk] at hk he
      obtain ⟨rl, hrl, rfl⟩ := List.mem_map.mp he
      unfold rowTermHandles
      cases hrr : raw.kind with
      | Recursor np' ni' nm' nmin' rules' kf' ind' =>
        rw [hrr] at hk
        obtain ⟨-, -, -, -, hrules, -, -⟩ := hk
        obtain ⟨rlRaw, hmem, hden⟩ := List.Forall₂.mem_right hrules rl hrl
        exact ⟨rlRaw.rhs, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨rlRaw, hmem, rfl⟩), hden.2.2⟩
      | _ => rw [hrr] at hk; simp [DenotesKind] at hk
    | _ => rw [hrk] at he; simp at he

/-- Each handle of a denoted raw row's type and rule right-hand sides denotes a term. -/
theorem row_handles_denote {s : parse.Input} {raw : env.Decl} {r : Model.Row} (h : DenotesRow s raw r)
    {eh : U32} (he : eh ∈ rowTermHandles raw) : ∃ tm, DenotesTerm s eh tm := by
  unfold rowTermHandles at he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨_, h.type⟩
  · have hk := h.kind
    cases hrr : raw.kind with
    | Recursor np ni nm nmin rules kf ind =>
      rw [hrr] at he hk
      obtain ⟨rlRaw, hmem, rfl⟩ := List.mem_map.mp he
      cases hrk : r.kind with
      | recursor np' ni' nm' nmin' rules' kf' ind' =>
        rw [hrk] at hk
        obtain ⟨-, -, -, -, hrules, -, -⟩ := hk
        obtain ⟨rl, -, hden⟩ := List.Forall₂.mem_right hrules.flip rlRaw hmem
        exact ⟨_, hden.2.2⟩
      | _ => rw [hrk] at hk; simp [DenotesKind] at hk
    | _ => rw [hrr] at he; simp at he

end Layered.Stateful
