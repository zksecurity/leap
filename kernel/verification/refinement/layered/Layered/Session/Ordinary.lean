import LeapRefinement.EndStatement.Calls
import LeapRefinement.Host.Twin.Program

/-! The declaration guard is checked against the receiver of the same step, after drops. -/

set_option autoImplicit false

open Kernel Leap.EndStatement Leap.Statement

namespace Layered.Session

/-- The only information about the receiver used to rule out certificate capture. -/
def OrdinaryReceiver (s : parse.Input) : Prop :=
  s.vlean_enabled = false ∨ ¬ HasVLeanSound s.env

/-- Pre-insertion bookkeeping can change the input, including the term store and caches.
The mode and the two tables inspected by the candidate test suffice. -/
theorem OrdinaryReceiver.frame {s s' : parse.Input} (h : OrdinaryReceiver s)
    (mode : s'.vlean_enabled = s.vlean_enabled)
    (keys : s'.env.name_keys = s.env.name_keys)
    (rows : s'.env.decls = s.env.decls) : OrdinaryReceiver s' := by
  rcases h with off | absent
  · exact .inl (mode.trans off)
  · right
    unfold HasVLeanSound
    rw [keys, rows]
    exact absent

theorem OrdinaryReceiver.absent {s : parse.Input} (h : OrdinaryReceiver s)
    (enabled : s.vlean_enabled = true) : ¬ HasVLeanSound s.env := by
  rcases h with off | absent
  · cases off.symm.trans enabled
  · exact absent

def OrdinaryCall (pre : SimpleState) (c : Call) : Prop :=
  ∀ i d, c = .declare i d → ∀ inp, pre.inputs i = some inp → OrdinaryReceiver inp

/-- A witness for the guarded simulation must use the same intermediate states for
the guard and for the call. In particular it cannot choose another run with the same events. -/
inductive OrdinarySteps : SimpleState → Draws → Transcript → Prop
  | nil {st draws} : OrdinarySteps st draws []
  | cons {st pre post draws draws' ev rest} :
      SimpleState.AfterDrops st pre →
      OrdinaryCall pre ev.call →
      SimpleStep pureSessionProgram draws pre ev post draws' →
      OrdinarySteps post draws' rest →
      OrdinarySteps st draws (ev :: rest)

theorem OrdinarySteps.steps {st : SimpleState} {draws : Draws} {tr : Transcript}
    (h : OrdinarySteps st draws tr) : SimpleSteps pureSessionProgram st draws tr := by
  induction h with
  | nil => exact .nil
  | cons drops _ step _ ih => exact .cons drops step ih

/-- Fold the states and draws of a concrete history, in return order. -/
theorem OrdinarySteps.of_path {tr : Transcript} (st pre : Nat → SimpleState) (draws : Nat → Draws)
    (drops : ∀ k, k < tr.length → SimpleState.AfterDrops (st k) (pre k))
    (ordinary : ∀ k (hk : k < tr.length), OrdinaryCall (pre k) tr[k].call)
    (step : ∀ k (hk : k < tr.length),
      SimpleStep pureSessionProgram (draws k) (pre k) tr[k] (st (k + 1)) (draws (k + 1))) :
    OrdinarySteps (st 0) (draws 0) tr := by
  have suffix : ∀ m k, k + m = tr.length → OrdinarySteps (st k) (draws k) (tr.drop k) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [List.drop_of_length_le (by omega)]
      exact .nil
    | succ m ih =>
      intro k hk
      have hlt : k < tr.length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      exact .cons (drops k hlt) (ordinary k hlt) (step k hlt) (ih (k + 1) (by omega))
  simpa only [List.drop_zero] using suffix tr.length 0 (by omega)

end Layered.Session
