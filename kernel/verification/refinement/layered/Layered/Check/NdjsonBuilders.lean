import Layered.Check.NdjsonTables
import Layered.Check.EnvOKSteps
import Layered.Check.EnvOps
import Layered.Check.InternName
import Layered.Check.Instantiate
import Layered.Terms.Import

/-!
# NDJSON Index-Map Handles

The NDJSON index maps hold only live handles (`IngestTablesOK`): name handles with a key, level handles
with a cell, and expression handles decoding to terms without free variables.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- A name handle of the environment. -/
def NameOK (ev : env.Environment) (n : U32) : Prop := ∃ k, arenaCell ev.name_keys n.val = some k

/-- The NDJSON index maps hold live handles: names with a key, levels with a cell, and expressions
decoding to terms without free variables. -/
def IngestTablesOK (inp : parse.Input) : Prop :=
  IndexMapOK (NameOK inp.env) inp.names ∧
  IndexMapOK (fun l => ∃ u, arenaCell inp.t.u.levels l.val = some u) inp.levels ∧
  IndexMapOK (fun e => ∃ raw, RawTermDenotes (termCell inp.t.scope) e raw ∧ raw.freeBound = 0) inp.exprs

theorem NameOK.mono {ev ev' : env.Environment} (hx : ArenaExtends ev.name_keys ev'.name_keys) {n : U32}
    (h : NameOK ev n) : NameOK ev' n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hx _ _ hk⟩

end Layered.Check
