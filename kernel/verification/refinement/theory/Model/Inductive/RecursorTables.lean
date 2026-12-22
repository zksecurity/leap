module

public import SessionTheory.RecursorConvention
public import Model.Inductive.Generate

/-!
# Recursor tables through restoration and installation

The computation table is selected before restoring a generated member. In particular
a restricted row needs neither a restoration nor a public reading for an omitted RHS.
-/

@[expose] public section

namespace Model

open Leap.EndStatement

variable {conv : RecursorConvention} {onlyProp : Bool}

/-- The public telescope, motives and minors do not depend on the computation table. -/
def GeneratedMemberG.selectRules (conv : RecursorConvention) (onlyProp : Bool)
    (m : GeneratedMemberG) : GeneratedMemberG :=
  { m with rules := conv.select onlyProp m.rules }

/-- The selected rows, in the same order as the generated sorts. -/
def selectTables (conv : RecursorConvention) (onlyProp : Bool) (G : List GeneratedMemberG) :
    List GeneratedMemberG :=
  if conv.restricted onlyProp then G.map (GeneratedMemberG.selectRules conv onlyProp) else G

@[simp] theorem selectTables_length (G : List GeneratedMemberG) :
    (selectTables conv onlyProp G).length = G.length := by
  unfold selectTables
  split <;> simp

theorem selectTables_get (G : List GeneratedMemberG) (j : Nat)
    (hj : j < (selectTables conv onlyProp G).length) :
    (selectTables conv onlyProp G)[j] =
      (G[j]'(by simpa using hj)).selectRules conv onlyProp := by
  unfold selectTables at *
  split at hj <;> simp_all [GeneratedMemberG.selectRules, RecursorConvention.select]

/-- The selected package retains the entire spine, including one minor for every
constructor of every member, even if this member has no computation rules. -/
theorem generated_table {k : Nat} (P : List (OpenBinderH GenHead)) (sorts : Fin k → GenSortT k)
    (bl rl : List ULevel) (rn : List Name) (elim : ULevel) (kf : Bool) (j : Fin k) :
    let G := GenerateViewsT P sorts bl rl rn elim kf
    let m := G[j.val]'(by simp [G, GenerateViewsT])
    let out := m.selectRules conv onlyProp
    out.type = m.type ∧ out.universes = rn ∧ out.nparams = P.length ∧
    out.nindices = (sorts j).indices.length ∧ out.nmotives = k ∧
    out.nminors = ((List.ofFn (fun j : Fin k => j)).flatMap fun i =>
      (sorts i).ctors.map fun _ => ()).length ∧ out.k = kf ∧
    conv.Table onlyProp out.rules
      (out.rules = m.rules ∧ out.rules.length = (sorts j).ctors.length) := by
  intro G m out
  have hr : m.rules.length = (sorts j).ctors.length := by
    simp only [m, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta, List.length_map]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?table⟩
  case table =>
    exact RecursorConvention.select_table
      (P := fun rs => rs = m.rules ∧ rs.length = (sorts j).ctors.length) ⟨rfl, hr⟩
  all_goals simp only [out, GeneratedMemberG.selectRules, m, G, GenerateViewsT,
    List.getElem_map, List.getElem_ofFn, Fin.eta, List.length_flatMap, List.length_map]

/-- Reading a restored member preserves the spine and K bit. Only the selected rules
need public labels and readable right-hand sides. -/
theorem GeneratedMemberG.toMemberT?_parts {m : GeneratedMemberG} {out : GeneratedMemberT}
    (h : m.toMemberT? = some out) :
    ∃ nm ow, m.name = .name nm ∧ m.owner = .name ow ∧
    ∃ ty, m.type.toTerm? = some ty ∧
    ∃ rules, m.rules.mapM (fun (hd, nf, rhs) => do
      let .name cn := hd | none
      let rhs' ← rhs.toTerm?
      pure (⟨cn, nf, rhs'⟩ : Rule)) = some rules ∧
    (⟨nm, m.universes, ty, ow, m.nparams, m.nindices, m.nmotives, m.nminors, m.k, rules⟩ :
      GeneratedMemberT) = out := by
  unfold toMemberT? at h
  cases hn : m.name with
  | privFam _ | privCtor _ _ | privRec _ => simp [hn] at h
  | name nm =>
    cases ho : m.owner with
    | privFam _ | privCtor _ _ | privRec _ => simp [hn, ho] at h
    | name ow =>
      refine ⟨nm, ow, rfl, rfl, ?_⟩
      simp only [hn, ho, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      exact h

end Model
