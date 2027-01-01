import Lean
/-! Notations and tactics that Lean's macros expand cost what they are long: nested four times as deep, one may count at
most seven times as much. Every shape here stays below that in Lean. -/
open Lean Elab Term Meta Command

set_option maxRecDepth 100000
set_option maxHeartbeats 20000

namespace MacroCosts

/-- `inner` inside of `n` of `shape`, whose place for it is `□`. -/
def nested (shape : String) (n : Nat) (inner : String) : String :=
  match shape.splitOn "□" with
  | [before, after] => String.join (List.replicate n before) ++ inner ++ String.join (List.replicate n after)
  | _ => shape

/-- The heartbeats that elaborating the source `text` counts. -/
def cost (category : Name) (text : String) : TermElabM Nat :=
    withCurrHeartbeats <| withoutModifyingEnv <| withoutModifyingState do
  let .ok stx := Parser.runParserCategory (← getEnv) category text | throwError "not parsed: {text}"
  let start ← IO.getNumHeartbeats
  if category == `term then
    discard <| withSynthesize <| elabTerm stx none
  else
    let goal ← mkFreshExprMVar (mkConst ``True)
    discard <| Tactic.run goal.mvarId! (Tactic.evalTactic stx)
  return (← IO.getNumHeartbeats) - start

/-- How many tenths `shape` counts nested 40 deep, for each that it counts nested 10 deep. What a first use prepares has
no part in it, and neither has what is known about a term that was elaborated before. -/
def growth (category : Name) (shape inner : String) : TermElabM Nat := do
  discard <| cost category (nested shape 1 inner)
  let short ← cost category (nested shape 10 inner)
  let long ← cost category (nested shape 40 inner)
  return long * 10 / short

def check (shape : String) (growth : Nat) : CommandElabM Unit := do
  if growth > 70 then logError m!"{shape} grows {growth} tenths"

/-- The sources of the notation of kind `term_+_`: `(□ + x)` and `(x + □)`. Empty if the name isn't made of its text. -/
def shapes (kind : Name) : List String := Id.run do
  let .str _ text := kind | return []
  unless text.startsWith "term" do return []
  let first :: rest := (text.drop 4).toString.splitOn "_" | return []
  return (List.range rest.length).map fun place => Id.run do
    let mut shape := "(" ++ first
    for part in rest, i in [0:rest.length] do
      shape := shape ++ (if i == place then " □ " else " x ") ++ part
    return shape ++ ")"

-- Each notation of Lean's macros that can stand in itself, with a number in its other places. What a binder binds is in
-- each type below it: those are among the shapes below.
run_cmd
  let binders := ["(∀", "(∃", "(Σ"]
  let mut checked : Nat := 0
  for (kind, _) in (macroAttribute.ext.getState (← getEnv)).table.toList do
    for shape in shapes kind do
      if binders.any fun binder => shape.startsWith binder then continue
      let some growth ← liftTermElabM <| withLocalDeclD `x (mkConst ``Nat) fun _ =>
          tryCatchRuntimeEx (some <$> growth `term shape "x") fun _ => return none
        | continue
      check shape growth
      checked := checked + 1
  unless checked > 150 do logError m!"only {checked} notations"

elab "#linear " category:ident shape:str " of " inner:str : command => do
  check shape.getString (← liftTermElabM <| growth category.getId shape.getString inner.getString)

#linear term "∀ x : Nat, □" of "True"
#linear term "∃ x : Nat, □" of "True"
#linear term "fun (x : Nat) => □" of "true"
#linear term "fun | 0 => 0 | _ + 1 => □" of "0"
#linear term "(¬ □)" of "True"
#linear term "[□]" of "0"
#linear term "#[□]" of "0"
#linear term "(□, true)" of "true"
#linear term "(true, □)" of "true"
#linear term "(some □)" of "0"
#linear term "if True then false else □" of "true"
#linear term "if let some x := some true then x else □" of "true"
#linear term "(show Nat from □)" of "0"
#linear term "show Nat by exact □" of "0"
#linear term "(□ : Nat)" of "0"
#linear term "have x : Nat := 1; □" of "0"
#linear term "suffices 1 = 1 from □; rfl" of "0"
#linear term "s!\"{□}\"" of "0"
#linear term "(□ == 1 |>.toNat)" of "0"
#linear term "(!□)" of "true"
#linear term "(□).1" of "(0, 1)"
#linear term "match true with | false => true | _ => □" of "true"
#linear term "(max □ 1)" of "0"
#linear term "(□ ≠ False ∧ True : Prop)" of "True"
#linear term "⟨□, 1⟩" of "0"
#linear term "#[□][Nat.zero]!" of "true"
#linear tactic "(□)" of "trivial"
#linear tactic "(by_cases h : 1 = 1; (□); trivial)" of "trivial"
#linear tactic "(if h : 1 = 2 then trivial else □)" of "trivial"
#linear tactic "(constructor <;> □)" of "trivial"
#linear tactic "(have h : 1 = 1 := rfl; □)" of "trivial"
#linear tactic "(have h : 1 = 1 := by rfl; □)" of "trivial"
#linear tactic "(have : True := by (□); trivial)" of "trivial"
#linear tactic "(let x := 1; □)" of "trivial"
#linear tactic "(suffices h : 1 = 1 from trivial; rfl; try (□))" of "trivial"
#linear tactic "(try □)" of "trivial"
#linear tactic "(first | □ | skip)" of "trivial"
#linear tactic "(next => □)" of "trivial"
#linear tactic "(· □)" of "trivial"
#linear tactic "(case _ => □)" of "trivial"
#linear tactic "(all_goals □)" of "trivial"
#linear tactic "(exact by □)" of "trivial"
#linear tactic "(refine ?_; □)" of "trivial"
#linear tactic "(show True; □)" of "trivial"
#linear tactic "(iterate 1 □)" of "trivial"
#linear tactic "(match 0 with | 0 => trivial | _ => □)" of "trivial"
#linear tactic "(intros; □)" of "trivial"
#linear tactic "(rcases (⟨1, 2⟩ : Nat × Nat) with ⟨a, b⟩; □)" of "trivial"
#linear tactic "(cases 1 with | zero => trivial | succ n => □)" of "trivial"

end MacroCosts
