"""Simplifications that call simprocs written in Lean, many in one run: each says what it finds of the calls before it, leaves something itself, and may
fail, catch its own failure, or simplify another goal with its run. What a call finds must be what the calls before it in the run left, and nothing of a
run that failed. The theorems it finds are those of the place the run is at: with the hypotheses it went under, without what the call erases. Each also
traces, among the traces of the simplifier, and can change the options and the reference for the goal that it simplifies. Some runs are started by Lean code."""
from random import Random

COMPONENT = 'simprocs'

PRELUDE = '''import Lean
open Lean Meta Simp
set_option linter.all false
def w0 (n : Nat) : Nat := n
def w1 (n : Nat) : Nat := n
def w2 (n : Nat) : Nat := n
def w3 (n : Nat) : Nat := n
def w4 (n : Nat) : Nat := n
theorem w4_small (n : Nat) (h : n < 5) : w4 n = n := rfl
meta def found : MetaM MessageData := do
  let made : Nat := (← getMCtx).decls.foldl (init := 0) fun n _ d => if d.userName == `made then n + 1 else n
  let env ← getEnv
  return m!"{made} made, {(List.range 12).filter fun i => env.contains (.num `aux i)} added, {(← getLCtx).getFVarIds.size} locals, depth {(← getMCtx).depth}"
meta def leave (e : Expr) : MetaM Unit := do
  let i := (← getNatValue? e).getD 11
  discard <| mkFreshExprMVar (mkConst ``Nat) (userName := `made)
  unless (← getEnv).contains (.num `aux i) do
    addDecl <| .thmDecl { name := .num `aux i, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
dsimproc_decl leaves (w0 _) := fun e => do
  logInfo m!"leaves {e}: {← found}, at {(← getRef).getKind}"
  trace[Meta.Tactic.simp] "leaves {e}"
  leave e.appArg!
  return .done e.appArg!
simproc_decl catches (w1 _) := fun e => do
  try
    leave e.appArg!
    if ((← getNatValue? e.appArg!).getD 1) % 2 == 0 then throwError "even"
    logInfo m!"catches {e}: {← found}"
  catch _ => logInfo m!"caught {e}: {← found}"
  return .visit { expr := e.appArg! }
simproc_decl discharges (w2 _) := fun e => do
  leave e.appArg!
  let goal ← mkEq (mkApp (mkConst ``w0) e.appArg!) e.appArg!
  let m ← getMethods
  let traces := (← getTraces).size
  trace[Meta.Tactic.simp] "before {e}"
  let r ← match (← getNatValue? e.appArg!).getD 9 % 4 with
    | 0 => withOptions (·.setBool `trace.Meta.Tactic.simp.rewrite false) (m.discharge? goal)
    | 1 => withRef (← getRef)[0] (m.discharge? goal)
    | 2 => withTraceNode `Meta.Tactic.simp (fun _ => return "inside") (m.discharge? goal)
    | _ => m.discharge? goal
  trace[Meta.Tactic.simp] "after {e}"
  logInfo m!"discharges {e}: {r.isSome}, {← found}, {(← getTraces).size - traces} traces"
  return .visit { expr := e.appArg! }
simproc_decl fails (w3 _) := fun e => do
  leave e.appArg!
  logInfo m!"fails {e}: {← found}"
  if ((← getNatValue? e.appArg!).getD 1) % 3 == 0 then throwError "{e} fails"
  return .continue (some { expr := e.appArg! })
simproc_decl sees (w4 _) := fun e => do
  let t := (← getContext).simpTheorems
  let hyps := t.foldl (init := 0) fun n t => n + (t.lemmaNames.toList.filter fun o => !(o matches .decl ..)).length
  logInfo m!"sees {e}: {t.size} sets, {hyps} hypotheses, {t.any (·.isDeclToUnfold ``Nat.pred)}, {t.any (·.erased.contains (.decl ``Nat.add_zero))}"
  return .continue
elab "lean_simp" names:(ppSpace ident)* : tactic => do
  let ctx ← Simp.mkContext (simpTheorems := #[{}]) (congrTheorems := ← getSimpCongrTheorems)
  let mut s : Simprocs := {}
  for n in names do s ← s.add n.raw.getId (post := true)
  trace[Meta.Tactic.simp] "start"
  let (r, _) ← simpGoal (← Elab.Tactic.getMainGoal) ctx #[s]
  trace[Meta.Tactic.simp] "end"
  Elab.Tactic.replaceMainGoal (r.map (·.2) |>.toList)'''
SIMPROCS = ['leaves', 'catches', 'discharges', 'fails', 'sees']
EXTRA = ['Nat.pred', '-Nat.add_zero', 'w4_small', 'Nat.add_comm', 'and_self', '*', 'if_pos']


def declarations(r: Random, n: int) -> tuple[str, list[str]]:
    def number(names: list[str], depth: int) -> str:
        k = r.randrange(8)
        if depth == 0 or k == 0:
            return r.choice([str(r.randrange(10)), *names])
        if k < 5:
            return f'w{r.choice([0, 0, 0, 1, 1, 2, 2, 3, 4, 4])} ({number(names, depth - 1)})'
        if k < 7:
            return f'({number(names, depth - 1)} + {number(names, depth - 1)})'
        return f'(if {number(names, depth - 1)} = {number(names, depth - 1)} then {number(names, depth - 1)} else {number(names, depth - 1)})'

    def prop(names: list[str], depth: int) -> str:
        k = r.randrange(7)
        x = f'x{len(names)}'
        if depth == 0 or k < 2:
            return f'{number(names, 3)} = {number(names, 2)}'
        if k < 4:
            return f'({prop(names, depth - 1)} {"∧" if k == 2 else "→"} {prop(names, depth - 1)})'
        if k == 4:
            return f'(∀ {x} : Nat, {prop([*names, x], depth - 1)})'
        if k == 5:
            return f'((fun {x} : Nat => {number([*names, x], 2)}) = fun {x} => {number([*names, x], 2)})'
        return f'(let {x} := {number(names, 1)}; {prop([*names, x], depth - 1)})'

    def simp() -> str:
        if r.random() < .15:
            return f'lean_simp {" ".join(r.sample(SIMPROCS, r.randrange(1, 4)))}'
        args = r.sample(SIMPROCS, r.randrange(1, 6)) + r.sample(EXTRA, r.choice([0, 0, 1, 2]))
        r.shuffle(args)
        args = [f'↓{a}' if a in SIMPROCS and r.random() < .25 else a for a in args]
        call = r.choice(['simp', 'simp only', 'simp only', 'simp +contextual', 'simp +zetaDelta', 'simp (maxDischargeDepth := 1)', 'simp_all', 'simp_all only', 'dsimp only'])
        if call.startswith(('simp_all', 'dsimp')):
            args = [a for a in args if a != '*'] if call.startswith('simp_all') else [a for a in args if a == 'leaves'] or ['leaves']
        elif call.endswith('only'):
            args = [a for a in args if not a.startswith('-')]
        # leap's dsimp keeps its answers from one place for the next, so that it calls a simproc once where stock calls it again.
        places = [''] if call.startswith('simp_all') else ['', ' at h'] if call.startswith('dsimp') else ['', '', '', ' at h', ' at h ⊢', ' at *']
        place = r.choice(places)
        return f'{call} [{", ".join(args)}]{place}'

    def declaration() -> str:
        tactic = f'first | {simp()} | {simp()} | skip' if r.random() < .5 else f'first | {simp()} | skip'
        # leap doesn't trace the attempts at congruence theorems (#1886), and `simp_all` names and orders the hypotheses that it changed in its own way.
        traced = 'simp_all' not in tactic and r.random() < .5
        trace = 'set_option trace.Meta.Tactic.simp true in\nset_option trace.Meta.Tactic.simp.congr false in\n' if traced else ''
        return f'{trace}example (a b : Nat) (h : {prop(["a", "b"], 1)}) : {prop(["a", "b"], 2)} := by\n  {tactic}\n  all_goals sorry'

    return PRELUDE, [declaration() for _ in range(n)]
