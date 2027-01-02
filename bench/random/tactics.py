"""Proofs in which tactics, terms and conversions written in Lean alternate with leap's own, over goals that are split, solved, named alike, given up and
restored. Each says what it finds: the goals with their names, the hypotheses, and what of them is assigned. Then it leaves something itself: an assignment,
a new goal or unknown, another name, a context of its own, or a failure. What it finds must be what the proof before it left, and nothing of a branch that
was given up. After some proofs, Lean code goes through their saved states, forwards and backwards, and runs `simp` again in several goals of each, as
linters do: it must find in each what the tactic found there."""
from random import Random

COMPONENT = 'tactics'

PRELUDE = '''import Lean
open Lean Meta Elab Term Tactic Command
set_option linter.all false
set_option pp.mvars.levels false
def shows (g : MVarId) : MetaM MessageData := g.withContext do
  let mut out := m!"{(← g.getTag).eraseMacroScopes}:"
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      out := out ++ m!" ({d.userName.eraseMacroScopes} : {t}{if d.isLet then " :=" else ""}{if t.hasExprMVar then " …" else ""})"
  addMessageContextFull <| out ++ m!" ⊢ {← instantiateMVars (← g.getType)}, {(← getLocalInstances).size} instances"
elab "sees" : tactic => do
  for g in ← getGoals do logInfo (← shows g)
  logInfo m!"{(← getGoals).length} goals, depth {(← getMCtx).depth}"
elab "tries " t:tacticSeq : tactic => do
  let s ← saveState
  let r ← try evalTactic t; addMessageContextFull m!"{← (← getGoals).mapM fun g => shows g}" catch e => pure e.toMessageData
  s.restore
  logInfo m!"tried: {r}"
elab "wraps" : tactic => withMainContext do
  let g ← getMainGoal
  let new ← mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
  g.assign new
  replaceMainGoal [new.mvarId!]
elab "splits " n:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t ← g.getType
  let first ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True) n.getId
  let second ← mkFreshExprSyntheticOpaqueMVar t n.getId
  g.assign (← mkAppM ``And.right #[← mkAppM ``And.intro #[first, second]])
  replaceMainGoal [second.mvarId!, first.mvarId!]
elab "names " n:ident : tactic => do (← getMainGoal).setTag n.getId
elab "renames " n:ident : tactic => withMainContext do
  let some d := (← getLCtx).lastDecl | throwError "no hypothesis"
  replaceMainGoal [← (← getMainGoal).rename d.fvarId n.getId]
elab "opens " n:ident : tactic => withMainContext do
  let m ← mkFreshExprMVar (mkConst ``Nat) (userName := n.getId)
  let v ← mkFreshExprMVar (← mkEq m m)
  let (_, g) ← (← (← getMainGoal).assert n.getId (← mkEq m m) v).intro1P
  v.mvarId!.assign (← mkEqRefl m)
  replaceMainGoal [g]
elab "closes " k:num : tactic => withMainContext do
  for d in ← getLCtx do
    let some (_, m, _) := (← instantiateMVars d.type).eq? | continue
    if m.isMVar then logInfo m!"{← isDefEq m (mkNatLit k.getNat)}"; return
  logInfo "nothing open"
elab "without" : tactic => withMainContext do
  let some d := (← getLCtx).getAt? 1 | throwError "no variable"
  let t ← (← getMainGoal).getType
  let (n, r) ← withLCtx ((← getLCtx).erase d.fvarId) (← getLocalInstances) do return ((← getLCtx).getFVarIds.size, ← whnf t)
  logInfo m!"{n} left, {r}"
elab "deeper" : tactic => withMainContext do
  let t ← (← getMainGoal).getType
  logInfo m!"{← withNewMCtxDepth do let m ← mkFreshExprMVar (mkSort .zero); let r ← isDefEq m t; return m!"{r} {← instantiateMVars m} {(← getMCtx).depth}"}"
elab "fails" : tactic => withMainContext do
  logInfo (← shows (← getMainGoal))
  throwError "{← getMainGoal} fails"
elab "term! " t:term : term => do
  let e ← elabTerm t none
  logInfo m!"{e} : {← inferType e}, {(← getLCtx).getFVarIds.size} locals"
  return e
elab "sides" : conv => withMainContext do
  let (l, r) ← Conv.getLhsRhs
  logInfo m!"{← instantiateMVars l} to {r.isMVar}"
elab "again " cmd:command : command => do
  elabCommand cmd
  let mut states := #[]
  for tree in ← getInfoTrees do
    states := tree.foldInfo (init := states) fun ci info acc => match info with
      | .ofTacticInfo i => acc ++ #[(ci, i.mctxBefore, i.goalsBefore), (ci, i.mctxAfter, i.goalsAfter)]
      | _ => acc
  let some step := [9, 7, 5, 3, 1].find? (states.size / · ≥ 6) | return
  let picked := ((Array.range states.size).filter (· % step == 0)).filterMap (states[·]?) |>.extract 0 12
  for (ci, mctx, goals) in picked ++ picked.reverse do
    for g in goals.take 3 do
      let some decl := mctx.decls.find? g | logInfo "no goal"
      let m ← liftCoreM <| ci.runMetaM decl.lctx do withMCtx mctx do
        let found ← shows g
        let (e, used) ← try
            let (r, stats) ← simp (← instantiateMVars (← g.getType)) (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]))
            pure (r.expr, stats.usedTheorems.toArray.map (·.key) |>.qsort Name.lt)
          catch _ => pure (mkConst ``False, #[])
        return m!"{found}, {← ppExpr e} by {used}"
      logInfo m
def shut (_ : Nat) : Prop := True
theorem shut_intro (n : Nat) : shut n := trivial'''
NAMES = ['left', 'right', 'inl', 'mine']


def declarations(r: Random, n: int) -> tuple[str, list[str]]:
    def number() -> str:
        return r.choice(['a', 'b', 'a', str(r.randrange(4)), f'(a + {r.randrange(9)})', f'(b * {r.randrange(5)})', '(b + a)'])

    def prop(depth: int) -> str:
        k = r.randrange(9)
        if depth == 0 or k < 2:
            return r.choice([f'{number()} = {number()}', f'shut {number()}', 'True', f'{number()} ≤ {number()}'])
        if k < 5:
            return f'({prop(depth - 1)} ∧ {prop(depth - 1)})'
        if k < 7:
            return f'({prop(depth - 1)} → {prop(depth - 1)})'
        return f'({prop(depth - 1)} ∨ {prop(depth - 1)})' if k == 7 else f'(∃ x : Nat, x = {number()} ∧ {prop(depth - 1)})'

    def own(i: int) -> str:
        """A step of leap's own."""
        return r.choice([
            f'have h{i} : {number()} + 0 = {number()} + 0 := by simp', f'have h{i} : a + {i} = a + {i} := rfl', f'have h{i} := shut_intro {number()}',
            f'let x{i} := {number()}', f'obtain ⟨x{i}, h{i}⟩ : ∃ x, x = {number()} := ⟨_, rfl⟩', f'have i{i} : Inhabited (Fin ({i} + 1)) := ⟨0⟩',
            'constructor', 'constructor', 'refine ⟨?_, ?_⟩', f'refine ⟨?p{i}, ?q{i}⟩', f'refine ⟨{number()}, ?_, ?_⟩', f'intro h{i}', f'intro h{i}', 'left', 'right',
            f'rcases h{r.randrange(max(i, 1))} with h{i} | h{i}', f'cases h{r.randrange(max(i, 1))}', f'simp only [Nat.add_zero] at *', 'rotate_left', 'rotate_right', 'rfl', 'trivial',
            'assumption', 'omega', f'clear h{r.randrange(max(i, 1))}', f'suffices h{i} : {number()} = {number()} by exact (by first | assumption | exact sorry)',
            f'rw [Nat.add_comm a b]', f'show _', f'exact (fun h{i} => by first | exact h{i} | exact sorry)', f'by_cases h{i} : {number()} = {number()}',
            f'case {r.choice(NAMES)} => first | trivial | exact sorry', f'specialize h{r.randrange(max(i, 1))} (by trivial)'])

    def written(i: int) -> str:
        """A step that is written in Lean."""
        return r.choice([
            'sees', 'sees', 'wraps', 'wraps', f'splits {r.choice(NAMES)}', f'names {r.choice(NAMES)}', f'names {r.choice(NAMES)}', f'renames y{i}', f'opens h{i}', f'opens h{i}',
            f'closes {r.randrange(9)}', f'closes {r.randrange(9)}', 'without', 'deeper', 'fails', f'have h{i} := term! {number()}', f'have h{i} : {number()} = term! {number()} := sorry',
            'conv => sides', f'conv => lhs; sides'])

    def step(i: int, depth: int) -> str:
        k = r.randrange(16)
        if depth == 0 or k < 10:
            return written(i) if r.randrange(2) else own(i)
        inner = lambda count: '; '.join(f'({step(i, depth - 1)})' for _ in range(count))
        if k < 12:
            return f'first | ({inner(3)}; fail) | ({inner(2)})'
        if k == 12:
            return f'tries ({inner(3)})'
        if k == 13:
            return f'all_goals try ({inner(1)})'
        return f'any_goals ({inner(1)})' if k == 14 else f'try ({inner(2)}; fail)'

    out = []
    for k in range(n):
        steps = ''.join(f'\n  try ({step(i, 2)})' for i in range(r.randrange(8, 26)))
        out.append(f'{r.choice(["", "", "again "])}example (a b : Nat) (h : {prop(1)}) : {prop(3)} := by{steps}\n  all_goals sees\n  all_goals sorry')
    return PRELUDE, out
