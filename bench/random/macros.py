"""Terms, `do` blocks and tactics written with the notations of Lean's core, whose macros leap has in Rust, and every macro expansion that their elaboration
made: the syntax before and after with its kinds, its source positions, and the scopes and preresolved names of its identifiers."""
from random import Random

COMPONENT = 'macros'

PRELUDE = '''import Lean
open Lean Elab Meta Command
namespace Expansions
def position : SourceInfo → String
  | .original _ p _ e => s!"@{p}-{e}"
  | .synthetic p e canonical => s!"~{p}-{e}{if canonical then "!" else ""}"
  | .none => ""
partial def full : Syntax → String
  | .missing => "missing"
  | .atom i v => s!"{v.quote}{position i}"
  | .ident i raw n pre => s!"`{raw}|{n}{pre.map fun
      | .decl n fs => s!"{n}{fs}"
      | .namespace n => s!"namespace {n}"}{position i}"
  | .node i k args => s!"({k}{position i}{String.join (args.toList.map fun a => " " ++ full a)})"
partial def expansions : InfoTree → Array String
  | .context _ t => expansions t
  | .hole _ => #["hole"]
  | .node i ts => (match i with
      | .ofMacroExpansionInfo i => #[s!"{full i.stx}\\n ⇒ {full i.output}"]
      | _ => #[]) ++ ts.toArray.flatMap expansions
/-- The macro expansions under the elaboration of `stx`, in order, and what it says. -/
def report (elaborate : TermElabM Unit) : CommandElabM Unit := do
  let (said, trees) ← runTermElabM fun _ => do
    let before ← getInfoState
    modifyInfoState fun s => { s with enabled := true, trees := {} }
    let said ← try elaborate; pure m!"elaborated" catch e => pure e.toMessageData
    let trees := (← getInfoState).substituteLazy.get.trees
    modifyInfoState fun _ => before
    return (said, trees)
  logInfo said
  logInfo (String.intercalate "\\n" (trees.toArray.flatMap expansions).toList)
end Expansions
elab "#expansions " t:term : command => Expansions.report do
  discard <| Term.withSynthesize <| Term.withoutErrToSorry <| Term.elabTerm t none
elab "#tactics " t:tacticSeq : command => Expansions.report do
  let goal ← mkFreshExprMVar (some (.const ``True []))
  discard <| Term.withoutErrToSorry <| Tactic.run goal.mvarId! (Tactic.evalTactic t)
set_option linter.unusedVariables false
structure Pt where (x y : Nat)
instance : Inhabited Pt := ⟨⟨0, 0⟩⟩'''


def declarations(r: Random, n: int) -> tuple[str, list[str]]:
    names = ['a', 'b', 'c', 'x', 'y', 'h']

    def paren(t: str) -> str:
        return f'({t})'

    def many(ty: str, depth: int, vs: dict[str, str], least: int = 0) -> str:
        return ', '.join(term(ty, depth, vs) for _ in range(r.randrange(least, 4)))

    def pattern(ty: str, vs: dict[str, str]) -> str:
        """A pattern of the type, its variables added to `vs`."""
        def var(of: str) -> str:
            if r.random() < .2:
                return '_'
            x = r.choice([x for x in names if x not in bound])
            bound.add(x)
            vs[x] = of
            return x
        bound: set[str] = set()
        if ty == 'Nat × Bool':
            return r.choice([lambda: f'({var("Nat")}, {var("Bool")})', lambda: f'⟨{var("Nat")}, {var("Bool")}⟩', lambda: var(ty)])()
        if ty == 'Pt':
            return r.choice([lambda: f'⟨{var("Nat")}, {var("Nat")}⟩', lambda: f'{{ x := {var("Nat")}, y := {var("Nat")} }}', lambda: var(ty)])()
        if ty == 'Option Nat':
            return r.choice([lambda: f'some {var("Nat")}', lambda: 'none', lambda: f'.some {var("Nat")}'])()
        if ty == 'List Nat':
            return r.choice([lambda: '[]', lambda: f'{var("Nat")} :: {var(ty)}', lambda: f'[{var("Nat")}, {var("Nat")}]'])()
        return var(ty)

    def binder(ty: str, vs: dict[str, str]) -> str:
        """A binder of a `fun`, its variables added to `vs`."""
        if r.random() < .4 and ty in ('Nat × Bool', 'Pt'):
            return pattern(ty, vs).replace('{ ', '{').replace(' }', '}') if ty == 'Nat × Bool' else f'({pattern(ty, vs)})'
        x = r.choice(names)
        vs[x] = ty
        return r.choice([f'({x} : {ty})', x, f'({x} : {ty})', f'({x})' if r.random() < .3 else x])

    def function(a: str, b: str, depth: int, vs: dict[str, str]) -> str:
        k = r.randrange(5)
        if k == 0 and a == b == 'Nat':
            return r.choice(['(· + 1)', '(2 * ·)', '(max · 3)', '(Nat.succ ·)', '(1 + (· * 2) 3 + ·)', '((·) + 1)'])
        if k == 1 and a in ('Option Nat', 'List Nat'):
            inner = dict(vs)
            p = pattern(a, inner)
            return f'(fun | {p} => {term(b, depth, inner)} | _ => {term(b, depth, vs)})'
        if k == 2:
            inner = dict(vs)
            return f'(fun {binder(a, inner)} => {term(b, depth, inner)} : {paren(a)} → {b})'
        if k == 3 and a == 'Nat':
            return f'(fun {{x y : Nat}} (z : Nat) => {term(b, depth, vs | {"x": "Nat", "y": "Nat", "z": "Nat"})}) (x := 1) (y := 2)'
        inner = dict(vs)
        return f'(fun {binder(a, inner)} => {term(b, depth, inner)})'

    def condition(depth: int, vs: dict[str, str]) -> str:
        return r.choice([lambda: term('Prop', 0, vs), lambda: f'{term("Nat", depth, vs)} {r.choice(["<", "≤", "=", "≠", ">", "≥", ">=", "<="])} {term("Nat", depth, vs)}',
                         lambda: term('Bool', depth, vs)])()

    def string(depth: int, vs: dict[str, str], kind: str = 's!') -> str:
        parts = [r.choice(['a ', '\\n', 'é', '\\{', ' = ']) if r.random() < .5 else '{' + term(r.choice(['Nat', 'Bool', 'String']), depth, vs) + '}' for _ in range(r.randrange(4))]
        return kind + '"' + ''.join(parts) + '"'

    def term(ty: str, depth: int, vs: dict[str, str]) -> str:
        own = [x for x, t in vs.items() if t == ty]
        if own and r.random() < .4:
            return r.choice(own)
        leaf = {'Nat': '1', 'Bool': 'true', 'Prop': 'True', 'String': '"s"', 'List Nat': '[]', 'Option Nat': 'none', 'Array Nat': '#[]', 'Pt': '(default : Pt)',
                'Nat × Bool': '(0, false)', 'Unit': '()', 'IO Nat': 'pure 1', 'BitVec 8': '3#8'}
        if depth <= 0:
            return f'({leaf[ty]})' if ' ' in leaf[ty] and leaf[ty][0] != '(' else leaf[ty]
        d = depth - 1

        def t(of: str) -> str:
            return term(of, d, vs)

        def bound(of: str, x: str, xty: str) -> str:
            return term(of, d, vs | {x: xty})
        any_ = [
            lambda: f'if {condition(d, vs)} then {t(ty)} else {t(ty)}',
            lambda: f'if h : {condition(d, vs)} then {t(ty)} else {t(ty)}',
            lambda: f'if _ : {condition(d, vs)} then {t(ty)} else {t(ty)}',
            lambda: (lambda inner: f'if let {pattern("Option Nat", inner)} := {t("Option Nat")} then {term(ty, d, inner)} else {t(ty)}')(dict(vs)),
            lambda: f'bif {t("Bool")} then {t(ty)} else {t(ty)}',
            lambda: f'show {ty} from {t(ty)}',
            lambda: f'show {ty} from by exact {t(ty)}',
            lambda: f'show {ty} by exact {t(ty)}',
            lambda: f'({t(ty)} : {ty})',
            lambda: f'have : Nat := {t("Nat")}; {t(ty)}',
            lambda: (lambda inner: f'let {pattern(r.choice(["Pt", "Nat × Bool"]), inner)} := {t("Pt")}; {term(ty, d, inner)}')(dict(vs)) if r.random() < .2
            else f'let c := {t("Nat")}; {bound(ty, "c", "Nat")}',
            lambda: f'{function("Nat", ty, d, vs)} <| {t("Nat")}',
            lambda: f'{t("Nat")} |> {function("Nat", ty, d, vs)}',
            lambda: f'{function(r.choice(["Nat × Bool", "Pt", "Option Nat", "List Nat"]), ty, d, vs)} {t("Nat × Bool")}' if r.random() < .3
            else f'{function("Option Nat", ty, d, vs)} {t("Option Nat")}',
        ]
        own_ = {
            'Nat': [
                *[lambda op=op: f'{t("Nat")} {op} {t("Nat")}' for op in ('+', '-', '*', '/', '%', '^', '<<<', '>>>', '&&&', '|||', '^^^')],
                lambda: f'{t("Nat × Bool")}.1', lambda: f'{t("Pt")}.x', lambda: f'{t("List Nat")}[0]!', lambda: f'{t("List Nat")}[{t("Nat")}]?.getD 0',
                lambda: f'{t("Array Nat")}[{t("Nat")}]!', lambda: f'#[1, 2, 3][{r.choice(["0", "1"])}]', lambda: f"#[1, 2][0]'(by decide)",
                lambda: f'{t("List Nat")}.length', lambda: f'({t("List Nat")} |>.map {function("Nat", "Nat", d, vs)}).length', lambda: f'{t("List Nat")} |>.length',
                lambda: f'({function("Nat", "Nat", d, vs)} ∘ {function("Nat", "Nat", d, vs)}) {t("Nat")}', lambda: f'(- 3 + ({t("Nat")} : Int)).toNat',
                lambda: f'Id.run do {doblock(d, vs)}', lambda: f'Id.run do {doblock(d, vs)}'],
            'Bool': [
                *[lambda op=op: f'{t("Bool")} {op} {t("Bool")}' for op in ('&&', '||', '==', '!=')],
                lambda: f'!{t("Bool")}', lambda: f'({t("Nat")} == {t("Nat")})', lambda: f'decide ({condition(d, vs)})', lambda: f'{t("Nat")} != {t("Nat")}',
                lambda: f'{t("Option Nat")} matches some _', lambda: f'({t("List Nat")}.any {function("Nat", "Bool", d, vs)})'],
            'Prop': [
                *[lambda op=op: f'{t("Prop")} {op} {t("Prop")}' for op in ('∧', '∨', '↔', '→', '/\\', '\\/', '<->', '=', '≠')],
                *[lambda op=op: f'{t("Nat")} {op} {t("Nat")}' for op in ('<', '≤', '=', '≠', '>', '≥', '>=', '<=', '∣')],
                lambda: f'¬ {t("Prop")}', lambda: f'¬{t("Prop")}', lambda: f'∀ a, a = {bound("Nat", "a", "Nat")}', lambda: f'∀ (a : Nat) (b : Bool), {bound("Prop", "a", "Nat")}',
                lambda: f'∀ a < 3, {bound("Prop", "a", "Nat")}', lambda: f'∀ a ∈ {t("List Nat")}, {bound("Prop", "a", "Nat")}', lambda: f'∀ a b : Nat, {bound("Prop", "b", "Nat")}',
                lambda: f'∃ a, a = {bound("Nat", "a", "Nat")}', lambda: f'∃ (a : Nat) (b : Bool), {bound("Prop", "a", "Nat")}', lambda: f'∃ a b : Nat, {bound("Prop", "a", "Nat")}',
                lambda: f'∃ a > 2, {bound("Prop", "a", "Nat")}', lambda: f'{t("Nat")} ∈ {t("List Nat")}', lambda: f'{t("Nat")} ∉ {t("List Nat")}',
                lambda: f'{t("List Nat")} ⊆ {t("List Nat")}', lambda: f'{t("Bool")}'],
            'String': [lambda: string(d, vs), lambda: string(d, vs), lambda: f'{t("String")} ++ {t("String")}', lambda: f'toString {t("Nat")}', lambda: f'(toString {string(d, vs, "f!")})'],
            'List Nat': [lambda: f'[{many("Nat", d, vs)}]', lambda: f'[{many("Nat", d, vs, 1)},]', lambda: f'{t("Nat")} :: {t("List Nat")}', lambda: f'{t("List Nat")} ++ {t("List Nat")}',
                         lambda: f'{function("Nat", "Nat", d, vs)} <$> {t("List Nat")}',
                         lambda: f'{t("List Nat")}.map {function("Nat", "Nat", d, vs)}'],
            'Option Nat': [lambda: f'some {t("Nat")}', lambda: f'{t("Option Nat")} <|> {t("Option Nat")}', lambda: f'{t("Option Nat")} >>= {function("Nat", "Option Nat", d, vs)}',
                           lambda: f'{function("Nat", "Nat", d, vs)} <$> {t("Option Nat")}', lambda: f'(· + ·) <$> {t("Option Nat")} <*> {t("Option Nat")}',
                           lambda: f'{t("Option Nat")} <* {t("Option Nat")}', lambda: f'{t("Option Nat")} *> {t("Option Nat")}', lambda: f'{t("Option Nat")} >>> {t("Option Nat")}' if r.random() < .1 else f'{t("Option Nat")} >> {t("Option Nat")}',
                           lambda: f'do {doblock(d, vs)}', lambda: f'{t("List Nat")}[{t("Nat")}]?'],
            'Array Nat': [lambda: f'#[{many("Nat", d, vs)}]', lambda: f'#[{many("Nat", d, vs, 1)},]', lambda: f'{t("Array Nat")} ++ {t("Array Nat")}', lambda: f'{t("Array Nat")} ++ {t("List Nat")}',
                          lambda: f'#[{", ".join(["1"] * r.randrange(7, 19))}]'],
            'Pt': [lambda: f'{{ x := {t("Nat")}, y := {t("Nat")} }}', lambda: f'{{ {t("Pt")} with x := {t("Nat")} }}', lambda: f'⟨{t("Nat")}, {t("Nat")}⟩', lambda: f'{{ x := {t("Nat")}, y := 1 : Pt }}',
                   lambda: f'{{ {t("Pt")}, {t("Pt")} with }}', lambda: f'{{ (default : Pt) with y := {t("Nat")} }}'],
            'Nat × Bool': [lambda: f'({t("Nat")}, {t("Bool")})', lambda: f'⟨{t("Nat")}, {t("Bool")}⟩', lambda: f'(·, {t("Bool")}) {t("Nat")}', lambda: f'(({t("Nat")}, {t("Nat")}, {t("Bool")}) : Nat × Nat × Bool).2'],
            'Unit': [lambda: '()'],
        }[ty]
        return paren(r.choice(any_ if r.random() < .3 else own_)())

    def doblock(depth: int, vs: dict[str, str]) -> str:
        """A `do` block's items, in one line, of type Nat in the monad."""
        items, d, vs, mutable = [], depth - 1, dict(vs), []

        def t(of: str) -> str:
            return term(of, d, vs)

        def step() -> str:
            k = r.randrange(6)
            if k == 0 or not mutable:
                return r.choice(['pure ()', 'let _ := 1', f'let _ ← pure {t("Nat")}'])
            x = r.choice(mutable)
            return r.choice([f'{x} := {t("Nat")}', f'{x} := {x} + {t("Nat")}', f'{x} ← pure {t("Nat")}', f'{x} := {x} + (← pure {t("Nat")})'])
        for _ in range(r.randrange(1, 5)):
            k = r.randrange(13)
            if k < 2:
                x = r.choice(['m', 'k'])
                if x not in mutable:
                    items.append(f'let mut {x} := {t("Nat")}')
                    vs[x] = 'Nat'
                    mutable.append(x)
            elif k == 2:
                items.append(f'if {condition(d, vs)} then {step()}')
            elif k == 3:
                items.append(f'if {condition(d, vs)} then {step()} else {step()}')
            elif k == 4:
                items.append(f'if {condition(d, vs)} then {step()} else if {condition(d, vs)} then {step()} else if h : {condition(d, vs)} then {step()} else {step()}')
            elif k == 5:
                inner = dict(vs)
                p = pattern('Option Nat', inner)
                items.append(f'if let {p} := {t("Option Nat")} then {step()}' + r.choice(['', f' else {step()}']))
            elif k == 6:
                items.append(f'if let {pattern("Nat × Bool", dict(vs))} ← pure {t("Nat × Bool")} then {step()}')
            elif k == 7:
                items.append(f'for i in {t("List Nat")} do {step()}')
            elif k == 8:
                items.append(r.choice([f'for i in [0:3], j in {t("List Nat")} do {step()}', f'for h : i in {t("List Nat")} do {step()}',
                                       f'for {pattern("Nat × Bool", dict(vs))} in [{t("Nat × Bool")}] do {step()}', f'for i in [0:{t("Nat")}:2] do {step()}']))
            elif k == 9:
                items.append(f'unless {condition(d, vs)} do {step()}')
            elif k == 10:
                x = r.choice(['a', 'b'])
                items.append(r.choice([f'let {x} ← pure {t("Nat")}', f'let {x} := {t("Nat")}', f'let {x} : Nat ← pure {t("Nat")}', f'have {x} := {t("Nat")}']))
                vs[x] = 'Nat'
            elif k == 11:
                items.append(f'let {pattern("Nat × Bool", vs)} ← pure {t("Nat × Bool")}')
            else:
                items.append(f'when {t("Bool")} do {step()}' if r.random() < .1 else step())
        items.append(r.choice([f'return {t("Nat")}', f'pure {t("Nat")}', f'if {condition(d, vs)} then return {t("Nat")} else pure {t("Nat")}']))
        return ''.join(f'\n    {i}' for i in items)

    def tactic(depth: int) -> str:
        sub = depth - 1
        if depth <= 0:
            return r.choice(['trivial', 'skip', 'exact True.intro', 'constructor', 'exact ⟨⟩', 'rfl', 'decide', 'assumption', 'done'])

        def q() -> str:
            return tactic(sub)

        def v(ty: str = 'Nat') -> str:
            return term(ty, 1, {})
        return r.choice([
            lambda: f'have h : {v("Prop")} := by first | decide | sorry', lambda: f'have := {v()}', lambda: f'have h := {v()}', lambda: f'obtain ⟨a, b⟩ := {v("Nat × Bool")}',
            lambda: f'let a := {v()}', lambda: f'let ⟨a, b⟩ := {v("Pt")}', lambda: f'suffices h : True from h', lambda: f'suffices True by exact this', lambda: 'show True', lambda: 'show True; trivial',
            lambda: f'({q()}; {q()})', lambda: f'· {q()}', lambda: f'try {q()}', lambda: f'first | {q()} | {q()}', lambda: f'repeat {r.choice(["constructor", "trivial", "intro", "exact ⟨⟩"])}', lambda: f'iterate 2 {q()}', lambda: f'any_goals {q()}',
            lambda: f'all_goals {q()}', lambda: f'{q()} <;> {q()}', lambda: f'if h : {v("Prop")} then {q()} else {q()}', lambda: f'if {condition(0, {})} then {q()} else {q()}',
            lambda: f'by_cases h : {condition(0, {})}', lambda: f'rcases {v("Nat × Bool")} with ⟨a, _ | _⟩', lambda: f'match {v("Option Nat")} with | some a => {q()} | none => {q()}',
            lambda: f'cases {v("Option Nat")} with | none => {q()} | _ => {q()}', lambda: f'refine ?_', lambda: f'refine (fun _ => ?_) {v()}', lambda: 'refine_lift ?_', lambda: "exact (by trivial : True)",
            lambda: f'exists_ok' if r.random() < .05 else 'apply id', lambda: f'generalize h : {v()} = z', lambda: f'simp only [Nat.add_comm]' if r.random() < .3 else 'simp',
            lambda: f'and_intros', lambda: 'infer_instance', lambda: f'have h : 1 = 1 := by rfl', lambda: f'rw [show 1 + 1 = 2 from rfl]' if r.random() < .5 else 'rw [← Nat.add_comm 1 2] at *',
            lambda: f'nofun' if r.random() < .5 else 'nomatch 1', lambda: f'exfalso', lambda: f'subst_vars', lambda: 'intros', lambda: f'haveI := {v()}; {q()}', lambda: f'letI a := {v()}; {q()}',
            lambda: f'calc True\n      _ ↔ True := Iff.rfl', lambda: 'rename_i x', lambda: f'conv => skip', lambda: f'ac_rfl', lambda: f'false_or_by_contra', lambda: f'repeat\' {r.choice(["constructor", "trivial"])}',
        ])()

    def declaration() -> str:
        if r.random() < .3:
            return '#tactics\n' + '\n'.join('  ' + tactic(2) for _ in range(r.randrange(1, 4)))
        ty = r.choice(['Nat', 'Nat', 'Bool', 'Prop', 'Prop', 'String', 'List Nat', 'Option Nat', 'Option Nat', 'Array Nat', 'Pt', 'Nat × Bool'])
        return f'#expansions ({term(ty, r.randrange(1, 4), {})} : {ty})'

    return PRELUDE, [declaration() for _ in range(n)]
