"""Functions by overlapping patterns on indexed families, structures, literals and lists, and the statements of the equations of the functions and of their
matches. Those of a later alternative have a hypothesis for each earlier one that overlaps it, simplified."""
from random import Random

COMPONENT = 'match equations'

PRELUDE = '''import Lean
set_option match.ignoreUnusedAlts true
-- The comparison is about equations; an error about a pattern names its unknowns, which leap numbers otherwise.
set_option pp.mvars false
set_option linter.unusedVariables false
inductive V (α : Type) : Nat → Type | nil : V α 0 | cons {n : Nat} (a : α) (v : V α n) : V α (n + 1)
def all (n : Nat) : Fin n → Bool := fun _ => true
inductive G {n : Nat} (κ : Fin n → Bool) where | g (b : Bool) | h (i : Fin n)
inductive Q : (n : Nat) → (Fin n → Bool) → Type
  | rel (n : Nat) : Q n (all n)
  | sel {n : Nat} {κ : Fin n → Bool} (φ : G κ) (q : Q n κ) : Q n κ
  | sum {n : Nat} {κ : Fin n → Bool} (p q : Q n κ) : Q n κ
  | ded {n : Nat} (q : Q n (all n)) : Q n (all n)
  | add {a b : Nat} (p : Q a (all a)) (q : Q b (all b)) : Q (a + b) (all (a + b))
inductive S | str (s : String) | num (n : Nat) | two (a b : S) | lst (l : List S) | opt (o : Option Nat)
open Lean Meta Elab Command in
/-- The equations of a function and of its matches. -/
elab "#eqns " f:ident : command => liftTermElabM do
  let n := f.getId
  unless (← getEnv).contains n do logInfo m!"{n} failed"; return
  let ms := (← getConstInfo n).value!.getUsedConstants.filter fun c => (c.toString.splitOn "match_").length > 1
  let eqns := (← getEqnsFor? n).getD #[] ++ (← ms.mapM fun m => return (← Match.getEquationsFor m).eqnNames).flatten
  for e in eqns do logInfo m!"{e.componentsRev.head!} : {(← getConstInfo e).type}"'''
FUNCTIONS = [
    # A proof about the arguments can exclude that two alternatives overlap.
    ('(n m : Nat) → n ≠ m → Nat', ['Nat', 'Nat', '_']), ('(n m : Nat) → n < m → Bool → Nat', ['Nat', 'Nat', '_', 'Bool']),
    ('(a b : Option Nat) → a ≠ b → Nat', ['Option', 'Option', '_']), ('(a b : Bool) → (n : Nat) → a ≠ b → Nat', ['Bool', 'Bool', 'Nat', '_']),
    ('{n : Nat} → {κ : Fin n → Bool} → Q n κ → Nat', ['_', '_', 'Q']),
    ('{n : Nat} → {κ : Fin n → Bool} → Q n κ → Bool → Nat', ['_', '_', 'Q', 'Bool']),
    ('{n : Nat} → {κ : Fin n → Bool} → Q n κ → Q n κ → Nat', ['_', '_', 'Q', 'Q']),
    ('(n : Nat) → V Bool n → Nat', ['Nat', 'V']),
    ('{n : Nat} → V Bool n → V Bool n → Nat', ['_', 'V', 'V']),
    ('S → Nat', ['S']),
    ('S → S → Nat', ['S', 'S']),
    ('Nat → Nat → Bool → Nat', ['Nat', 'Nat', 'Bool']),
    ('Option Nat → S → Nat', ['Option', 'S']),
]


def declarations(r: Random, n: int) -> tuple[str, list[str]]:
    count = 0

    def var() -> str:
        nonlocal count
        count += 1
        return f'x{count}'

    def pattern(ty: str, depth: int) -> str:
        def sub(t: str, less: int = 1) -> str:
            return pattern(t, max(0, depth - less))
        if ty == '_':
            return '_'
        if depth == 0 or r.random() < .35:
            return r.choice([var(), var(), '_'])
        choices = {
            'Q': [lambda: f'(.rel {sub("Nat", 9)})', lambda: f'(.sel {sub("G")} {sub("Q")})', lambda: f'(.sel {sub("G")} {sub("Q")})',
                  lambda: f'(.sum {sub("Q")} {sub("Q")})', lambda: f'(.ded {sub("Q")})', lambda: f'(.add {sub("Q")} {sub("Q")})'],
            'G': [lambda: f'(.g {sub("Bool")})', lambda: f'(.h {sub("Fin", 9)})'],
            'V': [lambda: '.nil', lambda: f'(.cons {sub("Bool")} {sub("V")})'],
            'Bool': [lambda: 'true', lambda: 'false'],
            'Nat': [lambda: '0', lambda: '1', lambda: '5', lambda: f'({sub("Nat", 9)} + 1)', lambda: f'({sub("Nat", 9)} + 2)'],
            'S': [lambda: '(.str "a")', lambda: '(.str "b")', lambda: f'(.num {sub("Nat")})', lambda: f'(.two {sub("S")} {sub("S")})',
                  lambda: f'(.lst [{sub("S")}])', lambda: f'(.lst ({sub("S")} :: {var()}))', lambda: f'(.opt (some {sub("Nat")}))', lambda: '(.opt none)'],
            'Option': [lambda: 'none', lambda: f'(some {sub("Nat")})'],
        }
        return r.choice(choices[ty])()

    def declaration(i: int) -> str:
        ty, columns = r.choice(FUNCTIONS)
        alts = [', '.join(pattern(c, r.randrange(0, 4)) for c in columns) for _ in range(r.randrange(2, 6))] + [', '.join('_' for _ in columns)]
        return '\n'.join([f'def f{i} : {ty}', *(f'  | {a} => {j}' for j, a in enumerate(alts)), f'#eqns f{i}'])

    return PRELUDE, [declaration(i) for i in range(n)]
