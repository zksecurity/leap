"""Declarations of every kind whose headers and bodies make universe names and bind names implicitly, and what Lean then knows of each constant they made: its
universe parameters, their order, and its type. A name belongs to the header, the body or the part after the body that made it, not to the next one."""
from random import Random

COMPONENT = 'universe names'

PRELUDE = '''import Lean
open Lean Elab Term Meta Command
/-- A sort of a new universe parameter, as Mathlib's `Type*`. -/
elab "TypeS" : term => do levelMVarToParam (.sort (.succ (← mkFreshLevelMVar)))
elab "SortS" : term => do levelMVarToParam (.sort (← mkFreshLevelMVar))
/-- The constants of a declaration, with their universe parameters. -/
elab "#univs " id:ident : command => do
  let ns ← getCurrNamespace
  let made := (← getEnv).constants.map₂.toList.filter fun (c, _) => (ns ++ id.getId).isPrefixOf (privateToUserName c)
  for (c, i) in made.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    let type ← liftTermElabM <| withOptions (pp.universes.set · true) <| Meta.ppExpr i.type
    logInfo m!"constant {privateToUserName c}.{i.levelParams.map toString} : {type.pretty (width := 100000)}"
set_option pp.explicit true
set_option linter.unusedVariables false
universe u v'''
SORTS = ['Type', 'Type u', 'Type v', 'Type _', 'Type _', 'TypeS', 'TypeS', 'SortS', 'Sort _', 'Type w', 'Type (max u v)', 'Type u_1']


def declarations(r: Random, n: int) -> tuple[str, list[str]]:
    def sort() -> str:
        return r.choice(SORTS)

    def binders(k: int) -> list[tuple[str, str]]:
        return [(f'α{i}', sort()) for i in range(k)]

    def body(vs: list[tuple[str, str]], depth: int = 2) -> str:
        a = r.choice(vs)[0]
        k = r.randrange(7 if depth else 6)
        if k == 0:
            return f'∃ (M : {sort()}), Nonempty (M → {a})'
        if k == 1:
            return f'∀ (M : {sort()}) (N : {sort()}), Nonempty (M → N → {a})'
        if k == 2:
            return f'(have h : ∀ (β : {sort()}), Nonempty (β → β) := fun _ => ⟨id⟩; Nonempty {a} ∨ True)'
        if k == 3:
            return f'(let P (β : {sort()}) : Prop := Nonempty (β → {a}); P Nat)'
        if k == 4:
            return f'Nonempty ({a} → PUnit)'
        if k == 5:
            return f'(∀ x : {a}, x = x)'
        return f'({body(vs, depth - 1)}) ∧ ({body(vs, depth - 1)})'

    def head(name: str, vs: list[tuple[str, str]], own: str) -> str:
        return f'{name}{own} ' + ' '.join(f'({x} : {s})' if r.random() < .7 else f'{{{x} : {s}}}' for x, s in vs)

    def declaration(i: int) -> str:
        d, vs = f'd{i}', binders(r.randrange(1, 4))
        own = '.{w}' if any(s == 'Type w' for _, s in vs) and r.random() < .7 else ''
        k = r.randrange(14)
        if k < 4:
            return f'def {head(d, vs, own)} : Prop := {body(vs)}'
        if k == 4:
            return (f'theorem {head(d, vs, own)} : ({body(vs)}) → True := by\n  intro _\n'
                    f'  have : ∀ (γ : {sort()}), Nonempty (γ → γ) := fun _ => ⟨id⟩\n  trivial')
        if k == 5:
            return (f'def {head(d, vs, own)} : Nat → Prop := go where\n  go : Nat → Prop\n    | 0 => {body(vs)}\n'
                    f'    | n + 1 => go n ∧ {body(vs)}')
        if k == 6:
            return (f'def {head(d, vs, own)} (n : Nat) : Prop :=\n  let rec loop (γ : {sort()}) : Nat → Prop\n    | 0 => Nonempty γ\n'
                    f'    | k + 1 => loop γ k ∧ {body(vs)}\n  loop Nat n')
        if k == 7:
            return (f'mutual\ndef {head(d, vs, own)} : Nat → Prop\n  | 0 => {body(vs)}\n  | n + 1 => {d}b Nat n\n'
                    f'def {head(d + "b", [("α0", "Type")], own)} : Nat → Prop\n  | 0 => {body([("α0", "Type")])}\n'
                    f'  | n + 1 => {body([("α0", "Type")])}\nend')
        if k == 8:
            return (f'inductive {head(d, vs, own)} : {r.choice(["Prop", "Type _", "Type (max u v)", "Type u"])}\n'
                    f'  | mk (h : {body(vs)})\n  | nk (β : {sort()}) (x : β)')
        if k == 9:
            return f'structure {head(d, vs, own)} where\n  carrier : {sort()}\n  prop : {body(vs)}\n  val : Nat := 3'
        if k == 10:
            return f'instance {head(d, vs, own)} : Nonempty (({body(vs)}) ∨ True) := ⟨.inr trivial⟩'
        if k == 11:
            return f'axiom {head(d, vs, own)} : {body(vs)}'
        if k == 12:
            return (f'def {head(d, vs, own)} (n : Nat) : Nat := if h : n = 0 then 0 else {d} {" ".join("(" + x + " := " + x + ")" for x, _ in vs)} (n - 1)\n'
                    # A sort left open here is refused by both.
                    f'termination_by (fun (_ : {r.choice([x for x in SORTS if "_" not in x])}) => n) PUnit\n'
                    f'decreasing_by\n  have : ∀ (γ : {sort()}), Nonempty (γ → γ) := fun _ => ⟨id⟩\n  simp_wf; omega')
        return f'variable (ξ{i} : {sort()}) in\ndef {head(d, vs, own)} (x : ξ{i}) (y : ζ{i}) : Prop := x = x ∧ y = y ∧ {body(vs)}'

    return PRELUDE, [f'{declaration(i)}\n#univs d{i}' for i in range(n)]
