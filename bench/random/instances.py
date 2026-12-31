"""Declarations that search for instances, several in one, of types built from the same parts, at and around the limit of an instance's size. The answer of a
search must not depend on the searches before it."""
from random import Random

COMPONENT = 'instance search'

PRELUDE = '''inductive Tag | a | b deriving DecidableEq, Repr, Inhabited, Hashable, Ord
def Wrapped : Type := Option (Bool × Tag)
instance : DecidableEq Wrapped := inferInstanceAs (DecidableEq (Option (Bool × Tag)))
abbrev Short : Type := Bool × Tag ⊕ Bool
structure Pt (α : Type) where (x y : α) deriving DecidableEq, Repr, Hashable
class Weird (α : Type) where w : Nat
instance [Inhabited α] [DecidableEq α] : Weird (α × β) := ⟨0⟩
instance [Weird α] : Weird (List α) := ⟨1⟩
instance (priority := low) : Weird Bool := ⟨2⟩
instance [DecidableEq α] : Weird (Option α) := ⟨3⟩
instance : Weird Tag := ⟨4⟩
instance [Weird α] [Weird β] [Repr α] : Weird (α ⊕ β) := ⟨5⟩'''
ATOMS = ['Bool', 'Tag', 'Nat', 'Wrapped', 'Short', 'Unit', '(Fin 3)', 'String']
CLASSES = ['DecidableEq', 'DecidableEq', 'Repr', 'Inhabited', 'Hashable', 'BEq', 'Weird', 'Weird', 'Nonempty']
SIZES = [128] * 40 + [20, 40, 60, 90, 200]


def declarations(r: Random, n: int) -> tuple[str, list[str]]:
    pool: list[str] = []

    def ty(depth: int) -> str:
        if pool and r.random() < .35:
            return r.choice(pool)
        if depth == 0 or r.random() < .2:
            return r.choice(ATOMS)
        k = r.randrange(7)
        if k < 4:
            t = f'({ty(depth - 1)} {"×" if k < 2 else "⊕"} {ty(depth - 1)})'
        else:
            t = f'({["Option", "List", "Pt"][k - 4]} {ty(depth - 1)})'
        if len(t) < 90 and r.random() < .3:
            pool.append(t)
            if len(pool) > 12:
                pool.pop(0)
        return t

    def declaration() -> str:
        size = r.choice(SIZES)
        limit = '' if size == 128 else f'set_option synthInstance.maxSize {size} in\n'
        if r.randrange(4) == 0:
            return f'{limit}#synth {r.choice(CLASSES)} {ty(3)}'
        types = [ty(r.randrange(1, 4)) for _ in range(r.randrange(1, 5))]
        binders = ' '.join(f'(x{i} y{i} : {t})' for i, t in enumerate(types))
        return f'{limit}example {binders} : Nat := ' + ' + '.join(f'(if x{i} = y{i} then 1 else 0)' for i in range(len(types)))

    return PRELUDE, [declaration() for _ in range(n)]
