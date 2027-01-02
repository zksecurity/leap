"""Definitional equality through reducers that discard expensive arguments."""

from random import Random

COMPONENT = 'kernel conversion'

PRELUDE = '''set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
structure ChoiceData where
  left : Nat
  right : Nat
def drain : Nat → Nat
  | 0 => 0
  | n + 1 => drain n
def leftRegular (x : ChoiceData) := x.left
def rightRegular (x : ChoiceData) := x.right
abbrev leftShort (x : ChoiceData) := x.left
abbrev rightShort (x : ChoiceData) := x.right
def leftMatch (x : ChoiceData) := match x with | ⟨a, _⟩ => a
def rightMatch (x : ChoiceData) := match x with | ⟨_, b⟩ => b
def chooseTrue (b : Bool) (x y : Nat) := if b then x else y
def hold (x : Nat) := x
abbrev shortHold (x : Nat) := x
def consume (x : Nat) : Prop := ∀ n : Nat, n ≤ x + n
def ratConsume (x : Nat) : Prop := ∀ n : Rat, n ≤ ((1234567890123 / 987654321 : Rat) + x) * n ^ 3
abbrev shortConsume (x : Nat) : Prop := ∀ n : Nat, n ≤ x + n'''


def declarations(r: Random, n: int) -> tuple[str, list[str]]:
    result = []
    for i in range(n):
        field = r.choice(['left', 'right'])
        pick = r.choice(['Regular', 'Short', 'Match', 'Field', 'Branch'])
        keep = str(r.randrange(20))
        size = r.choice([8, 63, 512, 2047, 2048, 2049, 4096])
        slow, fast = f'(drain {size})', str(r.randrange(1, 10))
        if r.getrandbits(1):
            slow, fast = fast, slow
        wrappers = r.choices(['hold', 'shortHold', 'id'], k=r.randrange(5))
        consumer = r.choice(['consume', 'shortConsume', 'ratConsume'])

        def expr(discard: str) -> str:
            a, b = (keep, discard) if field == 'left' else (discard, keep)
            record = f'(ChoiceData.mk {a} {b})'
            if pick == 'Branch':
                term = f'chooseTrue true {keep} {discard}'
            elif pick == 'Field':
                term = f'{record}.{field}'
            else:
                term = f'{field}{pick} {record}'
            for wrapper in wrappers:
                term = f'{wrapper} ({term})'
            return f'{consumer} ({term})'

        result.append(f'theorem conversion{i} (h : {expr(slow)}) : {expr(fast)} := h')
    return PRELUDE, result
