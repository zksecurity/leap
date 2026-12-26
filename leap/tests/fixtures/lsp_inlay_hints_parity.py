"""Differential LSP test for auto-bound implicit inlay hints across all declaration forms
against stock Lean 4.37."""
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient, path_to_uri

leap_bin, stock_lake, project = sys.argv[1:]
project_dir = Path(project).resolve()
main_file = project_dir / "App" / "Main.lean"
main_uri = path_to_uri(main_file)

# Covers stock Lean's `tests/server_interactive/inlayHints.lean` plus mutual def, mutual inductive,
# class, anonymous/named instance, abbrev, opaque, standalone variable, and `autoImplicit false`.
SRC = """\
import Init

set_option autoImplicit true

inductive Foo (x : α) : β → β → Prop where
  | foo : Foo x a a

structure Bar (x : α) where
  bar (a : α) (b : β) : γ → Bar x

def f (a : α) : β := sorry

variable (f : Foo x b b) in
theorem g (_ : α) : n = 0 := sorry

example : α → α := id

axiom refl : x = x

abbrev myAbbrev (a : α) : α := a

opaque myOpaque (a : α) : α := a

class MyClass (x : α) where
  val : α

instance : MyClass x where
  val := x

instance myNamedInst : MyClass x where
  val := x

mutual
  def mutEven (k : Nat) (h : n = k) : Bool :=
    match k with
    | 0 => true
    | k' + 1 => mutOdd k' rfl
  def mutOdd (k : Nat) (h : m = k) : Bool :=
    match k with
    | 0 => false
    | k' + 1 => mutEven k' rfl
end

mutual
  inductive MutIndA (x : α) : β → Prop where
    | mkA : MutIndA x b
  inductive MutIndB (y : γ) : Prop where
    | mkB : MutIndB y
end

section
variable (v : α)
def useV : α := v
end

section
set_option autoImplicit false
def noAuto (x : Nat) : Nat := x
end

inductive NoBinders : β → Prop where
  | mk : NoBinders b

macro "mk_auto_def" : command => `(def macroAutoDef (x : α) : α := x)
mk_auto_def

macro "mk_auto_anon_inst" : command => `(instance : MyClass x where val := x)
mk_auto_anon_inst

macro "mk_auto_named_inst" : command => `(instance macroNamedInst : MyClass x where val := x)
mk_auto_named_inst

macro "mk_auto_example" : command => `(example : α → α := id)
mk_auto_example
"""


def norm_mvar_ids(obj):
    """Normalize internal metavariable numeric suffixes (`?m.123`, `?u.45`) in tooltips."""
    if isinstance(obj, str):
        return re.sub(r"(\?[A-Za-z_][A-Za-z0-9_]*)\.[0-9]+", r"\1", obj)
    if isinstance(obj, list):
        return [norm_mvar_ids(x) for x in obj]
    if isinstance(obj, dict):
        return {k: norm_mvar_ids(v) for k, v in obj.items()}
    return obj


def collect(label: str, cmd: list[str], extra_env: dict[str, str] | None = None) -> list:
    client = LspClient(cmd, project_dir, label=label, env=extra_env)
    client.start()
    try:
        client.initialize(main_uri)
        client.did_open(main_uri, SRC, version=1)
        client.wait_for_diagnostics(main_uri, 1)
        resp = client.request(
            "textDocument/inlayHint",
            {
                "textDocument": {"uri": main_uri},
                "range": {
                    "start": {"line": 0, "character": 0},
                    "end": {"line": SRC.count("\n"), "character": 0},
                },
            },
        )
        assert "error" not in resp, (label, resp)
        hints = resp.get("result") or []
        assert len(hints) >= 15, (label, f"expected >= 15 inlay hints, got {len(hints)}", hints)
        client.did_close(main_uri)
        assert client.shutdown_and_exit() == 0
        return norm_mvar_ids(hints)
    finally:
        client.close()


main_file.parent.mkdir(parents=True, exist_ok=True)
main_file.write_text(SRC)

stock_env = {k: v for k, v in os.environ.items() if not k.startswith("LEAP_")}
stock_hints = collect("stock", [stock_lake, "serve", "--", str(project_dir)], extra_env=stock_env)
leap_hints = collect("leap", [leap_bin, "serve"])

assert leap_hints == stock_hints, (
    f"inlayHint mismatch:\n"
    f"stock ({len(stock_hints)}): {stock_hints}\n"
    f"leap  ({len(leap_hints)}): {leap_hints}"
)
