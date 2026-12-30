import Lean

/-! Native `ppCategory` / `parenthesizeCategory` / `formatCategory` parity against stock Lean:
covers `ppExpr`, `ppTerm`, `parenthesizeTerm`, `formatTerm`, `ppExprWithInfos` (including large
`SubExpr.Pos` tags), options (`pp.parens`, `pp.unicode`, `format.unicode`, `pp.oneline`,
`pp.sanitizeNames`, `format.indent`, `trace.PrettyPrinter.*`), inaccessible-name sanitization,
`rawVal` preservation across `parenthesizeTerm`, source syntax with leading/trailing comments,
non-`term` categories (`tactic`, `command`, `level`), user `syntax` kinds, token-shadowing
identifiers under `local notation` and saved/restored environments, custom `@[parenthesizer]` /
`@[formatter]` inside `namespace Lean`, and custom `@[category_parenthesizer]` on nested categories. -/

open Lean PrettyPrinter Meta

private def sampleDecls : Array Name := #[
  ``Nat.add_assoc,
  ``Nat.mul_add,
  ``List.map_append,
  ``List.foldl_cons,
  ``Array.map_push,
  ``Option.bind_assoc
]

private def ppWithOpts (opts : Options) (e : Expr) (width : Nat := 80) : MetaM String :=
  withOptions (fun _ => opts) do
    let fmt ← PrettyPrinter.ppExpr e
    return fmt.pretty width

#eval show MetaM Unit from do
  for n in sampleDecls do
    let info ← getConstInfo n
    let ty := info.type
    let sDefault ← ppWithOpts {} ty 80
    let sNarrow ← ppWithOpts {} ty 40
    let sParens ← ppWithOpts (Options.empty.setBool `pp.parens true) ty 80
    let sAscii ← ppWithOpts (Options.empty.setBool `pp.unicode false) ty 80
    let sOneline ← ppWithOpts (Options.empty.setBool `pp.oneline true) ty 80
    let sNoSanitize ← ppWithOpts (Options.empty.setBool `pp.sanitizeNames false) ty 80
    let sIndent4 ← ppWithOpts (Options.empty.set `format.indent (4 : Nat)) ty 40
    IO.println s!"{n}|def={sDefault}|w40={sNarrow}|par={sParens}|asc={sAscii}|one={sOneline}|nosan={sNoSanitize}|ind4={sIndent4}"

-- Inaccessible names: `format.unicode` controls `x✝` vs ASCII sanitization; `pp.unicode` only affects
-- formatter tokens (`∀` vs `forall`).
#eval show Elab.Command.CommandElabM Unit from do
  let stx : TSyntax `term ← `(∀ x : Nat, x)
  let run (opts : Options) := Elab.Command.liftCoreM <|
    withOptions (fun _ => opts) (PrettyPrinter.ppTerm stx)
  let sDef ← run {}
  let sPpAscii ← run (Options.empty.setBool `pp.unicode false)
  let sFmtAscii ← run (Options.empty.setBool `format.unicode false)
  let sBothAscii ← run ((Options.empty.setBool `pp.unicode false).setBool `format.unicode false)
  IO.println s!"inacc|def={sDef.pretty}|ppAscii={sPpAscii.pretty}|fmtAscii={sFmtAscii.pretty}|both={sBothAscii.pretty}"

-- `parenthesizeTerm` + `formatTerm` directly, plus `rawVal` preservation on identifiers.
#eval show Elab.Command.CommandElabM Unit from do
  let stx : TSyntax `term ← `(«Nat».add 1 (2 + 3))
  let par ← Elab.Command.liftCoreM <| PrettyPrinter.parenthesizeTerm stx
  let fmt ← Elab.Command.liftCoreM <| PrettyPrinter.formatTerm par
  let rawKept := (par.reprint.getD "").contains '«'
  IO.println s!"par_fmt={fmt.pretty}|rawKept={rawKept}"

-- Source syntax with leading and trailing comments formatted via `formatTerm` / `ppTerm`:
-- 1. Parsed from this file directly (original `SourceInfo` over the active file's source string,
--    exercising native `push_token` comment handling).
-- 2. Parsed via `Parser.runParserCategory` over a fresh string (exercises fallback path).
elab "#pp_src " t:term : command => do
  let f1 ← Elab.Command.liftCoreM <| PrettyPrinter.formatTerm t
  let f2 ← Elab.Command.liftCoreM <| PrettyPrinter.ppTerm t
  logInfo m!"file_comments|fmt={repr f1.pretty}|pp={repr f2.pretty}"

#pp_src /- lead -/ (1 + /- mid -/ 2) -- trail

#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let src := "( /- lead -/ 1 + /- mid -/ 2 -- trail\n)"
  match Parser.runParserCategory env `term src "<comment>" with
  | .error e => throwError e
  | .ok stx =>
    let f1 ← Elab.Command.liftCoreM <| PrettyPrinter.formatTerm stx
    let f2 ← Elab.Command.liftCoreM <| PrettyPrinter.ppTerm ⟨stx⟩
    IO.println s!"comments|fmt={repr f1.pretty}|pp={repr f2.pretty}"

-- Every kind of declaration, and other builtin commands, whose parsers are the categories' own.
#eval show Elab.Command.CommandElabM Unit from do
  let cmds : Array (TSyntax `command) := #[
    ← `(command| theorem sampleThm {α : Type u} (x : α) (h : x = x) : x = x := by first | exact h | rfl),
    ← `(command| @[simp, inline] private noncomputable abbrev sampleAbbrev : Nat → Nat := fun n => n),
    ← `(command| /-- Its doc. -/ structure SampleStruct (α : Type u) extends Inhabited α where
        a : Nat := 0
        b : α
        deriving Repr),
    ← `(command| class SampleClass (α : Type u) : Type u where op : α → α → α),
    ← `(command| inductive SampleInd : Nat → Type where
        | zero : SampleInd 0
        | succ {n : Nat} (_ : SampleInd n) : SampleInd (n + 1)),
    ← `(command| instance (priority := low) : Inhabited Nat := ⟨0⟩),
    ← `(command| example (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩),
    ← `(command| axiom sampleAx : 1 + 1 = 2),
    ← `(command| opaque sampleOpaque (n : Nat) : Nat),
    ← `(command| partial def sampleRec (n : Nat) : Nat := if n = 0 then 0 else sampleRec (n - 1)),
    ← `(command| def sampleMatch : Nat → Nat
        | 0 => 1
        | n + 1 => sampleMatch n
        termination_by n => n),
    ← `(command| mutual def sampleA : Nat := 1
        theorem sampleB : True := trivial end),
    ← `(command| variable {α : Type u} [Inhabited α]),
    ← `(command| open Lean Meta in set_option autoImplicit false in #check Nat),
    ← `(command| attribute [local simp] Nat.add_comm)]
  for cmd in cmds do
    let cmd := cmd.raw.unsetTrailing
    logInfo m!"{← Elab.Command.liftCoreM <| PrettyPrinter.ppCommand ⟨cmd⟩}"
    logInfo m!"{← Elab.Command.liftCoreM <| PrettyPrinter.parenthesizeCommand cmd}"

-- Doc comments of source text keep the whitespace before their end.
#eval show Elab.Command.CommandElabM Unit from do
  for src in #["/-- One line. -/ def a := 1", "/-- Two\nlines.\n-/\ntheorem b : True := trivial", "/--Tight-/ def c := 1", "/-- -/ def d := 1",
      "/-- A type. -/\ninductive T where\n  /-- One. -/\n  | one\n  /-- Two,\n  with more. -/\n  | two", "/-- S. -/ structure S where\n  /-- F. -/\n  f : Nat -- after"] do
    match Parser.runParserCategory (← getEnv) `command src with
    | .error e => logError e
    | .ok stx => IO.println s!"doc={repr (← Elab.Command.liftCoreM <| PrettyPrinter.ppCommand ⟨stx⟩).pretty}"
/-- The doc comment of this file's own declaration.  -/
elab "#pp_own " c:command : command => do logInfo m!"{← Elab.Command.liftCoreM <| PrettyPrinter.ppCommand ⟨c⟩}"
#pp_own /-- Its own
  text.   -/ def own (n : Nat) : Nat := n

-- Categories other than `term`: `tactic`, `command`, `level`.
#eval show Elab.Command.CommandElabM Unit from do
  let tac : TSyntax `tactic ← `(tactic| exact Nat.add_comm a b)
  let cmd : TSyntax `command ← `(command| def sampleCmd (n : Nat) : Nat := n + 1)
  let lvl : TSyntax `level ← `(level| max u (v + 1))
  let ft ← Elab.Command.liftCoreM <| PrettyPrinter.ppTactic tac
  let fc ← Elab.Command.liftCoreM <| PrettyPrinter.ppCommand cmd
  let fl ← Elab.Command.liftCoreM <| PrettyPrinter.ppCategory `level lvl
  IO.println s!"cats|tac={repr ft.pretty}|cmd={repr fc.pretty}|lvl={repr fl.pretty}"

-- User `syntax` kind (no custom `@[parenthesizer]`/`@[formatter]`, takes the native path).
syntax "my_user_pair(" term ", " term ")" : term

#eval show Elab.Command.CommandElabM Unit from do
  let stx : TSyntax `term ← `(my_user_pair(1 + 2, 3 * 4))
  let fmt ← Elab.Command.liftCoreM <| PrettyPrinter.ppTerm stx
  IO.println s!"user_stx={fmt.pretty}"

-- Identifiers that become tokens under `local notation`, and printing under a saved environment.
section TokenEscape
#eval show Elab.Command.CommandElabM Unit from do
  let savedEnv ← getEnv
  let idStx : TSyntax `term := mkIdent `myTokIdent
  let before ← Elab.Command.liftCoreM <| PrettyPrinter.ppTerm idStx
  Elab.Command.elabCommand (← `(command| local notation "myTokIdent" => Nat.zero))
  let inside ← Elab.Command.liftCoreM <| PrettyPrinter.ppTerm idStx
  let underSaved ← Elab.Command.liftCoreM <|
    withEnv savedEnv (PrettyPrinter.ppTerm idStx)
  IO.println s!"tok|before={before.pretty}|inside={inside.pretty}|saved={underSaved.pretty}"
end TokenEscape

-- Verify pending scope-only `ParserEffect`s (`open ... in`) take the native path and still observe
-- scoped tokens activated by the `open`.
namespace ScopedTokenEscape
  scoped notation "myScopedPpTok" => Nat.zero
end ScopedTokenEscape

#eval show MetaM Unit from do
  let idStx : TSyntax `term := ⟨mkIdent `myScopedPpTok⟩
  let outside ← PrettyPrinter.ppTerm idStx
  IO.println s!"scoped_tok|outside={outside.pretty}"

open ScopedTokenEscape in
#eval show MetaM Unit from do
  let idStx : TSyntax `term := ⟨mkIdent `myScopedPpTok⟩
  let inside ← PrettyPrinter.ppTerm idStx
  let exprFmt ← PrettyPrinter.ppExpr (← getConstInfo ``Nat.add_assoc).type
  IO.println s!"scoped_tok|inside={inside.pretty}|expr={exprFmt.pretty}"

open ScopedTokenEscape in
#eval show Elab.Command.CommandElabM Unit from do
  let idScoped : TSyntax `term := ⟨mkIdent `myScopedPpTok⟩
  let idFwd : TSyntax `term := ⟨mkIdent `myForwardedPpTok⟩
  let before ← Elab.Command.liftCoreM <| PrettyPrinter.ppTerm idFwd
  Elab.Command.elabCommand (← `(command| local notation "myForwardedPpTok" => Nat.zero))
  let afterFwd ← Elab.Command.liftCoreM <| PrettyPrinter.ppTerm idFwd
  let afterScoped ← Elab.Command.liftCoreM <| PrettyPrinter.ppTerm idScoped
  IO.println s!"scoped_fwd|before={before.pretty}|after={afterFwd.pretty}|scoped={afterScoped.pretty}"

-- Verify `ppExprWithInfos` preserves deep `SubExpr.Pos` tags (> 2^32) identically to stock.
private def deepNestedType (depth : Nat) : Expr :=
  match depth with
  | 0 => mkConst ``Nat
  | k + 1 => mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (deepNestedType k)

private def collectTags : Format → Array Nat
  | .tag n f => #[n] ++ collectTags f
  | .nest _ f => collectTags f
  | .append f₁ f₂ => collectTags f₁ ++ collectTags f₂
  | .group f _ => collectTags f
  | _ => #[]

#eval show MetaM Unit from do
  let e := deepNestedType 40
  let wf ← PrettyPrinter.ppExprWithInfos e
  let tags := collectTags wf.fmt
  let maxTag := tags.foldl max 0
  IO.println s!"deep_tags count={tags.size} gt_u32={decide (maxTag > UInt32.size)} max={maxTag} text_len={wf.fmt.pretty.length}"

-- Custom syntax with custom `@[parenthesizer]` and `@[formatter]`, including inside `namespace Lean`
-- (verifies standard-entry detection checks toolchain module ownership, not declaration name prefix).
namespace Lean
syntax (name := customPPNode) "my_custom_pp " term : term

@[parenthesizer Lean.customPPNode]
def customPPNode.parenthesizer : Parenthesizer := do
  Parenthesizer.visitArgs do
    Parenthesizer.parenthesizeCategoryCore `term 0
    Parenthesizer.visitToken

@[formatter Lean.customPPNode]
def customPPNode.formatter : Formatter := do
  Formatter.concat do
    Formatter.visitArgs do
      Formatter.push ")"
      Formatter.categoryFormatterCore `term
      Syntax.MonadTraverser.goLeft
      Formatter.push "CUSTOM("
end Lean

#eval show Elab.Command.CommandElabM Unit from do
  let stx : TSyntax `term ← `(my_custom_pp (1 + 2))
  let fmt ← Elab.Command.liftCoreM <| ppTerm stx
  IO.println s!"custom_pp={fmt.pretty}"

-- Custom `@[category_parenthesizer]` on a nested category must bypass the native path even when the
-- top category is `term`.
declare_syntax_cat myNestedCat
syntax "nest " term : myNestedCat
syntax "wrap_nested " myNestedCat : term

@[category_parenthesizer myNestedCat]
def myNestedCat.parenthesizer : CategoryParenthesizer := fun _ => do
  Syntax.MonadTraverser.setCur (← `(myNestedCat| nest 42))
  Syntax.MonadTraverser.goLeft

#eval show Elab.Command.CommandElabM Unit from do
  let stx : TSyntax `term ← `(wrap_nested nest (1 + 2))
  let fmt ← Elab.Command.liftCoreM <| ppTerm stx
  IO.println s!"nested_cat={fmt.pretty}"

-- `trace.PrettyPrinter.format` enabled must still emit traces identically to stock.
#eval show MetaM Unit from do
  let opts := Options.empty.setBool `trace.PrettyPrinter.format true
  let hasTrace ← withOptions (fun _ => opts) do
    let old ← getTraceState
    setTraceState {}
    let _ ← PrettyPrinter.ppExpr (← getConstInfo ``Nat.add_comm).type
    let n := (← getTraceState).traces.size
    setTraceState old
    return decide (n > 0)
  IO.println s!"format_trace={hasTrace}"

-- Nested `open ... in`, `withEnv` after a forwarded `open` command, and `#guard_msgs` formatting deferred
-- syntax messages captured before and after a forwarded `open` (`LiveEnvironment::with` / `live_reads`).
namespace ScopedTokenEscape2
  scoped notation "myScopedPpTok2" => Nat.zero
end ScopedTokenEscape2

/--
info: «myScopedPpTok2»
---
info: myScopedPpTok2
-/
#guard_msgs in
#eval show Elab.Command.CommandElabM Unit from do
  let saved ← getEnv
  Elab.Command.elabCommand (← `(command| open ScopedTokenEscape2))
  logInfo (MessageData.ofSyntax (mkIdent `myScopedPpTok2))
  Elab.Command.liftCoreM <| withEnv saved <| logInfo (MessageData.ofSyntax (mkIdent `myScopedPpTok2))

open ScopedTokenEscape in
open ScopedTokenEscape2 in
#eval show MetaM Unit from do
  let f1 ← PrettyPrinter.ppTerm (⟨mkIdent `myScopedPpTok⟩ : TSyntax `term)
  let f2 ← PrettyPrinter.ppTerm (⟨mkIdent `myScopedPpTok2⟩ : TSyntax `term)
  IO.println s!"nested_open_in={f1.pretty}|{f2.pretty}"

#eval show Elab.Command.CommandElabM Unit from do
  let saved ← getEnv
  let idStx : TSyntax `term := ⟨mkIdent `myScopedPpTok2⟩
  Elab.Command.elabCommand (← `(command| open ScopedTokenEscape2))
  let curOut ← Elab.Command.liftCoreM <| PrettyPrinter.ppTerm idStx
  let savedOut ← Elab.Command.liftCoreM <| withEnv saved (PrettyPrinter.ppTerm idStx)
  IO.println s!"fwd_open_saved|cur={curOut.pretty}|saved={savedOut.pretty}"
