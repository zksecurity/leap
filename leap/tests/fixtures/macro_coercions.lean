import Lean
/-! A macro's quotation coerces the syntax bound to its variables to the kinds it asks for: some coercions build a node, others only change
the kind. -/
open Lean Elab Tactic
declare_syntax_cat ipat
syntax "%" rcasesPat : ipat
declare_syntax_cat annot
syntax "note " num : annot
/-- The kinds of `s` and what is below it. -/
partial def kinds (s : Syntax) : MessageData :=
  match s with
  | .node _ k args => m!"({k}{MessageData.joinSep (args.toList.map fun a => m!" {kinds a}") ""})"
  | .ident _ _ n _ => m!"{n.eraseMacroScopes}"
  | .atom _ v => m!"'{v}'"
  | .missing => "missing"
elab "showPat " p:ipat : tactic => logInfo (kinds p)
elab "showIntro " p:rintroPat : tactic => logInfo (kinds p)
elab "showAnnot " m:annot : tactic => logInfo (kinds m)
elab "showTerm " t:term : tactic => logInfo (kinds t)
elab "showFun " b:Lean.Parser.Term.funBinder : tactic => logInfo (kinds b)

/-! Lean's own coercions, in each command that declares a macro. -/
syntax "pat₁ " ident : tactic
macro_rules
  | `(tactic| pat₁ $x:ident) => `(tactic| showPat %$x)
macro "pat₂ " x:ident : tactic => `(tactic| showPat %$x)
syntax (name := pat₃) "pat₃ " ident : tactic
macro_rules (kind := pat₃)
  | `(tactic| pat₃ $x) => `(tactic| showPat %$x)
macro "intro₁ " x:rcasesPat : tactic => `(tactic| showIntro $x)
macro "fun₁ " x:ident : tactic => `(tactic| showFun $x)
macro "fun₂ " x:term:max : tactic => `(tactic| showFun $x)
macro "term₁ " x:ident : tactic => `(tactic| showTerm $x)
macro "term₂ " x:num : tactic => `(tactic| showTerm $x + $x)
local macro "term₃ " x:str : tactic => `(tactic| (showTerm $x; showPat %a))
macro "define " x:ident v:term:max : command => `(def $x := $v)
macro "both " x:ident : tactic => `(tactic| (showPat %$x; showTerm $x))
/-- info: («ipat%_» '%' (Lean.Parser.Tactic.rcasesPat.one h))
---
info: («ipat%_» '%' (Lean.Parser.Tactic.rcasesPat.one h))
---
info: («ipat%_» '%' (Lean.Parser.Tactic.rcasesPat.one h))
---
info: (Lean.Parser.Tactic.rintroPat.one (Lean.Parser.Tactic.rcasesPat.tuple '⟨' (null (Lean.Parser.Tactic.rcasesPatLo (Lean.Parser.Tactic.rcasesPatMed (null (Lean.Parser.Tactic.rcasesPat.one a))) (null)) ',' (Lean.Parser.Tactic.rcasesPatLo (Lean.Parser.Tactic.rcasesPatMed (null (Lean.Parser.Tactic.rcasesPat.one b))) (null))) '⟩'))
---
info: h
---
info: (Lean.Parser.Term.paren (Lean.Parser.Term.hygienicLParen '(' (hygieneInfo [anonymous])) h ')')
---
info: h
---
info: («term_+_» (num '3') '+' (num '3'))
---
info: (str '"s"')
---
info: («ipat%_» '%' (Lean.Parser.Tactic.rcasesPat.one a))
---
info: («ipat%_» '%' (Lean.Parser.Tactic.rcasesPat.one h))
---
info: h -/
#guard_msgs in
example : True := by
  pat₁ h
  pat₂ h
  pat₃ h
  intro₁ ⟨a, b⟩
  fun₁ h
  fun₂ (h)
  term₁ h
  term₂ 3
  term₃ "s"
  both h
  trivial
define three 3
/-- info: 3 -/
#guard_msgs in
#eval three

/-! A project's own coercion. -/
instance : Coe NumLit (TSyntax `annot) where
  coe n := Unhygienic.run `(annot| note $n)
macro "marked " n:num : tactic => `(tactic| showAnnot $n)
/-- A coercion that builds its node with the constructor. -/
instance : Coe StrLit (TSyntax `annot) where
  coe s := ⟨Syntax.node .none `annotNote_ #[mkAtom "note", s.raw]⟩
macro "marked₁ " s:str : tactic => `(tactic| showAnnot $s)
/-- One that takes a part. -/
instance : Coe (TSyntax `scientific) (TSyntax `annot) where
  coe n := ⟨n.raw.getArg 0⟩
macro "marked₂ " n:scientific : tactic => `(tactic| showAnnot $n)
/-- Alternatives, with a coercion in some. -/
syntax "marked₃ " (num <|> str <|> ident) : tactic
macro_rules
  | `(tactic| marked₃ $n:num) => `(tactic| showAnnot $n)
  | `(tactic| marked₃ $x:ident) => `(tactic| showTerm $x)
  | `(tactic| marked₃ $s:str) => `(tactic| showTerm $s)
/-- Quotations of a variable alone. -/
macro "same " t:term:max : term => `($t)
macro "annotOf " n:num : annot => `(annot| note $n)
/-- info: (annotNote_ 'note' (num '5'))
---
info: (annotNote_ 'note' (str '"five"'))
---
info: '5.5'
---
info: (annotNote_ 'note' (num '5'))
---
info: x
---
info: (str '"five"')
---
info: (Lean.Parser.Term.paren (Lean.Parser.Term.hygienicLParen '(' (hygieneInfo [anonymous])) (termSame_ 'same' (num '3')) ')') -/
#guard_msgs in
example : True := by
  marked 5
  marked₁ "five"
  marked₂ 5.5
  marked₃ 5
  marked₃ x
  marked₃ "five"
  showTerm (same 3)
  exact same trivial

/-! An expansion that uses the node's kind: iris-lean's `ihave`. -/
def name? : TSyntax `ipat → MacroM Ident
  | `(ipat| %$p:rcasesPat) => match p with
    | `(rcasesPat| $x:ident) => return x
    | _ => Macro.throwUnsupported
  | _ => Macro.throwUnsupported
elab "ihave " p:ipat " : " t:term : tactic => do
  let x ← liftMacroM (name? p)
  evalTactic (← `(tactic| have $x : $t := by trivial))
set_option hygiene false in
macro "ipure " x:ident " : " t:term : tactic => `(tactic| ihave %$x : $t)
example : True ∧ True := by
  ipure h : True
  exact ⟨h, h⟩
