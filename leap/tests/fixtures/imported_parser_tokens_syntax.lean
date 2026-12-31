module
public import Lean
public import T.Parser
public import T.Between
public section
syntax (name := usesBoxed) "sub∘" Hidden.boxed : term
@[macro usesBoxed] public meta def expandBoxed : Lean.Macro := fun s => return s[1][1]
end
