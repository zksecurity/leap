module

public meta import Lean

public class MyTag (p : Prop) where
  val : Nat

meta def deriveMyTag : Lean.Elab.DerivingHandler := fun declNames => do
  for name in declNames do
    Lean.Elab.Command.liftTermElabM do
      let instName := name.appendAfter "MyTag"
      let ty := Lean.mkApp (Lean.mkConst ``MyTag) (Lean.mkConst name)
      let body := Lean.mkApp2 (Lean.mkConst ``MyTag.mk) (Lean.mkConst name) (Lean.mkNatLit 42)
      let decl := Lean.Declaration.defnDecl {
        name := instName
        levelParams := []
        type := ty
        value := body
        hints := .regular 0
        safety := .safe
      }
      Lean.withExporting (isExporting := false) do
        Lean.addDecl decl
      Lean.Meta.addInstance instName .global 1000
      Lean.compileDecl decl
      -- `env.constants.find?` and non-exporting `env.find?` see the body even inside `public section`.
      let env ← Lean.getEnv
      unless (env.constants.find? instName).any (·.hasValue) do
        throwError "expected env.constants.find? to see value of {instName}"
      Lean.withoutExporting do
        unless ((← Lean.getEnv).find? instName).any (·.hasValue) do
          throwError "expected non-exporting env.find? to see value of {instName}"
      -- Exporting `env.find?` still hides the non-exposed body as an axiom.
      Lean.withExporting (isExporting := true) do
        match (← Lean.getEnv).find? instName with
        | some (.axiomInfo _) => pure ()
        | _ => throwError "expected exporting env.find? to see {instName} as axiom"
      -- Non-exporting `env.contains` sees a private declaration added inside `public section`,
      -- while exporting `env.contains` hides it.
      let privName := Lean.mkPrivateName (← Lean.getEnv) (name.appendAfter "PrivHelper")
      let privDecl := Lean.Declaration.defnDecl {
        name := privName
        levelParams := []
        type := Lean.mkConst ``Nat
        value := Lean.mkNatLit 7
        hints := .regular 0
        safety := .safe
      }
      Lean.withExporting (isExporting := false) do
        Lean.addDecl privDecl
      Lean.withoutExporting do
        unless (← Lean.getEnv).contains privName do
          throwError "expected non-exporting env.contains to see {privName}"
      Lean.withExporting (isExporting := true) do
        if (← Lean.getEnv).contains privName then
          throwError "expected exporting env.contains to hide {privName}"
  return true

meta initialize
  Lean.Elab.registerDerivingHandler ``MyTag deriveMyTag
