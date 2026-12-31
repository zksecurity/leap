module
public import VLean
meta import VLean
/-! Certificates made by hand and given to the kernel, past everything that `vlean_verify` checks. -/
open Lean Meta

public def double (n : Nat) : Nat := n + n

meta def claimText : MetaM String := do
  let file := System.FilePath.mk (← getFileName)
  IO.FS.readFile (file.parent.get! / "double_even.vclaim")

/-- What the kernel says to `decl`, asked directly and waited for. -/
meta def ask (what : String) (decl : Declaration) : MetaM Unit := do
  match (← getEnv).toKernelEnv.addDecl (← getOptions) decl with
  | .ok _ => logInfo m!"{what}: accepted"
  | .error e => logInfo m!"{what}: refused. {← (e.toMessageData (← getOptions)).toString}"

meta def try' (what : String) (name : Name) (type value : Expr) : MetaM Unit :=
  ask what <| .thmDecl { name, levelParams := [], type, value }

run_meta do
  let claim ← claimText
  let even ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkForallFVars #[n] (← mkEq (← mkAppM ``HMod.hMod #[mkApp (mkConst ``double) n, mkNatLit 2]) (mkNatLit 0))
  let false' := mkConst ``False
  let axioms := #[``propext, ``Quot.sound]
  let cert (type : Expr) (name claim : String) (axioms : Array Name) :=
    VLean.certificate { name := .anonymous, levelParams := #[], type } name claim axioms
  let good ← cert even "double_even" claim axioms
  try' "the claim's statement" `t1 even good
  try' "False with this claim" `t2 false' (← cert false' "double_even" claim axioms)
  try' "False with the certificate of the statement" `t3 false' good
  try' "no claim" `t4 even (← cert even "double_even" "" axioms)
  try' "a claim cut short" `t5 even (← cert even "double_even" (claim.take 300000).toString axioms)
  try' "another name in the certificate" `t6 even (← cert even "odd" claim axioms)
  try' "an axiom left out" `t7 even (← cert even "double_even" claim #[``propext])
  try' "an axiom too many" `t8 even (← cert even "double_even" claim #[``propext, ``Classical.choice, ``Quot.sound])
  try' "axioms in another order" `t9 even (← cert even "double_even" claim axioms.reverse)
  try' "under a binder" `t10 even (.lam `n (mkConst ``Nat) (.app good (.bvar 0)) .default)
  try' "inside a proof" `t11 (mkAnd even (mkConst ``True))
    (mkApp4 (mkConst ``And.intro) even (mkConst ``True) good (mkConst ``True.intro))
  try' "the evidence alone" `t12 (mkApp3 (mkConst ``VLean.Accepted) (mkStrLit "f") (mkStrLit "") false') (mkConst ``True.intro)
  ask "as a definition" <| .defnDecl { name := `d, levelParams := [], type := even, value := good, hints := .abbrev, safety := .safe }
  try' "an ordinary false proof" `t13 false' (mkConst ``True.intro)
  try' "an ordinary proof" `t14 (mkConst ``True) (mkConst ``True.intro)

/-! The same through the elaborator's own way to add a theorem. -/
run_meta do
  let false' := mkConst ``False
  let value ← VLean.certificate { name := `wrong, levelParams := #[], type := false' } "double_even" (← claimText) #[``propext, ``Quot.sound]
  addDecl <| .thmDecl { name := `wrong, levelParams := [], type := false', value }
#print axioms wrong
