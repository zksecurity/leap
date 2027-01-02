import Lean
open Lean Meta

def ask (label : String) (k : MetaM (Expr × Expr)) : MetaM Unit := do
  let (a, b) ← k
  let show_ (r : Except Kernel.Exception Bool) : MetaM MessageData := do
    match r with
    | .ok r => return m!"{r}"
    | .error e => return m!"{e.toMessageData {}}"
  logInfo m!"{label}: {← show_ (Kernel.isDefEq (← getEnv) (← getLCtx) a b)}; reversed: {← show_ (Kernel.isDefEq (← getEnv) (← getLCtx) b a)}"

def nat : MetaM Expr := mkFreshExprMVar (mkConst ``Nat)
def one : Expr := mkNatLit 1
def succ (e : Expr) : Expr := mkApp (mkConst ``Nat.succ) e

#eval ask "?m, 1" do return (← nat, one)
#eval ask "succ ?m, succ 1" do return (succ (← nat), succ one)
#eval ask "succ ?m, 1" do return (succ (← nat), one)
#eval ask "?m + 1, 1 + ?m" do let m ← nat; return (← mkAppM ``HAdd.hAdd #[m, one], ← mkAppM ``HAdd.hAdd #[one, m])
#eval ask "?f 1, 1" do return (mkApp (← mkFreshExprMVar (← mkArrow (mkConst ``Nat) (mkConst ``Nat))) one, one)
#eval ask "?p, True.intro" do return (← mkFreshExprMVar (mkConst ``True), mkConst ``True.intro)
#eval ask "fun x => ?m, fun x => 1" do return (.lam `x (mkConst ``Nat) (← nat) .default, .lam `x (mkConst ``Nat) one .default)
#eval ask "Fin ?m, Fin 1" do return (mkApp (mkConst ``Fin) (← nat), mkApp (mkConst ``Fin) one)
#eval ask "succ ?m, succ ?m" do let e := succ (← nat); return (e, e)
#eval ask "Sort ?u, Sort ?u" do let e := mkSort (← mkFreshLevelMVar); return (e, e)
#eval ask "Sort ?u, Sort ?v" do return (mkSort (← mkFreshLevelMVar), mkSort (← mkFreshLevelMVar))
#eval ask "1, 1 beside h : ?p" do withLocalDeclD `h (← mkFreshExprMVar (mkSort .zero)) fun _ => return (one, one)
#eval ask "(?m, 1).2, 1" do return (← mkAppM ``Prod.snd #[← mkAppM ``Prod.mk #[← nat, one]], one)

#eval show MetaM Unit from do
  let m ← nat
  let e ← mkAppM ``Prod.fst #[← mkAppM ``Prod.mk #[m, one]]
  logInfo m!"whnf: {(Kernel.whnf (← getEnv) {} e).toOption.any (· == m)}"
