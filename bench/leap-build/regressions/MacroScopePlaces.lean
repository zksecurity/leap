import Lean

open Lean Elab Command Meta Term Tactic

/-! The macro scopes that terms, `do` elements and tactics take: each number is the next macro scope at its place. -/

/-- The next macro scope is one of `expected`: a place that is elaborated more than once has more than one. -/
def checkScope (expected : Syntax.TSepArray `num ",") : CoreM Unit := do
  let next ← withFreshMacroScope getCurrMacroScope
  unless expected.getElems.any (·.getNat == next) do logError m!"macro scope {next}"

elab "scope%[" ns:num,* "]" : term => do checkScope ns; return mkNatLit 0
elab "next_scope" "[" ns:num,* "]" : tactic => checkScope ns

structure P where (x y : Nat)
inductive V : Nat → Type | nil : V 0 | cons : Nat → V n → V (n+1)

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option warn.sorry false
set_option Elab.async false

/-! Terms -/

def t0 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match a, b with | 0, _ => 1 | _, _ => scope%[42]
def t1 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match a, (b+1) with | 0, _ => 1 | _, _ => scope%[52]
def t2 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match (a+1), (b+1) with | 0, _ => 1 | _, _ => scope%[53]
def t3 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match h : a, b with | 0, _ => 1 | _, _ => scope%[42]
def t4 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match _ : a with | 0 => 1 | _ => scope%[30]
def t5 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match a with | x => scope%[16]
def t6 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match a, b with | 0, _ | _, 0 => scope%[34, 44] | _, _ => scope%[56]
def t7 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match (generalizing := false) a with | 0 => 1 | _ => scope%[23]
def t8 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match (motive := Nat → Nat) a with | 0 => 1 | _ => scope%[24]
def t9 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (fun | 0, _ => 1 | _, _ => scope%[60] : Nat → Nat → Nat) a b
def t10 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := let (x, y) := (a, b); scope%[34]
def t11 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := let ⟨x, y⟩ := (a, b); scope%[32]
def t12 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := let x := a; scope%[15]
def t13 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := have x := a; scope%[15]
def t14 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := have : a = a := rfl; scope%[19]
def t15 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := have ⟨x, y⟩ := (a, b); scope%[32]
def t16 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := let f | 0 => 1 | _ => 2; scope%[22]
def t17 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := let f (z : Nat) : Nat := z; scope%[16]
def t18 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := let rec f (z : Nat) : Nat := z; scope%[16]
def t19 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := letI x := a; scope%[15]
def t20 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := haveI x := a; scope%[15]
def t21 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := if a = 0 then 1 else scope%[24]
def t22 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := if h : a = 0 then 1 else scope%[34]
def t23 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := if let some z := o then z else scope%[28]
def t24 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := if let 0 := a then 1 else scope%[31]
def t25 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := bif a == 0 then 1 else scope%[21]
def t26 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (a, scope%[17]).2
def t27 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (⟨a, scope%[23]⟩ : Nat × Nat).2
def t28 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := ({ x := a, y := scope%[20] } : P).x
def t29 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := ({ x := a, y := b } : P).x + scope%[24]
def t30 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := ({ (⟨a, b⟩ : P) with x := a } : P).x + scope%[36]
def t31 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := a + b + scope%[18]
def t32 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := a - b + scope%[18]
def t33 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (a :: [b, scope%[24]]).length
def t34 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := [a, b, scope%[20]].length
def t35 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := #[a, b, scope%[23]].size
def t36 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := #v[a, b, scope%[27]].toArray.size
def t37 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (fun x => x + scope%[22]) a
def t38 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (fun (x, y) => x + scope%[44]) (a, b)
def t39 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (fun ⟨x, y⟩ => x + scope%[42]) (a, b)
def t40 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (fun (x : Nat) => scope%[18]) a
def t41 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (· + scope%[23]) a
def t42 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := ([a].map (· + 1)).length + scope%[35]
def t43 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := ([a] |>.map (· + 1)).length + scope%[35]
def t44 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := ([a] |> List.length) + scope%[22]
def t45 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (List.length <| [a]) + scope%[22]
def t46 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (s!"a{a}").length + scope%[30]
def t47 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (toString a).length + scope%[20]
def t48 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (show Nat from a) + scope%[25]
def t49 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (show Nat by exact a) + scope%[26]
def t50 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (by exact a) + scope%[16]
def t51 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (a : Nat) + scope%[20]
def t52 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (a : Int).toNat + scope%[20]
def t53 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := id (α := Nat) a + scope%[18]
def t54 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := Nat.succ a + scope%[17]
def t55 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := @id Nat a + scope%[18]
def t56 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := [a][0] + scope%[27]
def t57 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := [a][0]! + scope%[23]
def t58 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := [a][0]? |>.getD 0 |> (· + scope%[25])
def t59 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := [a, b][a]?.getD 0 + scope%[28]
def t60 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (o.get!) + scope%[16]
def t61 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (o <|> none).getD 0 + scope%[24]
def t62 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (do let z ← o; return z).getD 0 + scope%[19]
def t63 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (if a = 0 ∧ b = 0 ∨ ¬ a = b then 1 else 2) + scope%[46]
def t66 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (if a ≠ b then 1 else 2) + scope%[27]
def t67 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (if a ∈ [b] then 1 else 2) + scope%[31]
def t68 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (panic! "x" : Nat) + scope%[26]
def t69 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (unreachable! : Nat) + scope%[28]
def t70 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (dbg_trace "x"; a) + scope%[31]
def t71 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (assert! a = a; a) + scope%[40]
def t72 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (nomatch e : Nat) + scope%[23]
def t73 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := ((nofun : Empty → Nat) e) + scope%[31]
def t74 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := ((fun x => nomatch x : Empty → Nat) e) + scope%[29]
def t75 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (e.elim) + scope%[16]
def t76 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (if let some z := o then z else 0) + scope%[17]
def t77 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (match o with | some z => z | none => 0) + scope%[16]
def t78 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (match o, a with | some z, _ => z | none, 0 => 0 | none, n+1 => n) + scope%[16]
def t79 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (if a matches 0 | 1 then 1 else 2) + scope%[56]
def t80 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (open Nat in a) + scope%[17]
def t81 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (set_option maxRecDepth 1000 in a) + scope%[17]
def t82 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (suffices h : a = a from a; rfl) + scope%[24]
def t83 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (p.1) + scope%[16]
def t84 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := p.x + scope%[16]
def t86 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := { p with x := a }.x + scope%[19]
def t87 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (Σ' x : Nat, x = a) |> fun _ => scope%[19]
def t88 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := ((x : Nat) × (Fin x)) |> fun _ => scope%[19]
def t89 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := { x : Nat // x = a } |> fun _ => scope%[19]
def t90 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (∃ x y : Nat, x = y) |> fun _ => scope%[19]
def t91 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (a...b) |> fun _ => scope%[19]
def t92 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (a...=b).size + scope%[23]
def t94 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (a ||| b &&& a) + scope%[20]
def t95 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (a == b && a != b || !(a == b)) |> fun _ => scope%[19]
def t96 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (a = b ∧ a ≤ b) |> fun _ => scope%[19]
def t97 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := ('c'.toNat) + scope%[17]
def t98 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := 0x1F + 1.5e3.toUInt64.toNat + scope%[19]
def t99 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (.succ a : Nat) + scope%[21]
def t100 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (nat_lit 5) + scope%[16]
def t101 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (Nat.rec (motive := fun _ => Nat) 0 (fun _ x => x) a) + scope%[31]
def t105 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (if h : 0 < 1 then #[a][0] else 1) + scope%[52]
def t106 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := #[a, b][0:1].toArray.size + scope%[31]
def t107 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := #[a, b][0...1].toArray.size + scope%[36]
def t108 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (some a >>= fun x => some x).getD 0 + scope%[29]
def t110 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (pure a : Id Nat).run + scope%[22]
def t111 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (some a).map (fun | 0 => 1 | n+1 => n) |>.getD 0 |> (· + scope%[25])
def t112 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (have := a; this) + scope%[19]
def t113 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (let_fun x := a; x) + scope%[19]
def t114 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (type_of% a) |> fun _ => scope%[19]
def t115 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (inferInstance : Inhabited Nat).default + scope%[21]
def t117 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (‹Nat› : Nat) + scope%[25]
def t119 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (``Nat, `x).1.toString.length + scope%[21]
def t120 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (ensure_expected_type% "x" a : Nat) + scope%[21]
def t121 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (no_implicit_lambda% a) + scope%[17]
def t122 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (match v with | .nil => 0 | .cons x _ => x) + scope%[16]
def t123 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (match a, v with | _, .nil => 0 | _, .cons x _ => x) + scope%[16]
def t124 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (match a, v with | 0, .nil => 0 | k+1, .cons x w => x) + scope%[16]
def t125 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match a + 1 with | 0 | 1 => scope%[27, 31] | _ => scope%[37]
def t126 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match a with | 0 | 1 => scope%[24, 30] | _ => scope%[38]
def t127 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match a + 1 with | 0 => scope%[26] | 1 => scope%[30] | _ => scope%[36]
def t128 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match h : a + 1, b with | 0, _ | 1, 0 => scope%[34, 40] | _, _ => scope%[50]
def t129 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match a + 1, b + 1 with | 0, _ | _, 0 => scope%[41, 49] | 1, 1 | 2, _ => scope%[55, 63] | _, _ => scope%[73]
def t130 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := (fun | 0 | 1 => scope%[34, 39] | _ => scope%[46] : Nat → Nat) (a + 1)
def t131 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match (motive := Nat → Nat) a + 1 with | 0 | 1 => scope%[24, 28] | _ => scope%[34]
def t132 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) : Nat := match (generalizing := false) a + 1 with | 0 | 1 => scope%[27, 31] | _ => scope%[37]
def ut0 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match a, b with | 0, _ => 1 | _, _ => 0); scope%[53]
def ut1 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match a, (b+1) with | 0, _ => 1 | _, _ => 0); scope%[63]
def ut2 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match (a+1), (b+1) with | 0, _ => 1 | _, _ => 0); scope%[63]
def ut3 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match h : a, b with | 0, _ => 1 | _, _ => 0); scope%[53]
def ut4 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match _ : a with | 0 => 1 | _ => 0); scope%[41]
def ut5 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match a with | x => 0); scope%[26]
def ut6 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match a, b with | 0, _ | _, 0 => 0 | _, _ => 0); scope%[65]
def ut7 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match (generalizing := false) a with | 0 => 1 | _ => 0); scope%[33]
def ut8 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match (motive := Nat → Nat) a with | 0 => 1 | _ => 0); scope%[34]
def ut9 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((fun | 0, _ => 1 | _, _ => 0 : Nat → Nat → Nat) a b); scope%[72]
def ut10 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (let (x, y) := (a, b); 0); scope%[46]
def ut11 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (let ⟨x, y⟩ := (a, b); 0); scope%[44]
def ut12 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (let x := a; 0); scope%[25]
def ut13 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (have x := a; 0); scope%[25]
def ut14 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (have : a = a := rfl; 0); scope%[29]
def ut15 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (have ⟨x, y⟩ := (a, b); 0); scope%[44]
def ut16 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (let f | 0 => 1 | _ => 2; 0); scope%[32]
def ut17 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (let f (z : Nat) : Nat := z; 0); scope%[26]
def ut18 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (let rec f (z : Nat) : Nat := z; 0); scope%[26]
def ut19 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (letI x := a; 0); scope%[25]
def ut20 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (haveI x := a; 0); scope%[25]
def ut21 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (if a = 0 then 1 else 0); scope%[34]
def ut22 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (if h : a = 0 then 1 else 0); scope%[44]
def ut23 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (if let some z := o then z else 0); scope%[40]
def ut24 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (if let 0 := a then 1 else 0); scope%[42]
def ut25 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (bif a == 0 then 1 else 0); scope%[31]
def ut26 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((a, 0).2); scope%[27]
def ut27 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((⟨a, 0⟩ : Nat × Nat).2); scope%[33]
def ut28 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (({ x := a, y := 0 } : P).x); scope%[30]
def ut29 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (({ x := a, y := b } : P).x + 0); scope%[34]
def ut30 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (({ (⟨a, b⟩ : P) with x := a } : P).x + 0); scope%[46]
def ut31 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (a + b + 0); scope%[28]
def ut32 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (a - b + 0); scope%[28]
def ut33 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((a :: [b, 0]).length); scope%[35]
def ut34 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ([a, b, 0].length); scope%[31]
def ut35 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (#[a, b, 0].size); scope%[34]
def ut36 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (#v[a, b, 0].toArray.size); scope%[39]
def ut37 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((fun x => x + 0) a); scope%[33]
def ut38 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((fun (x, y) => x + 0) (a, b)); scope%[36]
def ut39 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((fun ⟨x, y⟩ => x + 0) (a, b)); scope%[36]
def ut40 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((fun (x : Nat) => 0) a); scope%[29]
def ut41 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((· + 0) a); scope%[34]
def ut42 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (([a].map (· + 1)).length + 0); scope%[45]
def ut43 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (([a] |>.map (· + 1)).length + 0); scope%[45]
def ut44 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (([a] |> List.length) + 0); scope%[32]
def ut45 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((List.length <| [a]) + 0); scope%[32]
def ut46 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((s!"a{a}").length + 0); scope%[40]
def ut47 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((toString a).length + 0); scope%[30]
def ut48 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((show Nat from a) + 0); scope%[35]
def ut49 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((show Nat by exact a) + 0); scope%[36]
def ut50 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((by exact a) + 0); scope%[27]
def ut51 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((a : Nat) + 0); scope%[30]
def ut52 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((a : Int).toNat + 0); scope%[30]
def ut53 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (id (α := Nat) a + 0); scope%[28]
def ut54 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (Nat.succ a + 0); scope%[27]
def ut55 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (@id Nat a + 0); scope%[28]
def ut56 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ([a][0] + 0); scope%[37]
def ut57 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ([a][0]! + 0); scope%[33]
def ut58 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ([a][0]? |>.getD 0 |> (· + 0)); scope%[46]
def ut59 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ([a, b][a]?.getD 0 + 0); scope%[38]
def ut60 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((o.get!) + 0); scope%[26]
def ut61 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((o <|> none).getD 0 + 0); scope%[43]
def ut62 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((do let z ← o; return z).getD 0 + 0); scope%[33]
def ut63 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((if a = 0 ∧ b = 0 ∨ ¬ a = b then 1 else 2) + 0); scope%[56]
def ut66 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((if a ≠ b then 1 else 2) + 0); scope%[37]
def ut67 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((if a ∈ [b] then 1 else 2) + 0); scope%[41]
def ut68 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((panic! "x" : Nat) + 0); scope%[36]
def ut69 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((unreachable! : Nat) + 0); scope%[38]
def ut70 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((dbg_trace "x"; a) + 0); scope%[41]
def ut71 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((assert! a = a; a) + 0); scope%[50]
def ut72 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((nomatch e : Nat) + 0); scope%[33]
def ut73 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (((nofun : Empty → Nat) e) + 0); scope%[41]
def ut74 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (((fun x => nomatch x : Empty → Nat) e) + 0); scope%[39]
def ut75 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((e.elim) + 0); scope%[26]
def ut76 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((if let some z := o then z else 0) + 0); scope%[28]
def ut77 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((match o with | some z => z | none => 0) + 0); scope%[27]
def ut78 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((match o, a with | some z, _ => z | none, 0 => 0 | none, n+1 => n) + 0); scope%[27]
def ut79 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((if a matches 0 | 1 then 1 else 2) + 0); scope%[66]
def ut80 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((open Nat in a) + 0); scope%[27]
def ut81 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((set_option maxRecDepth 1000 in a) + 0); scope%[27]
def ut82 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((suffices h : a = a from a; rfl) + 0); scope%[34]
def ut83 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((p.1) + 0); scope%[26]
def ut84 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (p.x + 0); scope%[26]
def ut86 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ({ p with x := a }.x + 0); scope%[33]
def ut87 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((Σ' x : Nat, x = a) |> fun _ => 0); scope%[44]
def ut88 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (((x : Nat) × (Fin x)) |> fun _ => 0); scope%[43]
def ut89 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ({ x : Nat // x = a } |> fun _ => 0); scope%[42]
def ut90 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((∃ x y : Nat, x = y) |> fun _ => 0); scope%[50]
def ut91 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((a...b) |> fun _ => 0); scope%[36]
def ut92 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((a...=b).size + 0); scope%[33]
def ut94 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((a ||| b &&& a) + 0); scope%[30]
def ut95 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((a == b && a != b || !(a == b)) |> fun _ => 0); scope%[57]
def ut96 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((a = b ∧ a ≤ b) |> fun _ => 0); scope%[44]
def ut97 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (('c'.toNat) + 0); scope%[27]
def ut98 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (0x1F + 1.5e3.toUInt64.toNat + 0); scope%[31]
def ut99 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((.succ a : Nat) + 0); scope%[31]
def ut100 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((nat_lit 5) + 0); scope%[26]
def ut101 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((Nat.rec (motive := fun _ => Nat) 0 (fun _ x => x) a) + 0); scope%[41]
def ut105 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((if h : 0 < 1 then #[a][0] else 1) + 0); scope%[62]
def ut106 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (#[a, b][0:1].toArray.size + 0); scope%[41]
def ut107 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (#[a, b][0...1].toArray.size + 0); scope%[46]
def ut108 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((some a >>= fun x => some x).getD 0 + 0); scope%[39]
def ut110 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((pure a : Id Nat).run + 0); scope%[32]
def ut111 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((some a).map (fun | 0 => 1 | n+1 => n) |>.getD 0 |> (· + 0)); scope%[51]
def ut112 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((have := a; this) + 0); scope%[29]
def ut113 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((let_fun x := a; x) + 0); scope%[29]
def ut114 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((type_of% a) |> fun _ => 0); scope%[33]
def ut115 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((inferInstance : Inhabited Nat).default + 0); scope%[31]
def ut117 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((‹Nat› : Nat) + 0); scope%[35]
def ut119 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((``Nat, `x).1.toString.length + 0); scope%[31]
def ut120 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((ensure_expected_type% "x" a : Nat) + 0); scope%[31]
def ut121 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((no_implicit_lambda% a) + 0); scope%[27]
def ut122 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((match v with | .nil => 0 | .cons x _ => x) + 0); scope%[27]
def ut123 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((match a, v with | _, .nil => 0 | _, .cons x _ => x) + 0); scope%[27]
def ut124 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((match a, v with | 0, .nil => 0 | k+1, .cons x w => x) + 0); scope%[27]
def ut125 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match a + 1 with | 0 | 1 => 0 | _ => 0); scope%[45]
def ut126 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match a with | 0 | 1 => 0 | _ => 0); scope%[48]
def ut127 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match a + 1 with | 0 => 0 | 1 => 0 | _ => 0); scope%[44]
def ut128 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match h : a + 1, b with | 0, _ | 1, 0 => 0 | _, _ => 0); scope%[58]
def ut129 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match a + 1, b + 1 with | 0, _ | _, 0 => 0 | 1, 1 | 2, _ => 0 | _, _ => 0); scope%[79]
def ut130 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := ((fun | 0 | 1 => 0 | _ => 0 : Nat → Nat) (a + 1)); scope%[61]
def ut131 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match (motive := Nat → Nat) a + 1 with | 0 | 1 => 0 | _ => 0); scope%[42]
def ut132 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) : Nat := let z : Nat := (match (generalizing := false) a + 1 with | 0 | 1 => 0 | _ => 0); scope%[45]
def ux6 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (a + 0 : Id Nat); scope%[28]
def ux7 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (a + 0 : Nat); scope%[27]
def ux8 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := a + 0; scope%[24]
def ux9 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (a + b : Id Nat); scope%[28]
def ux10 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (i : Nat); scope%[23]
def ux11 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (a : Id Nat); scope%[24]
def ux12 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := a == 0; scope%[24]
def ux14 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := a < 0; scope%[24]
def ux16 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (a + 0, 1); scope%[28]
def ux17 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (a + 0 * b - 1, 1); scope%[32]
def ux18 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := [a, 0]; scope%[26]
def ux19 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (0 : Id Nat); scope%[24]
def ux20 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := l.map (· + 0); scope%[31]
def ux21 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := l.map fun x => x + 0; scope%[28]
def ux22 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (a : Int) + 0; scope%[28]
def ux23 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := a + (0 : Int); scope%[28]
def ux25 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (-1 : Int); scope%[26]
def ux26 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := a ∈ l; scope%[24]
def ux27 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := a = 0 ∧ i = 0; scope%[32]
def ux28 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := if a = 0 then 1 else 2; scope%[32]
def ux30 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := c && a == 0; scope%[28]
def ux31 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := s!"{a}{i}"; scope%[31]
def ux32 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := a ^ 2; scope%[24]
def ux35 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := a • 1; scope%[24]
def ux36 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := l[0]!; scope%[24]
def ux37 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := l[0]?; scope%[24]
def ux38 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := l.foldl (· + ·) 0; scope%[33]
def ux39 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := a |> (· + 0); scope%[34]
def ux40 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := max a 0; scope%[22]
def ux41 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (fun x : Nat => x + 0); scope%[31]
def ux42 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (pure (a + 0) : Id Nat); scope%[31]
def ux43 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (do return a + 0 : Id Nat); scope%[32]
def ux44 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (do let x ← pure a; return x + 0 : Id Nat); scope%[38]
def ux45 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (do let mut x := a; x := x + 1; return x : Id Nat); scope%[41]
def ux46 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (do let mut x ← pure a; x ← pure b; return x + 0 : Id Nat); scope%[53]
def ux53 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := Nat.add a 0; scope%[22]
def ux54 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := Nat.succ (a + 0); scope%[27]
def ux55 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := o.getD (a + 0); scope%[27]
def ux56 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := p.x + 0; scope%[24]
def ux57 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := { p with x := a + 0 }; scope%[22]
def ux59 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (⟨a + 0, 1⟩ : P); scope%[30]
def ux60 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := ({x := a, y := b + 0} : P); scope%[31]
def ux61 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (rfl : a + 0 = a); scope%[29]
def ux62 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (by exact a : Nat); scope%[23]
def ux63 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (by omega : a + 0 = a); scope%[29]
def ux64 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (by simp : a + 0 = a); scope%[29]
def ux65 (a b : Nat) (o : Option Nat) (e : Empty) (p : P) (v : V a) (i : Id Nat) (l : List Nat) (c : Bool) := let z := (by decide : 1 + 0 = 1); scope%[29]
def q0 (a b : Nat) (o : Option Nat) : Id Nat := do let mut x ← pure a; x ← pure b; return x + scope%[36]
def q1 (a b : Nat) (o : Option Nat) : Id Nat := do let mut x ← pure a; x ← pure scope%[24]; return x + scope%[37]
def q2 (a b : Nat) (o : Option Nat) : Id Nat := do let mut x ← pure scope%[16]; x ← pure scope%[25]; return scope%[34]
def q3 (a b : Nat) (o : Option Nat) : Id Nat := do let mut x ← pure a; x ← pure b; return 0
def q10 (a b : Nat) (o : Option Nat) : Id Nat := do match o with | some x => return scope%[25] | none => return scope%[32]
def q11 (a b : Nat) (o : Option Nat) : Id Nat := do match o with | some x => return x + scope%[29] | none => return 0
def q12 (a b : Nat) (o : Option Nat) : Id Nat := do match o with | some x => return x + 0 | none => return 0
def q14 (a b : Nat) (o : Option Nat) : Id Nat := do let mut x := a; x := b; return x + 0
def q15 (a b : Nat) (o : Option Nat) : Id Nat := do let x ← pure a; return x + 0
def q16 (a b : Nat) (o : Option Nat) : Id Nat := do let x ← pure a; return 0
def q17 (a b : Nat) (o : Option Nat) : Id Nat := do let (x, y) := (a, b); return x + 0

/-! `do` elements -/

def d0 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let x := a; return x + scope%[21]
def d1 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let mut x := a; x := x + 1; return x + scope%[31]
def d2 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let (x, y) := (a, b); return x + scope%[49]
def d3 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let ⟨x, y⟩ := (a, b); return x + scope%[46]
def d4 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let x ← pure a; return x + scope%[23]
def d5 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let mut x ← pure a; x ← pure b; return x + scope%[37]
def d6 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let (x, y) ← pure (a, b); return x + scope%[55]
def d9 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let x := (← pure a) + (← pure b); return x + scope%[40]
def d11 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do if a = 0 then return 1 else return scope%[33]
def d12 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do if h : a = 0 then return 1 else return scope%[43]
def d14 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do if let some x ← pure o then return x else return scope%[44]
def d27 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do match a, b with | 0, _ => return 1 | _, _ => return scope%[41]
def d28 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do match a with | 0 => return 1 | n+1 => return n + scope%[40]
def d29 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do match o with | some x => return x + scope%[30] | none => return scope%[37]
def d30 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do match (a, b) with | (x, y) => return x + scope%[44]
def d31 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do match ← pure o with | some x => return x + scope%[39] | none => return scope%[46]
def d32 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do match h : a with | 0 => return 1 | n+1 => return n + scope%[40]
def d36 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do have h : a = a := rfl; return scope%[21]
def d37 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do have : a = a := rfl; return scope%[21]
def d38 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let rec f (z : Nat) : Nat := z; return f a + scope%[25]
def d39 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let f := fun x => x + 1; return f a + scope%[29]
def d41 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do discard <| pure a; return scope%[20]
def d42 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let _ ← pure a; return scope%[20]
def d43 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let _ := a; return scope%[18]
def d44 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do assert! a = a; return scope%[29]
def d45 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do debug_assert! a = a; return scope%[17]
def d46 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do dbg_trace "x"; return scope%[32]
def d47 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do return a + scope%[18]
def d48 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do pure (a + scope%[21])
def d49 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let x := a |>.succ; return x + scope%[21]
def d50 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let mut arr := #[a]; arr := arr.push b; arr := arr.set! 0 1; return arr[0]! + scope%[46]
def d52 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let x : Nat := a; return x + scope%[21]
def d53 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let x : Nat ← pure a; return x + scope%[23]
def d54 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do do let x := a; discard <| pure x; return scope%[25]
def d55 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let mut p := p; p := { p with x := 1 }; return p.x + scope%[30]
def d56 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let a := a; let b := b; let c := a + b; return c + scope%[31]
def d62 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let mut x := 0; let mut y := 1; (x, y) := (y, x); return x + scope%[65]
def d63 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let mut x := 0; let mut y := 1; (x, y) ← pure (y, x); return x + scope%[71]
def io0 (a b : Nat) (o : Option Nat) (p : P) : IO Nat := do try let x ← pure a; return x + scope%[25] catch e => return scope%[31]
def io1 (a b : Nat) (o : Option Nat) (p : P) : IO Nat := do try return a catch _ => return scope%[21]
def io2 (a b : Nat) (o : Option Nat) (p : P) : IO Nat := do try return a finally discard <| pure 1
def io4 (a b : Nat) (o : Option Nat) (p : P) : IO Nat := do try throw <| IO.userError "x" catch | .userError m => return scope%[36] | _ => return scope%[44]
def io6 (a b : Nat) (o : Option Nat) (p : P) : IO Nat := do let x ← (pure a : IO Nat); IO.println s!"a{x}"; return scope%[37]
def io10 (a b : Nat) (o : Option Nat) (p : P) : IO Nat := do let x ← IO.mkRef a; x.set 1; x.modify (· + 1); return (← x.get) + scope%[47]
def d64 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do match a + 1 with | 0 | 1 => return scope%[32, 38] | _ => return scope%[46]
def d65 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do match a with | 0 | 1 => return scope%[24, 30] | _ => return scope%[38]
def d66 (a b : Nat) (o : Option Nat) (p : P) : Id Nat := do let x := match a + 1 with | 0 | 1 => scope%[40, 44] | _ => scope%[50]; return x + scope%[30]

/-! Tactics -/

theorem s0 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  have h2 : n = n := rfl
  all_goals next_scope[44]
  all_goals sorry
theorem s1 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  have h2 : n = n := by rfl
  all_goals next_scope[54]
  all_goals sorry
theorem s2 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  have := q
  all_goals next_scope[40]
  all_goals sorry
theorem s3 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  have ⟨x, y⟩ := p
  all_goals next_scope[51]
  all_goals sorry
theorem s4 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  let z := n
  all_goals next_scope[40]
  all_goals sorry
theorem s5 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  let ⟨z, w⟩ := p
  all_goals next_scope[51]
  all_goals sorry
theorem s6 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  replace q := q.symm
  all_goals next_scope[41]
  all_goals sorry
theorem s7 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  rw [q]
  all_goals next_scope[55]
  all_goals sorry
theorem s8 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  rw [q] at q
  all_goals next_scope[55]
  all_goals sorry
theorem s9 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  erw [q]
  all_goals next_scope[56]
  all_goals sorry
theorem s10 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  simp only [q]
  all_goals next_scope[26]
  all_goals sorry
theorem s11 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  simp [q]
  all_goals next_scope[26]
  all_goals sorry
theorem s12 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  norm_cast
  all_goals next_scope[60]
  all_goals sorry
theorem s13 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  norm_cast at q
  all_goals next_scope[60]
  all_goals sorry
theorem s14 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  push_cast
  all_goals next_scope[26]
  all_goals sorry
theorem s15 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  exfalso
  all_goals next_scope[29]
  all_goals sorry
theorem s16 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  by_cases hn : n = 0
  all_goals next_scope[53, 57]
  all_goals sorry
theorem s17 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  by_cases n = 0
  all_goals next_scope[54, 58]
  all_goals sorry
theorem s18 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  match p with | (a, b) => ?_
  all_goals next_scope[45]
  all_goals sorry
theorem s19 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  match p with | (a, b) => _
  all_goals next_scope[45]
  all_goals sorry
theorem s21 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  induction n <;> skip
  all_goals next_scope[42, 46]
  all_goals sorry
theorem s22 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  skip <;> try trivial
  all_goals next_scope[59]
  all_goals sorry
theorem s23 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  try rfl
  all_goals next_scope[39]
  all_goals sorry
theorem s24 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  first | rfl | skip
  all_goals next_scope[38]
  all_goals sorry
theorem s25 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  rcases p with ⟨a, b⟩
  all_goals next_scope[27]
  all_goals sorry
theorem s26 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  obtain ⟨a, b⟩ := p
  all_goals next_scope[27]
  all_goals sorry
theorem s27 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  obtain ⟨a, _⟩ : Nat × Nat := p
  all_goals next_scope[36]
  all_goals sorry
theorem s28 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  obtain ⟨a, b⟩ : Nat × Nat
  all_goals next_scope[33, 37]
  all_goals sorry
theorem s29 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  conv => lhs
  all_goals next_scope[46]
  all_goals sorry
theorem s30 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  conv => lhs; rw [q]
  all_goals next_scope[49]
  all_goals sorry
theorem s31 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  conv in n => rw [q]
  all_goals next_scope[54]
  all_goals sorry
theorem s33 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  suffices h2 : 5 = n by exact h2.symm
  all_goals next_scope[50]
  all_goals sorry
theorem s34 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  if h : n = 0 then ?_ else ?_
  all_goals next_scope[59, 63]
  all_goals sorry
theorem s36 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  · skip; next_scope[26]; sorry
  all_goals next_scope[]
  all_goals sorry
theorem s37 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  generalize n = m at q ⊢
  all_goals next_scope[27]
  all_goals sorry
theorem s39 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  iterate 2 skip
  all_goals next_scope[39]
  all_goals sorry
theorem s40 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  revert q; intro q
  all_goals next_scope[27]
  all_goals sorry
theorem s41 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  refine Eq.trans (b := 3) ?_ ?_
  all_goals next_scope[30, 34]
  all_goals sorry
theorem s42 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  if h : n = 0 then next_scope[66]; sorry else next_scope[80]; sorry
  all_goals next_scope[]
  all_goals sorry
theorem s43 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  if n = 0 then next_scope[66]; sorry else next_scope[80]; sorry
  all_goals next_scope[]
  all_goals sorry
theorem s44 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  match p with | (a, b) => next_scope[50]; sorry
  all_goals next_scope[]
  all_goals sorry
theorem s45 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  match n with | 0 | 1 => next_scope[62, 75]; sorry | _ => next_scope[88]; sorry
  all_goals next_scope[]
  all_goals sorry
theorem s46 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 := by
  match h : n with | 0 => next_scope[59]; sorry | k+1 => next_scope[72]; sorry
  all_goals next_scope[]
  all_goals sorry
theorem s47 (n : Nat) (p : Nat × Nat) (q : n = 3) : ∀ z : Nat × Nat, z.1 = z.1 := by
  intro x
  all_goals next_scope[35]
  all_goals sorry
theorem s48 (n : Nat) (p : Nat × Nat) (q : n = 3) : ∀ z : Nat × Nat, z.1 = z.1 := by
  intro (x, y)
  all_goals next_scope[65]
  all_goals sorry
theorem s49 (n : Nat) (p : Nat × Nat) (q : n = 3) : ∀ z : Nat × Nat, z.1 = z.1 := by
  intro ⟨x, y⟩
  all_goals next_scope[63]
  all_goals sorry
theorem s50 (n : Nat) (p : Nat × Nat) (q : n = 3) : ∀ z : Nat × Nat, z.1 = z.1 := by
  intro | (x, y) => ?_
  all_goals next_scope[60]
  all_goals sorry
theorem s51 (n : Nat) (p : Nat × Nat) (q : n = 3) : ∀ z : Nat × Nat, z.1 = z.1 := by
  rintro ⟨x, y⟩
  all_goals next_scope[36]
  all_goals sorry
theorem s52 (n : Nat) (p : Nat × Nat) (q : n = 3) : ∀ z : Nat × Nat, z.1 = z.1 := by
  intros
  all_goals next_scope[36]
  all_goals sorry
theorem s53 (n : Nat) (p : Nat × Nat) (q : n = 3) : ∃ x : Nat, (x = 1 ∧ n + 0 = n) ∧ x = 7 := by
  exists 1
  all_goals next_scope[146]
  all_goals sorry
theorem s54 (n : Nat) (p : Nat × Nat) (q : n = 3) : (fun a b : Nat => a) = (fun a b => a + n) := by
  funext x y
  all_goals next_scope[48]
  all_goals sorry
theorem s55 (n : Nat) (p : Nat × Nat) (q : n = 3) : (fun a b : Nat => a) = (fun a b => a + n) := by
  funext
  all_goals next_scope[64]
  all_goals sorry
theorem s56 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 ∧ n = 6 := by
  constructor <;> skip
  all_goals next_scope[47, 51]
  all_goals sorry
theorem s57 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 ∧ n = 6 := by
  apply And.intro <;> try trivial
  all_goals next_scope[93, 97]
  all_goals sorry
theorem s58 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 ∧ n = 6 := by
  constructor <;> norm_cast
  all_goals next_scope[115, 119]
  all_goals sorry
theorem s59 (n : Nat) (p : Nat × Nat) (q : n = 3) : n = 5 ∨ n = 6 := by
  left
  all_goals next_scope[34]
  all_goals sorry

/-! After the proof of an index -/

section
variable (xs : Array Nat) (i : Nat)
include xs i
def y0 (h : i < xs.size) : Nat := let y := xs[i]; scope%[23]
def y1 (h : 0 < xs.size) : Nat := let y := xs[0]; scope%[23]
def y2 (f : Fin xs.size) : Nat := let y := xs[f]; scope%[20]
def y3 : Nat := let y := #[1,2,3][1]; scope%[29]
def y4 (h : i + 1 < xs.size) : Nat := let y := xs[i]; scope%[25]
def y5 (h : i < xs.size ∧ True) : Nat := let y := xs[i]; scope%[27]
def y6 (v : Vector Nat 5) : Nat := let y := v[2]; scope%[21]
def y7 (v : Vector Nat 5) (h : i < 3) : Nat := let y := v[i]; scope%[26]
def y8 (v : Vector Nat 5) (f : Fin 5) : Nat := let y := v[f]; scope%[23]
def y9 : Nat := let y := xs[i]?; scope%[14]
def y10 : Nat := let y := xs[i]!; scope%[14]
def y11 (h : i < xs.size) : Nat := let y := xs[i]'h; scope%[20]
def y12 (h : i < xs.size) : Nat := let y := xs[i]'(by omega); scope%[22]
def y13 (h : i < xs.size) (h2 : i + 1 < xs.size) : Nat := let y := xs[i] + xs[i+1]; scope%[44]
def y14 (h : 3 < xs.size) : Nat := let y := xs[0] + xs[1] + xs[2]; scope%[42]
def y15 (l : List Nat) (h : l ≠ []) : Nat := let y := l.head h; scope%[19]
def y16 (l : List Nat) (h : 2 < l.length) : Nat := let y := l[1]; scope%[25]
def y17 : Nat := Id.run do for h : j in [0:xs.size] do { let y := xs[j]; let z := scope%[43] }; return 0
def y18 : Nat := Id.run do for h : j in 0...xs.size do { let y := xs[j]; let z := scope%[34] }; return 0
def y19 : Nat := Id.run do for h : j in 0...<xs.size do { let y := xs[j]; let z := scope%[34] }; return 0
def y21 : Nat := Id.run do for h : j in 1...xs.size do { let y := xs[j-1]; let z := scope%[38] }; return 0
def y22 (h : i < 4) : Nat := let y := #[1,2,3,4][i]; scope%[36]
def y23 (bs : ByteArray) (h : 0 < bs.size) : Nat := let y := bs[0]; scope%[24]
def y28 (s : Subarray Nat) (h : 0 < s.size) : Nat := let y := s[0]; scope%[25]
def y29 : Nat := Id.run do for h : j in *...xs.size do { let y := xs[j]; let z := scope%[33] }; return 0
def y30 (m : Std.HashMap Nat Nat) (h : 3 ∈ m) : Nat := let y := m[3]; scope%[26]
def y32 (h : i < 3) : Fin 5 := let y : Fin 5 := ⟨i, by omega⟩; let z := scope%[22]; y
end

/-! Macros of the file's own that do not apply -/

macro_rules | `($_xs[77]) => `(0)
macro_rules | `(if $_ then 77 else $_) => `(0)
macro_rules | `([77, 78]) => `([0])
macro_rules | `(#[77, 78]) => `(#[0])
macro_rules | `(77 + 78) => `(0)
macro_rules | `(($_, 77)) => `(0)
macro_rules | `(s!"a") => `("b")
macro_rules | `(have := 77; $_) => `(0)
macro_rules | `(let x := 77; $_) => `(0)
macro_rules | `(fun ($_ : Nat) => 77) => `(0)
macro_rules | `(tactic| rfl) => `(tactic| fail "x")
macro_rules | `(tactic| trivial) => `(tactic| fail "x")
macro_rules | `(tactic| exists 77) => `(tactic| skip)
macro_rules | `(tactic| have := 77) => `(tactic| skip)

def r0 (a b : Nat) : Nat := ([a][0]!) + scope%[19]
def r1 (a b : Nat) : Nat := (if h : 0 < 1 then #[a][0] else 1) + scope%[52]
def r2 (a b : Nat) : Nat := (if a = 1 then 2 else 3) + scope%[23]
def r3 (a b : Nat) : Nat := [1, 2, 3].length + scope%[21]
def r4 (a b : Nat) : Nat := #[1, 2, 3].size + scope%[25]
def r5 (a b : Nat) : Nat := (1 + 2) + scope%[14]
def r6 (a b : Nat) : Nat := (1, 2).1 + scope%[17]
def r7 (a b : Nat) : Nat := s!"c".length + scope%[14]
def r8 (a b : Nat) : Nat := (have := 1; this) + scope%[16]
def r9 (a b : Nat) : Nat := (have := 1; have := 2; let x := 3; let y := 4; this) + scope%[28]
def r10 (a b : Nat) : Nat := (let x := 1; let y := x; y) + scope%[20]
def r11 (a b : Nat) : Nat := (fun (x : Nat) => x) 3 + scope%[19]
def r13 (a b : Nat) : Nat := ((by trivial : True) |> fun _ => a) + scope%[22]

/-! The binders of definitions, with the macro scopes in their names: a fresh name keeps those the name has. -/

/-- The hygienic binders of `c`'s value, each once, with the scopes in its name. -/
def binders (c : Name) : CommandElabM MessageData := do
  let rec scopes : Name → List Nat
    | .num p k => if k < 1000 then scopes p ++ [k] else scopes p
    | .str p _ => scopes p
    | .anonymous => []
  let rec go : Expr → List (Name × List Nat)
    | .lam n t b _ | .forallE n t b _ => go t ++ (if n.hasMacroScopes then [(n.eraseMacroScopes, scopes n)] else []) ++ go b
    | .letE _ t v b _ => go t ++ go v ++ go b
    | .app f a => go f ++ go a
    | .mdata _ e | .proj _ _ e => go e
    | _ => []
  return m!"{(go ((← getConstInfo c).value! (allowOpaque := true))).eraseDups}"

macro "is_zero" : term => `(fun (n : Nat) => match n with | 0 => true | _ => false)
def isZero : Nat → Bool := is_zero
macro "grouped " x:term : term => `(fun (n m : Nat) => match n, m + 1 with | 0, 1 | 1, 0 => $x | _, k => k)
def groupedMatch : Nat → Nat → Nat := grouped 7
theorem symm : ∀ n m : Nat, n = m → m = n := by intro n; intro; intro h; exact h.symm
def reassigned (a b : Nat) : Id Nat := do let mut x ← pure a; x ← pure b; return x
def orElse (o : Option Nat) : Id Unit := do let some x ← pure o | return ()
mutual
def isEven : Nat → Bool | 0 => true | n+1 => isOdd n
def isOdd : Nat → Bool | 0 => false | n+1 => isEven n
end

def ack : Nat → Nat → Nat | 0, n => n + 1 | m+1, 0 => ack m 1 | m+1, n+1 => ack m (ack (m+1) n) termination_by m n => (m, n)
set_option linter.unusedVariables false in
def count (n : Nat) : Nat := if h : n = 0 then 0 else count (n - 1) + count (n - 2) decreasing_by all_goals (next_scope[67, 76]; omega)

/-- An arrow whose binder has no name. -/
elab "anonymous_arrow%" : term => return mkForall .anonymous .default (mkConst ``True) (mkConst ``True)
example : anonymous_arrow% = anonymous_arrow% := by conv => lhs; arg 2; tactic => next_scope[20]; rfl
example : anonymous_arrow% = anonymous_arrow% := by conv => lhs; ext; tactic => next_scope[20]; rfl
set_option tactic.hygienic false in
example : (∀ x : True, True) = (∀ x : True, True) := by conv => lhs; ext; tactic => have : True := x; rfl

/--
info: isZero: [(n, [6]), (n, [6, 14]), (x, [21])]
---
info: groupedMatch: [(n, [8]), (m, [8]), (n, [8, 28]), (x, [30]), (x, [46]), (k, [8])]
---
info: symm: [(m, [24])]
---
info: reassigned: [(__x, [17])]
---
info: orElse: [(__x, [10]), (__x, [10, 23]), (x, [36])]
---
info: isOdd._f: [(x, [37]), (x, [37, 49]), (x, [69])]
---
info: ack._unary: [(a, [0]), (x, [101]), (x, [7]), (x, [102]), (x, [7, 28]), (x, [8, 31]), (x, [103])]
-/
#guard_msgs in
run_cmd do
  for c in [`isZero, `groupedMatch, `symm, `reassigned, `orElse, `isOdd._f, `ack._unary] do logInfo m!"{c}: {← binders c}"
