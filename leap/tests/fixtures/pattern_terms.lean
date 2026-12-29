import Lean
open Lean Elab Command

/-- The identifiers and projections of a command that have info, each with its term and whether it binds it. -/
elab "#terms_in " c:command : command => do
  elabCommand c
  let text ← getFileMap
  let mut rows : Array (Nat × Nat × String) := #[]
  for tree in ← getInfoTrees do
    rows := tree.foldInfo (init := rows) fun ctx info rows => Id.run do
      let .ofTermInfo i := info | return rows
      let stx := if i.stx.isOfKind Parser.Term.identProjKind then i.stx[0] else i.stx
      unless stx.isIdent || stx.isOfKind fieldIdxKind do return rows
      let some r := stx.getRange? (canonicalOnly := true) | return rows
      let row := (r.start.byteIdx, r.stop.byteIdx, s!"{i.expr.getAppFn.constName?.getD .anonymous} {i.isBinder}")
      return if rows.contains row then rows else rows.push row
  for (a, b, term) in rows.qsort (fun x y => x.1 < y.1 || x.1 == y.1 && (x.2.1 < y.2.1 || x.2.1 == y.2.1 && x.2.2 < y.2.2)) do
    logInfo m!"{String.Pos.Raw.extract text.source ⟨a⟩ ⟨b⟩}: {term}"

structure Bar where
  a : Nat
  b : Nat
structure Foo where
  a : Nat
def bar : Bar := ⟨1, 2⟩
def Bar.twice (b : Bar) : Nat := b.a + b.a
inductive T | leaf | node (l : T) (n : Nat) (r : T)
open T

#terms_in example (y : Foo) (h : y.a = bar.b) : Nat := match y, h with | ⟨.(bar.2)⟩, rfl => 0
#terms_in example (y : Foo) (h : y.a = bar.b) : Nat := match y, h with | ⟨.(bar.b)⟩, rfl => 0
#terms_in example (y : Foo) (h : y.a = bar.twice) : Nat := match y, h with | ⟨.(bar.twice)⟩, rfl => 0
#terms_in def f : T → Nat
  | leaf => 0
  | node leaf n _ => n
  | .node (T.node l 2 r) 2 leaf => f l + f r
  | t@(node ..) => match t with | node (n := k) .. => k | _ => 0
#terms_in example (xs : List Nat) (c : Char) (n : Nat) : Nat := match xs, c, n with
  | [a, _], 'x', 3 => a
  | a :: as@(b :: _), _, k + 1 => a + b + as.length + k
  | _, _, _ => 0
#terms_in example (xs : Array Nat) : Nat := match xs with
  | #[a, (b : Nat)] => a + b
  | _ => 0
#terms_in example (x : Σ n : Nat, Fin n) : Nat := match x with | ⟨n, ⟨i, (h : i < n)⟩⟩ => i
#terms_in example (a b : Nat) (h : a = b) (p : b = 1) : a = 1 := match b, h, p with | _, rfl, p => p
#terms_in example (p : Nat × (Nat × Nat)) (h : p.1 = p.2.1) : Nat := match p, h with | (a, (b, c)), h => a + b + c
#terms_in example (x : Option (Nat × Nat)) : Nat := Id.run do
  let some (a, b) := x | return 0
  return a + b

-- Literals that are written as applications.
#terms_in example (i : Float) : Nat := match i with | Neg.neg 1.5 => 1 | _ => 0
#terms_in example (i : Int) : Nat := match i with | Neg.neg 2 => 1 | _ => 0
#terms_in example (i : Int) : Nat := match i with | -2 => 1 | _ => 0
#terms_in example (i : Int) : Nat := match i with | Int.ofNat 3 => 1 | Int.negSucc 4 => 2 | _ => 0
#terms_in example (n : Nat) : Nat := match n with | Nat.succ (Nat.succ k) => k | Nat.zero => 1 | _ => 0
#terms_in example (n : Nat) : Nat := match n with | HAdd.hAdd k 2 => k | _ => 0
#terms_in example (n : Nat) : Nat := match n with | Nat.add k 2 => k | _ => 0
#terms_in example (b : BitVec 8) : Nat := match b with | BitVec.ofNat 8 3 => 1 | 4#8 => 2 | 0x5#8 => 3 | _ => 0
#terms_in example (b : BitVec 8) : Nat := match b with | BitVec.ofNat _ 3 => 1 | _ => 0
#terms_in example (c : Char) : Nat := match c with | Char.ofNat 97 => 1 | 'b' => 2 | _ => 0
#terms_in example (x : Float32) : Nat := match x with | Neg.neg 2 => 1 | 1.5 => 2 | _ => 0
#terms_in example (xs : List Nat) : Nat := match xs with | List.cons 1 (List.cons b List.nil) => b | _ => 0
#terms_in example (xs : Array Nat) : Nat := match xs with | List.toArray [1, a] => a | _ => 0
