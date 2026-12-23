module

prelude
public import Lean

/-!
# The binary form of the export records

The records of the NDJSON export, in the same order, each as a tag byte and its fields: names (1, 2), levels
(3–6) and expressions (10–21) as `Basic.lean` writes them, constants (30–35) from their JSON objects here. Numbers (and natural
number literals) are LEB128, strings and lists are a length and their contents, booleans a byte. The indices
of names, levels and expressions are left out: they are dense, so a record's index is its position among the
records of its kind. Of metadata only the compiler's `borrowed` annotation (10, as the annotated expression) and the
`noindex`, `sunfoldMatch` and `sunfoldMatchAlt` annotations (21, the annotated expression and metadata entries) are written.
-/

open Lean

namespace LeapExport.Binary

public partial def nat (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then b.push n.toUInt8 else nat (b.push (n % 128 + 128).toUInt8) (n / 128)

public def str (b : ByteArray) (s : String) : ByteArray :=
  nat b s.utf8ByteSize ++ s.toUTF8

public def bytes (b : ByteArray) (bs : ByteArray) : ByteArray :=
  nat b bs.size ++ bs

public def bool (b : ByteArray) (x : Bool) : ByteArray :=
  b.push (if x then 1 else 0)

end LeapExport.Binary

def Lean.Json.getN (j : Json) (k : String) : Nat := (j.getObjValAs? Nat k).toOption.get!
def Lean.Json.getS (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.get!
def Lean.Json.getB (j : Json) (k : String) : Bool := (j.getObjValAs? Bool k).toOption.get!
def Lean.Json.getNs (j : Json) (k : String) : Array Nat := (j.getObjValAs? (Array Nat) k).toOption.get!

namespace LeapExport.Binary

public def nats (b : ByteArray) (xs : Array Nat) : ByteArray :=
  xs.foldl nat (nat b xs.size)

/-- A record's tag. -/
public def tag (t : UInt8) : ByteArray := ByteArray.empty.push t

public def binderInfo (b : ByteArray) : BinderInfo → ByteArray
  | .default => b.push 0
  | .implicit => b.push 1
  | .strictImplicit => b.push 2
  | .instImplicit => b.push 3

def common (j : Json) (b : ByteArray) : ByteArray :=
  nat (nats (nat b (j.getN "name")) (j.getNs "levelParams")) (j.getN "type")

def hints (j : Json) (b : ByteArray) : ByteArray :=
  match j.getObjValD "hints" with
  | .str "opaque" => b.push 0
  | .str "abbrev" => b.push 1
  | h => nat (b.push 2) (h.getN "regular")

def safety (j : Json) (b : ByteArray) : ByteArray :=
  b.push <| match j.getS "safety" with
    | "unsafe" => 0
    | "safe" => 1
    | _ => 2

def list (j : Json) (b : ByteArray) (k : String) (f : Json → ByteArray → ByteArray) : ByteArray :=
  let xs : Array Json := (j.getObjValAs? (Array Json) k).toOption.get!
  xs.foldl (fun b x => f x b) (nat b xs.size)

def inductType (j : Json) (b : ByteArray) : ByteArray :=
  let b := nats (nats (nat (nat (common j b) (j.getN "numParams")) (j.getN "numIndices")) (j.getNs "all")) (j.getNs "ctors")
  let b := bool (bool (nat b (j.getN "numNested")) (j.getB "isRec")) (j.getB "isUnsafe")
  bool (bool (bool (bool (bool b (j.getB "isImpredicative")) (j.getB "isK")) (j.getB "hasProjections")) (j.getB "hasEta")) (j.getB "hasLargeElim")

def ctor (j : Json) (b : ByteArray) : ByteArray :=
  let b := nat (nat (nat (nat (common j b) (j.getN "induct")) (j.getN "cidx")) (j.getN "numParams")) (j.getN "numFields")
  bool b (j.getB "isUnsafe")

def recRule (j : Json) (b : ByteArray) : ByteArray :=
  nat (nat (nat b (j.getN "ctor")) (j.getN "nfields")) (j.getN "rhs")

def recursor (j : Json) (b : ByteArray) : ByteArray :=
  let b := nats (common j b) (j.getNs "all")
  let b := nat (nat (nat (nat b (j.getN "numParams")) (j.getN "numIndices")) (j.getN "numMotives")) (j.getN "numMinors")
  bool (bool (list j b "rules" recRule) (j.getB "k")) (j.getB "isUnsafe")

/-- The record of a constant, as its JSON object. -/
public def constant (j : Json) : ByteArray := Id.run do
  let b := ByteArray.empty
  let field k := (j.getObjVal? k).toOption
  if let some a := field "def" then return nats (safety a (hints a (nat (common a (b.push 31)) (a.getN "value")))) (a.getNs "all")
  if let some a := field "thm" then return nats (nat (common a (b.push 33)) (a.getN "value")) (a.getNs "all")
  if let some a := field "axiom" then return bool (common a (b.push 30)) (a.getB "isUnsafe")
  if let some a := field "opaque" then return bool (nats (nat (common a (b.push 32)) (a.getN "value")) (a.getNs "all")) (a.getB "isUnsafe")
  if let some a := field "quot" then
    let k : UInt8 := match a.getS "kind" with | "type" => 0 | "ctor" => 1 | "lift" => 2 | _ => 3
    return (common a (b.push 34)).push k
  let a := (field "inductive").get!
  return list a (list a (list a (b.push 35) "types" inductType) "ctors" ctor) "recs" recursor

end LeapExport.Binary
