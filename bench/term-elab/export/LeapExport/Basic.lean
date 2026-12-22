/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean
public import Std.Data.HashMap.Basic
import LeapExport.Binary

/-!
# Writer for the Lean 4 NDJSON export format

Serializes an `Environment`'s constants as newline-delimited JSON. See `doc/dev/export_format.md`
for the format itself.
-/

open Lean
open Std (HashMap)

def Lean.BinderInfo.toJson : BinderInfo → Json
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

def Lean.ReducibilityHints.toJson : ReducibilityHints → Json
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular n => .mkObj [("regular", n.toNat)]

def Lean.QuotKind.toJson : QuotKind → Json
  | type => "type"
  | ctor => "ctor"
  | lift => "lift"
  | ind => "ind"

def Lean.DefinitionSafety.toJson : DefinitionSafety → Json
  | «unsafe» => "unsafe"
  | safe => "safe"
  | «partial» => "partial"

def Lean.KVMap.toJson (kvs: Lean.KVMap) : Json :=
  .mkObj <| kvs.entries.map (fun (k, v) => (k.toString, reprStr v))

namespace LeapExport

public structure Context where
  env : Environment

public structure State where
  visitedNames : HashMap Name Nat := HashMap.emptyWithCapacity 200000 |>.insert .anonymous 0
  visitedLevels : HashMap Level Nat := HashMap.emptyWithCapacity 1000 |>.insert .zero 0
  visitedExprs : HashMap ExprStructEq Nat := HashMap.emptyWithCapacity 10000000
  visitedConstants : NameHashSet := {}
  noMDataExprs : HashMap ExprStructEq Expr := HashMap.emptyWithCapacity 100000
  exportMData : Bool := false
  exportUnsafe : Bool := false
  ignoreMissing : Bool := false
  /-- Whether records are written in their binary form (`LeapExport.Binary`, as `dumpModules` writes them) rather
  than as JSON lines. -/
  binary : Bool := false
  /-- The module whose constants are dumped, the others' being referenced by name only (`dumpModules`). -/
  module? : Option Nat := none
  /-- In module mode, the module's own constants (its `ModuleData.constants`): each written in its own version, also
  when an earlier module realized the same constant (which `getModuleIdxFor?` names). -/
  own : NameMap ConstantInfo := {}
  /-- In module mode, the module and its transitive imports: a constant the module's constants mention from a module
  outside them (one realized in an asynchronous proof, which the module's data lacks) is written with the module's. -/
  closure : Std.HashSet Nat := {}
  /-- In module mode, for each constant several modules' data have (realized by each), the modules besides the one
  `getModuleIdxFor?` names: a module whose import closure has any of them sees the constant from there. -/
  alsoIn : NameMap (Array Nat) := {}
  /-- Maps the name of an inductive type to a list of names of corresponding recursors.
  This is used to facilitate exporting of related inductives, constructors, and recursors as a unit. -/
  recursorMap : NameMap NameSet := {}

public abbrev M := ReaderT Context <| StateT State IO

public def M.run (env : Environment) (act : M α) : IO α :=
  StateT.run' (s := {}) do
    ReaderT.run (r := { env }) do
      act

/--
Initialize the exporter state from an environment and cli options.
The `recursorMap` maps each inductive declaration's name to the list
of relevant recursors, which is used to ensure that for any inductive
declaration, the inductives, constructors, and recursors are exported
together in that order.
-/
public def initState (env : Environment) (cliOptions : List String := []) : M Unit := do
  let mut recursorMap : NameMap NameSet := {}
  for (_, constInfo) in env.constants do
    if let .recInfo recVal := constInfo then
      for indName in recVal.all do
        recursorMap := recursorMap.alter indName <|
          fun
          | none => some <| NameSet.empty.insert recVal.name
          | some recNames => some <| recNames.insert recVal.name
  modify fun st => { st with
    exportMData   := cliOptions.any (· == "--export-mdata")
    exportUnsafe  := cliOptions.any (· == "--export-unsafe")
    ignoreMissing := cliOptions.any (· == "--ignore-missing")
    recursorMap
  }

/-- A record of a name, level or expression: its JSON object without the index, or its binary form. -/
inductive Rec where
  | json (j : Json)
  | bin (b : ByteArray)
  deriving Inhabited

/-- The record in the form being written. -/
@[inline]
def record (bin : Unit → ByteArray) (json : Unit → Json) : M Rec := do
  return if (← get).binary then .bin (bin ()) else .json (json ())

/--
For a given primitive (name, level, expr) to be exported:
IFF it's been seen before, return its index within the export file
IFF it has not been seen before, add it to the cache, print it into the export, and return its cache index.
-/
@[inline]
def getIdx [Hashable α] [BEq α] (x : α) (namespaced: String) (getM : State → HashMap α Nat) (setM : State → HashMap α Nat → State) (rec : M Rec) : M Nat := do
  let m ← getM <$> get
  if let some idx := m[x]? then
    return idx
  let s ← rec
  let m ← getM <$> get
  let idx := m.size
  match s with
  | .bin b => (← IO.getStdout).write b
  | .json s => IO.println (s.setObjVal! namespaced idx).compress
  modify fun st => setM st ((getM st).insert x idx)
  return idx

def dumpName (n : Name) : M Nat := getIdx n "in" (·.visitedNames) ({ · with visitedNames := · }) do
  match n with
  | .anonymous => unreachable!
  | .str n s =>
    let pre ← dumpName n
    record (fun _ => Binary.str (Binary.nat (Binary.tag 1) pre) s) fun _ => .mkObj [
      ("str", .mkObj [
        ("pre", pre),
        ("str", s)
      ])
    ]
  | .num n i =>
    let pre ← dumpName n
    record (fun _ => Binary.nat (Binary.nat (Binary.tag 2) pre) i) fun _ => .mkObj [
      ("num", .mkObj [
        ("pre", pre),
        ("i", i)
      ])
    ]

def dumpLevel (l : Level) : M Nat := getIdx l "il" (·.visitedLevels) ({ · with visitedLevels := · }) do
  match l with
  | .zero | .mvar _ => unreachable!
  | .succ l =>
    let a ← dumpLevel l
    record (fun _ => Binary.nat (Binary.tag 3) a) fun _ => .mkObj [("succ", a)]
  | .max l1 l2 =>
    let a ← dumpLevel l1
    let b ← dumpLevel l2
    record (fun _ => Binary.nat (Binary.nat (Binary.tag 4) a) b) fun _ => .mkObj [("max", Json.arr #[a, b])]
  | .imax l1 l2 =>
    let a ← dumpLevel l1
    let b ← dumpLevel l2
    record (fun _ => Binary.nat (Binary.nat (Binary.tag 5) a) b) fun _ => .mkObj [("imax", Json.arr #[a, b])]
  | .param n =>
    let a ← dumpName n
    record (fun _ => Binary.nat (Binary.tag 6) a) fun _ => .mkObj [("param", a)]

def dumpUparams (uparams : List Name) : M Json := do
  let nameIdxs ← uparams.mapM dumpName
  let _ ← (uparams.map (Level.param)).mapM dumpLevel
  pure nameIdxs.toJson

def dumpNames (uparams : List Name) : M Json := do
  let nameIdxs ← uparams.mapM dumpName
  return nameIdxs.toJson

private def exportedAnnotation? (e : Expr) : Option (Name × DataValue) :=
  if Meta.DiscrTree.hasNoindexAnnotation e then some (`noindex, .ofBool true)
  else if let .mdata d _ := e then
    match d.entries with
    | [(`sunfoldMatch, .ofBool true)] => some (`sunfoldMatch, .ofBool true)
    | [(`sunfoldMatchInputs, .ofNat inputs)] => some (`sunfoldMatchInputs, .ofNat inputs)
    | [(`sunfoldMatchAlt, .ofBool true)] => some (`sunfoldMatchAlt, .ofBool true)
    | [(`_inaccessible, .ofBool true)] => some (`_inaccessible, .ofBool true)
    | _ => none
  else none

/-- Retain the metadata used by code generation, discrimination trees, smart unfolding and the inaccessible
patterns of matchers. -/
def removeMData (e : Expr) : M Expr := do
  if let some x := (← get).noMDataExprs[(e : ExprStructEq)]? then
    return x
  let e' ← match e with
  | .mdata _ e' =>
    if isMarkedBorrowed e || (exportedAnnotation? e).isSome then pure <| e.updateMData! (← removeMData e')
    else removeMData e'
  | .fvar .. | .mvar ..=> unreachable!
  | .bvar .. | .sort .. | .const .. | .lit _ => pure e
  | .app f a =>
    pure <| e.updateApp! (← removeMData f) (← removeMData a)
  | .lam _ d b _ =>
    pure <| e.updateLambdaE! (← removeMData d) (← removeMData b)
  | .letE _ d v b _ =>
    -- Normalize `nonDep` to `false` to avoid duplicate expression indices.
    -- Lean's `BEq` for `Expr` considers the `nonDep` flag, but external type checkers
    -- (e.g., nanoda_lib) treat expressions as identical regardless of this optimization hint.
    -- Without normalization, the same expression can get different indices, causing parse errors.
    -- See: https://github.com/ammkrn/lean4export/commit/eb023e5
    pure <| e.updateLet! (← removeMData d) (← removeMData v) (← removeMData b) false
  | .forallE _ d b _ =>
    pure <| e.updateForallE! (← removeMData d) (← removeMData b)
  | .proj _ _ e2 =>
    pure <| e.updateProj! (← removeMData e2)
  modify (fun st => { st with noMDataExprs := st.noMDataExprs.insert (e : ExprStructEq) e' })
  pure e'

mutual

public partial def dumpExprAux (e : Expr) : M Nat := do
  getIdx (e : ExprStructEq) "ie" (·.visitedExprs) ({ · with visitedExprs := · }) do
    match e with
    | .fvar .. | .mvar .. => panic! "cannot export free variables or metavariables"
    | .mdata a e' =>
      let x ← dumpExprAux e'
      let bin ← if let some (key, val) := exportedAnnotation? e then
          let k ← dumpName key
          match val with
          | .ofBool b =>
            pure fun (_ : Unit) => Binary.bool ((Binary.nat (Binary.nat (Binary.nat (Binary.tag 21) x) 1) k).push 1) b
          | .ofNat n =>
            pure fun (_ : Unit) => Binary.nat ((Binary.nat (Binary.nat (Binary.nat (Binary.tag 21) x) 1) k).push 3) n
          | _ => unreachable!
        else pure fun (_ : Unit) => Binary.nat (Binary.tag 10) x
      record bin fun _ => .mkObj [
        ("mdata", .mkObj [
            ("data", a.toJson),
            ("expr", x)
        ])
      ]
    | .bvar i => record (fun _ => Binary.nat (Binary.tag 11) i) fun _ => .mkObj [("bvar", i)]
    | .lit (.natVal i) => dumpNatDeps; record (fun _ => Binary.nat (Binary.tag 12) i) fun _ => .mkObj [("natVal", s!"{i}")]
    | .lit (.strVal s) => dumpStrDeps; record (fun _ => Binary.str (Binary.tag 13) s) fun _ => .mkObj [("strVal", s)]
    | .lit (.byteArrayVal bs) => dumpByteArrayDeps; record (fun _ => Binary.bytes (Binary.tag 22) bs) fun _ => .mkObj [("byteArrayVal", toJson (bs.toList.map (·.toNat)))]
    | .sort l =>
      let l ← dumpLevel l
      record (fun _ => Binary.nat (Binary.tag 14) l) fun _ => .mkObj [("sort", l)]
    | .const n us =>
      let n ← dumpName n
      let us ← us.mapM dumpLevel
      record (fun _ => Binary.nats (Binary.nat (Binary.tag 15) n) us.toArray) fun _ => .mkObj [
        ("const", .mkObj [
          ("name", n),
          ("us", us.toJson)
        ])
      ]
    | .app f a =>
      let f ← dumpExprAux f
      let a ← dumpExprAux a
      record (fun _ => Binary.nat (Binary.nat (Binary.tag 16) f) a) fun _ => .mkObj [
        ("app", .mkObj [
          ("fn", f),
          ("arg", a)
        ])
      ]
    | .lam n d b bi =>
      let n ← dumpName n
      let d ← dumpExprAux d
      let b ← dumpExprAux b
      record (fun _ => Binary.binderInfo (Binary.nat (Binary.nat (Binary.nat (Binary.tag 17) n) d) b) bi) fun _ => .mkObj [
        ("lam", .mkObj [
          ("name", n),
          ("type", d),
          ("body", b),
          ("binderInfo", bi.toJson)
        ])
      ]
    | .forallE n d b bi =>
      let n ← dumpName n
      let d ← dumpExprAux d
      let b ← dumpExprAux b
      record (fun _ => Binary.binderInfo (Binary.nat (Binary.nat (Binary.nat (Binary.tag 18) n) d) b) bi) fun _ => .mkObj [
        ("forallE", .mkObj [
          ("name", n),
          ("type", d),
          ("body", b),
          ("binderInfo", bi.toJson)
        ])
      ]
    | .letE n d v b nondep =>
      let n ← dumpName n
      let d ← dumpExprAux d
      let v ← dumpExprAux v
      let b ← dumpExprAux b
      record (fun _ => Binary.bool (Binary.nat (Binary.nat (Binary.nat (Binary.nat (Binary.tag 19) n) d) v) b) nondep) fun _ => .mkObj [
        ("letE", .mkObj [
          ("name", n),
          ("type", d),
          ("value", v),
          ("body", b),
          ("nondep", nondep)
        ])
      ]
    | .proj s i e =>
      let s ← dumpName s
      let e ← dumpExprAux e
      record (fun _ => Binary.nat (Binary.nat (Binary.nat (Binary.tag 20) s) i) e) fun _ => .mkObj [
        ("proj", .mkObj [
          ("typeName", s),
          ("idx", i),
          ("struct", e)
        ])
      ]
where
  dumpNatDeps : M Unit := do
    let nat := ``Nat
    if (!(← get).visitedConstants.contains nat) && ((← read).env.find? nat).isSome
    then dumpConstant nat
  dumpStrDeps : M Unit := do
    let charOfNat := ``Char.ofNat
    if (!(← get).visitedConstants.contains charOfNat) && ((← read).env.find? charOfNat).isSome
    then dumpConstant charOfNat
    let stringOfList := ``String.ofList
    if (!(← get).visitedConstants.contains stringOfList) && ((← read).env.find? stringOfList).isSome
    then dumpConstant stringOfList
  dumpByteArrayDeps : M Unit := do
    let ba := ``ByteArray
    if (!(← get).visitedConstants.contains ba) && ((← read).env.find? ba).isSome
    then dumpConstant ba

public partial def dumpExpr (e : Expr) : M Nat := do
    let aux (e : Expr) : M Expr := do
      -- Per module the results are kept for the module's other constants.
      if (← get).module?.isNone then
        modify (fun st => { st with noMDataExprs := HashMap.emptyWithCapacity })
      removeMData e
    dumpExprAux <| ← if (← get).exportMData then pure e else aux e

public partial def dumpConstant (c : Name) : M Unit := do
  let own := (← get).own.find? c
  let some declar := own <|> (← read).env.find? c
    | if (← get).ignoreMissing then return else panic! s!"Constant {c} not found in environment."
  if (declar.isUnsafe && !(← get).exportUnsafe) || (← get).visitedConstants.contains c then
    return
  if let some m := (← get).module? then
    if own.isNone then
      match ((← read).env.getModuleIdxFor? c).map ModuleIdx.toNat with
      | some j =>
        let closure := (← get).closure
        if j == m || closure.contains j || ((← get).alsoIn.find? c).any (·.any closure.contains) then return
      | none => return
  modify fun st => { st with visitedConstants := st.visitedConstants.insert c }
  match declar with
  | .axiomInfo val => do
    dumpDeps val.type
    dumpObj [
      ("axiom", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("isUnsafe", val.isUnsafe)
      ])
    ]
  | .defnInfo val => do
    if val.safety != .safe && val.all matches _ :: _ :: _ then
      -- A mutualDefnDecl is installed as one block. A selected root can reach
      -- only one member through its body, even though its `all` names the rest.
      let own := (← get).own
      let env := (← read).env
      let members ← val.all.mapM fun n => do
        let some (.defnInfo d) := own.find? n <|> env.find? n
          | throw <| IO.userError s!"missing member {n} of mutual definition {c}"
        modify fun st => { st with visitedConstants := st.visitedConstants.insert n }
        pure d
      -- Emit every external dependency before the consecutive definition records.
      let fields ← members.mapM defFields
      fields.forM dumpObj
    else
      dumpObj (← defFields val)
  | .opaqueInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    dumpObj [
      ("opaque", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("value", ← dumpExpr val.value),
        ("all", ← dumpNames val.all),
        ("isUnsafe", val.isUnsafe)
      ])
    ]
  | .thmInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    dumpObj [
      ("thm", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("value", ← dumpExpr val.value),
        ("all", ← dumpNames val.all)
      ])
    ]
  | .quotInfo _ =>
    -- Always dump full Quot package in the sensible order
    dumpConstant ``Eq
    for c in [`Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do
      let some (.quotInfo val) := (← read).env.find? c
        | if (← get).ignoreMissing then return else panic! s!"Constant {c} not found in environment."
      modify fun st => { st with visitedConstants := st.visitedConstants.insert c }
      dumpObj [
        ("quot", .mkObj [
          ("name", ← dumpName val.name),
          ("levelParams", ← dumpUparams val.levelParams),
          ("type", ← dumpExpr val.type),
          ("kind", val.kind.toJson)
        ])
      ]
  | .inductInfo baseIndVal => do
    let mut indVals := #[]
    let mut ctorVals := #[]
    let mut recursorNames := NameSet.empty
    for indName in baseIndVal.all do
      let val := ((← read).env.find? indName |>.get!).inductiveVal!
      assert! ((!val.isUnsafe) || (← get).exportUnsafe)
      indVals := indVals.push val
      for ctor in val.ctors do
        match ((← read).env.find? ctor |>.get!) with
        | .ctorInfo ctorVal =>
          assert! ((!ctorVal.isUnsafe) || (← get).exportUnsafe)
          ctorVals := ctorVals.push ctorVal
        | _ => panic! "Expected a `ConstantInfo.ctorInfo`."
      modify fun st => { st with visitedConstants:= st.visitedConstants.insert indName }
      dumpDeps val.type
      if let .some names := (← get).recursorMap.get? baseIndVal.name
      then recursorNames := recursorNames.union names
      else assert! ctorVals.size == 0

    /- We dump the constructor dependencies (which will not include the inductives in this block since we've
    added the names to `visitedConstants`) before actually outputting anything in this inductive block to
    ensure e.g. the `LT` in `Fin.mk` is dumped before this inductive block appears in the export file. -/
    for ctorVal in ctorVals do
      modify fun st => { st with visitedConstants:= st.visitedConstants.insert ctorVal.name }
      dumpDeps ctorVal.type

    let mut recursorVals := #[]
    for recursorName in recursorNames do
      match ((← read).env.find? recursorName |>.get!) with
      | .recInfo recVal =>
        assert! ((!recVal.isUnsafe) || (← get).exportUnsafe)
        recursorVals := recursorVals.push recVal
      | _ => panic! "expected a `constantinfo.recinfo`."
    for recursorVal in recursorVals do
      modify fun st => { st with visitedConstants:= st.visitedConstants.insert recursorVal.name }
      dumpDeps recursorVal.type

    /- We only dump these after we've already dumped the `recursorVal` type and added the name
    to `visitedConstants` so that `dumpDeps` does not retry dumping the appearance of `Foo.rec` -/
    for recursorVal in recursorVals do
      for rule in recursorVal.rules do
        dumpDeps rule.rhs

    let inductiveValsJson ← indVals.mapM <| fun indVal => do
      pure <| Json.mkObj [
          ("name", ← dumpName indVal.name),
          ("levelParams", ← dumpUparams indVal.levelParams),
          ("type", ← dumpExpr indVal.type),
          ("numParams", indVal.numParams),
          ("numIndices", indVal.numIndices),
          ("all", ← dumpNames indVal.all),
          ("ctors", ← dumpNames indVal.ctors),
          ("numNested", indVal.numNested),
          ("isRec", indVal.isRec),
          ("isUnsafe", indVal.isUnsafe),
          ("isImpredicative", indVal.isImpredicative),
          ("isK", indVal.isK),
          ("hasProjections", indVal.hasProjections),
          ("hasEta", indVal.hasEta),
          ("hasLargeElim", indVal.hasLargeElim),
      ]
    let ctorValsJson ← ctorVals.mapM <| fun ctorVal => do
      pure <| Json.mkObj [
          ("name", ← dumpName ctorVal.name),
          ("levelParams", ← dumpUparams ctorVal.levelParams),
          ("type", ← dumpExpr ctorVal.type),
          ("induct", ← dumpName ctorVal.induct),
          ("cidx", ctorVal.cidx),
          ("numParams", ctorVal.numParams),
          ("numFields", ctorVal.numFields),
          ("isUnsafe", ctorVal.isUnsafe)
      ]
    let recursorValsJson ← recursorVals.mapM <| fun recursorVal => do
      pure <| Json.mkObj [
          ("name", ← dumpName recursorVal.name),
          ("levelParams", ← dumpUparams recursorVal.levelParams),
          ("type", ← dumpExpr recursorVal.type),
          ("all", ← dumpNames recursorVal.all),
          ("numParams", recursorVal.numParams),
          ("numIndices", recursorVal.numIndices),
          ("numMotives", recursorVal.numMotives),
          ("numMinors", recursorVal.numMinors),
          ("rules", (← recursorVal.rules.mapM dumpRecRule).toJson),
          ("k", recursorVal.k),
          ("isUnsafe", recursorVal.isUnsafe),
      ]
    dumpObj [
      ("inductive", Json.mkObj [
        ("types", inductiveValsJson.toJson),
        ("ctors", ctorValsJson.toJson),
        ("recs", recursorValsJson.toJson),
      ])
    ]
  | .ctorInfo val => dumpConstant val.induct
  | .recInfo val =>
    for indName in val.all do
      dumpConstant indName
where
  dumpDeps e := do
    for c in e.getUsedConstants do
      dumpConstant c
  defFields (val : DefinitionVal) : M (List (String × Json)) := do
    dumpDeps val.type
    dumpDeps val.value
    return [
      ("def", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("value", ← dumpExpr val.value),
        ("hints", val.hints.toJson),
        ("safety", val.safety.toJson),
        ("all", ← dumpNames val.all)
      ])
    ]
  /- Return these for inclusion inline with the exported `recInfo`. -/
  dumpRecRule (rule : RecursorRule) : M Json := do
    return Json.mkObj [
      ("ctor", ← dumpName rule.ctor),
      ("nfields", rule.nfields),
      ("rhs", ← dumpExpr rule.rhs),
    ]
  dumpObj (fields : List (String × Json)) : M Unit := do
    if (← get).binary then
      (← IO.getStdout).write (Binary.constant (Json.mkObj fields))
    else
      IO.println <| Json.mkObj fields |>.compress

end

def exportMetadata : Json :=
  let leanMeta := Json.mkObj [
    ("version", versionString),
    ("githash", githash)
  ]
  let exporterMeta := Json.mkObj [
    ("name", "lean4export"),
    ("version", "3.1.0")
  ]
  let formatMeta := Json.mkObj [
    ("version", "3.1.0")
  ]

  Json.mkObj [
    ("meta", Json.mkObj [
      ("exporter", exporterMeta),
      ("lean", leanMeta),
      ("format", formatMeta)
    ])
  ]

public def dumpMetadata : M Unit := do
  IO.println exportMetadata.compress


/--
Exports `constants?` from `env`, or every constant in scope if none are given (including internal
ones such as `_default`, `_sunfold` and private constants, which elaboration consults).

Each constant is dumped with its dependencies, so the export is closed under them either way.
-/
public def dumpEnv
    (env : Environment) (constants? : Option (List Name) := none) (cliOptions : List String := [])
: IO Unit :=
  let constants := constants?.getD (env.constants.toList.map Prod.fst)
  M.run env do
    let _ ← initState env cliOptions
    dumpMetadata
    for c in constants do
      modify fun st => { st with noMDataExprs := {} }
      dumpConstant c

/-- Module `i` and the modules it imports transitively, by index. -/
def importClosure (env : Environment) (index : NameMap Nat) (i : Nat) : Std.HashSet Nat := Id.run do
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert i
  let mut todo := #[i]
  while h : todo.size > 0 do
    let j := todo.back
    todo := todo.pop
    for imp in env.header.moduleData[j]!.imports do
      if let some k := index.find? imp.module then
        unless seen.contains k do
          seen := seen.insert k
          todo := todo.push k
  return seen

/-- A name as the array of its components. -/
def nameComponents : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameComponents p).push s
  | .num p k => (nameComponents p).push k

/-- Module `i`'s line of `visibility.jsonl`: for a `module` file, the constants of its private data (as `env` was
imported) that its exported `.olean` leaves out or turns into an axiom. -/
unsafe def visibilityLineImpl (env : Environment) (i : Nat) : IO String := do
  let d := env.header.moduleData[i]!
  if !d.isModule then
    return "{\"module\":false}"
  -- The regions stay mapped: the exported data is only compared with, and they are small.
  let (pub, _) ← readModuleData (← findOLean env.header.moduleNames[i]!)
  let exported : NameMap ConstantInfo := pub.constants.foldl (init := {}) fun m c => m.insert c.name c
  let mut absent := #[]
  let mut axioms := #[]
  for c in d.constants do
    match exported.find? c.name with
    | none => absent := absent.push (Json.arr (nameComponents c.name))
    | some (.axiomInfo _) => if !(c matches .axiomInfo _) then axioms := axioms.push (Json.arr (nameComponents c.name))
    | some _ => pure ()
  return Json.compress (.mkObj [("module", true), ("absent", .arr absent), ("axioms", .arr axioms)])

@[implemented_by visibilityLineImpl]
opaque visibilityLine (env : Environment) (i : Nat) : IO String

/-- A function's `WF.EqnInfo` as record 36: its name, universe parameters, the type and the value (the definition
after `cleanPreDef`, its recursive calls to the functions of its clique), the clique's names, the name of the
non-recursive definition, and the fixed parameters: their number, each function's map from its parameters to the
fixed ones (an index plus one, 0 for a varying parameter), and the dependencies among them. -/
def dumpWfEqnInfo (info : Elab.WF.EqnInfo) : M Unit := do
  let name ← dumpName info.declName
  let lps ← info.levelParams.toArray.mapM dumpName
  let ty ← dumpExpr info.type
  let v ← dumpExpr info.value
  let decls ← info.declNames.mapM dumpName
  let nonRec ← dumpName info.declNameNonRec
  let ps := info.fixedParamPerms
  let mut b := Binary.nats (Binary.nat (Binary.nat (Binary.nats (Binary.nat (Binary.tag 36) name) lps) ty) v) decls
  b := Binary.nat (Binary.nat b nonRec) ps.numFixed
  b := Binary.nat b ps.perms.size
  for perm in ps.perms do
    b := Binary.nats b (perm.map fun | some k => k + 1 | none => 0)
  b := Binary.nat b ps.revDeps.size
  for ds in ps.revDeps do
    b := Binary.nat b ds.size
    for d in ds do
      b := Binary.nats b d
  (← IO.getStdout).write b

/-- A structural pre-definition as record 37, including its source value before smart unfolding. -/
def dumpStructuralEqnInfo (info : Elab.Structural.EqnInfo) : M Unit := do
  let name ← dumpName info.declName
  let lps ← info.levelParams.toArray.mapM dumpName
  let ty ← dumpExpr info.type
  let value ← dumpExpr info.value
  let decls ← info.declNames.mapM dumpName
  let mut b := Binary.nats (Binary.nat (Binary.nat (Binary.nats (Binary.nat (Binary.tag 37) name) lps) ty) value) decls
  b := Binary.nat (Binary.nat b info.recArgPos) info.fixedParamPerms.numFixed
  b := Binary.nat b info.fixedParamPerms.perms.size
  for perm in info.fixedParamPerms.perms do
    b := Binary.nats b (perm.map fun | some k => k + 1 | none => 0)
  b := Binary.nat b info.fixedParamPerms.revDeps.size
  for ds in info.fixedParamPerms.revDeps do
    b := Binary.nat b ds.size
    for d in ds do
      b := Binary.nats b d
  (← IO.getStdout).write b

/--
Exports the constants of each module of `env`'s import closure to its own file in `dir`, `i.bin` for the
`i`-th module in import order (whose names `modules.txt` lists and whose direct imports `imports.txt` lists by
index), in binary; of the modules `only?` names if given. A file holds the module's constants and the names, levels and expressions they mention, numbered from
its start; constants of other modules are referenced by name only.
-/
public def dumpModules (env : Environment) (dir : System.FilePath) (only? : Option (List Name))
    (cliOptions : List String := []) : IO Unit := do
  IO.FS.createDirAll dir
  let modules := env.header.moduleNames
  IO.FS.writeFile (dir / "modules.txt") (String.join (modules.toList.map (s!"{·}\n")))
  -- Line `i`: the `i`-th module's direct imports, each its index followed by `p` if it is public (re-exported),
  -- `a` if it is `import all` and `m` if it is `meta`.
  let index : NameMap Nat := modules.foldl (init := {}) fun (m : NameMap Nat) n => m.insert n m.size
  IO.FS.writeFile (dir / "imports.txt") <| String.join <| env.header.moduleData.toList.map fun d =>
    " ".intercalate (d.imports.toList.filterMap fun i => (index.find? i.module).map fun k =>
      s!"{k}{if i.isExported then "p" else ""}{if i.importAll then "a" else ""}{if i.isMeta then "m" else ""}") ++ "\n"
  -- Line `i`: whether the `i`-th module is a `module` file, and if so the constants its exported part leaves out or
  -- exports as an axiom, which a module importing it without `import all` does not see or sees without a body.
  let h ← IO.FS.Handle.mk (dir / "visibility.jsonl") .write
  for i in [0:modules.size] do
    h.putStrLn (← visibilityLine env i)
  M.run env do
    let _ ← initState env cliOptions
    -- The environment holds every constant, unsafe ones too (`implemented_by` targets, `unsafe def`s, the
    -- `_unsafe_rec` copies of `partial` definitions).
    let alsoIn := Id.run do
      let mut alsoIn : NameMap (Array Nat) := {}
      for i in [0:modules.size] do
        for c in env.header.moduleData[i]!.constNames do
          if (env.getModuleIdxFor? c).map ModuleIdx.toNat != some i then
            alsoIn := alsoIn.insert c ((alsoIn.find? c).getD #[] |>.push i)
      return alsoIn
    modify fun st => { st with binary := true, exportUnsafe := true, alsoIn }
    for i in [0:modules.size] do
      if only?.any (!·.contains modules[i]!) then continue
      modify fun st => { st with
        visitedNames := ({} : HashMap Name Nat).insert .anonymous 0, visitedLevels := ({} : HashMap Level Nat).insert .zero 0,
        visitedExprs := {}, visitedConstants := {}, noMDataExprs := {}, module? := some i,
        own := env.header.moduleData[i]!.constants.foldl (fun m c => m.insert c.name c) {},
        closure := importClosure env index i }
      let h ← IO.FS.Handle.mk (dir / s!"{i}.bin") .write
      IO.withStdout (.ofHandle h) do
        for c in env.header.moduleData[i]!.constNames do
          dumpConstant c
        -- The source definitions from which recursive functions' equation lemmas are stated.
        for c in env.header.moduleData[i]!.constNames do
          if let some info := Elab.WF.eqnInfoExt.find? env c then
            dumpWfEqnInfo info
          if let some info := Elab.Structural.eqnInfoExt.find? env c then
            dumpStructuralEqnInfo info

end LeapExport
