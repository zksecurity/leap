import Lean
/-! Run as `lean --run checker.lean CLAIM OUT IMPORTS...`, with OUT and Lean's own modules in `LEAN_PATH`: writes into OUT the modules that
`checker.py` has checked, constant by constant, as no Lean would build them, and
a module `RootK` for each IMPORTS, the modules that it imports. `Def`, `Truth`, `Block` and `VLean.Core` are there. -/
open Lean

def writeAlone (out : System.FilePath) (name : Name) (imports : Array Name) (constants : Array ConstantInfo) : IO Unit :=
  saveModuleData (out / s!"{name}.olean") name {
    isModule := false, imports := imports.map ({ module := · }), constants, constNames := constants.map (·.name)
    extraConstNames := #[], entries := #[] }

def write (out : System.FilePath) (name : Name) (imports : Array Name) : Array ConstantInfo → IO Unit :=
  writeAlone out name (#[`Init] ++ imports)

/-- The constants of `env` that `c` rests on, with all that belongs to inductive types and quotients, and `c`. -/
def closure (env : Environment) (c : ConstantInfo) : Array ConstantInfo := Id.run do
  let mut seen : NameSet := {}
  let mut found := #[c]
  let mut left := c.getUsedConstantsAsSet.toArray ++ #[``Nat, ``String.ofList, ``Char.ofNat, ``Quot]
  while h : left.size > 0 do
    let n := left[left.size - 1]
    left := left.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    found := found.push c
    left := left ++ c.getUsedConstantsAsSet.toArray
    match c with
    | .inductInfo t => left := left ++ t.all ++ t.ctors ++ [mkRecName n] ++ (List.range t.numNested).map fun i => n.str s!"rec_{i + 1}"
    | .quotInfo _ => left := left ++ [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Eq]
    | _ => pure ()
  return found

/-- The constants `cs` with the constructor `old` called `new`. -/
def renamed (old new : Name) (cs : Array ConstantInfo) : Array ConstantInfo := cs.map fun c =>
  let name n := if n == old then new else n
  let expr (e : Expr) := e.replace fun | .const n us => if n == old then some (.const new us) else none | _ => none
  let val (v : ConstantVal) : ConstantVal := { v with name := name v.name, type := expr v.type }
  match c with
  | .axiomInfo v => .axiomInfo { v with toConstantVal := val v.toConstantVal }
  | .defnInfo v => .defnInfo { v with toConstantVal := val v.toConstantVal, value := expr v.value }
  | .thmInfo v => .thmInfo { v with toConstantVal := val v.toConstantVal, value := expr v.value }
  | .opaqueInfo v => .opaqueInfo { v with toConstantVal := val v.toConstantVal, value := expr v.value }
  | .quotInfo v => .quotInfo { v with toConstantVal := val v.toConstantVal }
  | .inductInfo v => .inductInfo { v with toConstantVal := val v.toConstantVal, ctors := v.ctors.map name }
  | .ctorInfo v => .ctorInfo { v with toConstantVal := val v.toConstantVal }
  | .recInfo v => .recInfo { v with toConstantVal := val v.toConstantVal, rules := v.rules.map fun r => { r with ctor := name r.ctor, rhs := expr r.rhs } }

def main (args : List String) : IO Unit := do
  let claim :: out :: roots := args | throw <| .userError "checker.lean CLAIM OUT IMPORTS..."
  let claim ← IO.FS.readFile claim
  let write := write out
  let env ← importModules #[{ module := `Init }, { module := `VLean.Core }, { module := `Truth }, { module := `Block }] {}
  let get (n : Name) : IO ConstantInfo := match env.find? n with
    | some c => pure c
    | none => throw <| .userError s!"no {n}"
  let theoremOf (name : Name) (type value : Expr) : ConstantInfo := .thmInfo { name, levelParams := [], type, value, all := [name] }
  -- A certificate as `VLean.certificate` makes it, for the claim's axioms.
  let certificate (type : Expr) : IO Expr := do
    let sound := mkApp4 (mkConst `VLean.sound) (mkStrLit "double_even") (mkStrLit claim) type (mkConst ``True.intro)
    #[``propext, ``Quot.sound].foldrM (init := sound) fun a body => do
      let levels := (← get a).levelParams.map fun _ => Level.one
      return .letE a ((← get a).instantiateTypeLevelParams levels) (mkConst a levels) body false
  let truth ← get `truth
  let some proof := truth.value? (allowOpaque := true) | throw <| .userError "truth has no proof"
  let even := theoremOf `double_even truth.type
  let certified := even (← certificate truth.type)
  -- One theorem: by the claim, by two proofs of its own, by itself, and by a lemma that the module does not import.
  write `Cert #[`Def, `VLean.Core] #[certified]
  write `Valid #[`Def] #[even proof]
  write `UseBoth #[`Cert, `Valid] #[theoremOf `used truth.type (mkConst `double_even)]
  write `UseCert #[`Cert] #[theoremOf `used truth.type (mkConst `double_even)]
  write `Again #[`Def] #[even <| mkApp2 (mkConst ``id [.zero]) truth.type proof]
  write `Itself #[`Def] #[even <| mkConst `double_even]
  write `Lemma #[`Def] #[theoremOf `lemma truth.type proof]
  write `Using #[`Def] #[even <| mkConst `lemma]
  -- Again, over an import that has it.
  write `CertOver #[`Valid, `VLean.Core] #[certified]
  write `ValidOver #[`Cert] #[even proof]
  -- By a lemma of an import, which rests on the claim or on another proof.
  write `OfCert #[`Cert] #[theoremOf `lemma truth.type (mkConst `double_even)]
  write `ByLemma #[`OfCert] #[even <| mkConst `lemma]
  write `OfValid #[`Valid] #[theoremOf `lemma truth.type (mkConst `double_even)]
  write `ByOther #[`OfValid] #[even <| mkConst `lemma]
  -- A statement with an axiom in it that another module proves.
  let true := mkConst ``True
  let u := mkConst `U
  write `Forbidden #[] #[.axiomInfo { name := `U, levelParams := [], type := true, isUnsafe := false }]
  write `Proves #[] #[theoremOf `U true (mkConst ``True.intro)]
  let stated := mkApp3 (mkConst ``Eq [.zero]) true u u
  write `Stated #[`Forbidden, `VLean.Core] #[theoremOf `stated stated (← certificate stated)]
  write `UseStated #[`Stated] #[theoremOf `used_stated stated (mkConst `stated)]
  write `StatedOverBoth #[`Forbidden, `Proves, `VLean.Core] #[theoremOf `stated stated (← certificate stated)]
  -- A statement over an inductive type that two modules have between them.
  let block := mkConst `Block
  let same := .forallE `x block (mkApp3 (mkConst ``Eq [.one]) block (.bvar 0) (.bvar 0)) .default
  write `BlockType #[] #[← get `Block]
  write `BlockRest #[`BlockType] #[← get `Block.mk, ← get `Block.rec]
  write `OverBlock #[`BlockRest, `VLean.Core] #[theoremOf `over same (← certificate same)]
  -- Everything in one module, which imports nothing, and that with one constant changed or left out. By the claim, by a proof
  -- of its own, and with a statement about a nested inductive type, which the claim does not prove.
  let axiomOf (name : Name) (type : Expr) (isUnsafe : Bool) : ConstantInfo := .axiomInfo { name, levelParams := [], type, isUnsafe }
  let without (n : Name) (cs : Array ConstantInfo) := cs.filter (·.name != n)
  let changed (n : Name) (f : ConstantInfo → ConstantInfo) (cs : Array ConstantInfo) := cs.map fun c => if c.name == n then f c else c
  let otherType : ConstantInfo → ConstantInfo
    | .recInfo r => .recInfo { r with type := true }
    | c => c
  for (name, c) in [(`Flat, certified), (`Plain, even proof)] do
    let all := closure env c
    writeAlone out name #[] all
    writeAlone out (name.appendAfter "UnsafeRec") #[] <| changed ``Nat.rec (fun _ => axiomOf ``Nat.rec (mkConst ``True) (isUnsafe := Bool.true)) all
    writeAlone out (name.appendAfter "NoInd") #[] <| without ``Quot.ind all
    writeAlone out (name.appendAfter "OtherRec") #[] <| changed ``Nat.rec otherType all
    writeAlone out (name.appendAfter "UnsafeMk") #[] <| changed ``Quot.mk (fun _ => axiomOf ``Quot.mk (mkConst ``True) (isUnsafe := Bool.true)) all
    writeAlone out (name.appendAfter "NoMk") #[] <| without ``Quot.mk all
    writeAlone out (name.appendAfter "NoLift") #[] <| without ``Quot.lift all
    writeAlone out (name.appendAfter "TwoRec") #[] <| all.push (← get ``True.rec)
    writeAlone out (name.appendAfter "TwoInd") #[] <| all.push (← get ``Quot.ind)
  -- Constructors of lists that are axioms of their own, which the kernel takes for the literals of strings, and a definition that
  -- it looks up and nothing here uses.
  let flat := closure env certified
  let own (n : Name) (cs : Array ConstantInfo) : IO (ConstantInfo × Array ConstantInfo) := do
    let c ← get n
    return (.axiomInfo { name := n, levelParams := c.levelParams, type := c.type, isUnsafe := Bool.false }, renamed n (n.appendAfter "Test") cs)
  let (nil, rest) ← own ``List.nil flat
  writeAlone out `FlatOwnNil #[] (#[nil] ++ rest)
  writeAlone out `FlatOwnNilTwice #[] (#[nil, nil] ++ rest)
  writeAlone out `SupportNilTwice #[] (#[nil, nil] ++ without `double_even rest)
  writeAlone out `OverSupport #[`SupportNilTwice] #[certified]
  -- `List.nil` as a definition that rests on what the module has as an axiom and as a theorem.
  let defined := .defnInfo {
    name := ``List.nil, levelParams := nil.levelParams, type := nil.type, hints := .abbrev, safety := .safe, all := [``List.nil]
    value := .letE `w true (mkConst `ReviewU) (mkConst (``List.nil |>.appendAfter "Test") (nil.levelParams.map .param)) Bool.false }
  let (assumed, proved) := (axiomOf `ReviewU true (isUnsafe := Bool.false), theoremOf `ReviewU true (mkConst ``True.intro))
  writeAlone out `FlatNilByTheorem #[] (#[proved, defined] ++ rest)
  writeAlone out `FlatNilByAxiomFirst #[] (#[assumed, proved, defined] ++ rest)
  writeAlone out `FlatNilByTheoremFirst #[] (#[proved, assumed, defined] ++ rest)
  let (cons, rest) ← own ``List.cons flat
  writeAlone out `FlatOwnConsTwice #[] (#[cons, cons] ++ rest)
  let eager ← get ``eagerReduce
  writeAlone out `FlatTwoEager #[] (flat ++ #[eager, eager])
  let nest := mkConst `Nest
  let same := .forallE `x nest (mkApp3 (mkConst ``Eq [.one]) nest (.bvar 0) (.bvar 0)) .default
  let all := closure env <| theoremOf `nested same (← certificate same)
  writeAlone out `Nested #[] all
  writeAlone out `NestedNoRec #[] <| without `Nest.rec_1 all
  -- A second declaration of a recursor.
  write `SecondRec #[] #[axiomOf ``Nat.rec true (isUnsafe := Bool.false)]
  write `BesideRec #[`Def, `VLean.Core, `SecondRec] #[certified]
  for k in [0:16] do
    write (.mkSimple s!"Pad{k}") #[`Def] #[theoremOf (.mkSimple s!"pad{k}") truth.type proof]
  for imports in roots, k in [0:roots.length] do
    write (.mkSimple s!"Root{k}") ((imports.splitOn " ").toArray.map String.toName) #[]
