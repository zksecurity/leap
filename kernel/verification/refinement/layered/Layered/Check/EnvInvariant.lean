import Layered.Nbe.Judgments
import SessionTheory.DiscoverRun
import Layered.Terms.MetaExact
import LeapRefinement.EndStatement.Calls

/-!
# Environment rows and reserved names

The environment invariant relates declaration and checking tables to the term arenas. The known-constant invariant relates each cached name to its resolution in the checking context.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Terms Layered.Nbe

namespace Layered.Check

/-- The physical record of a declaration. -/
def declInfo (d : env.Decl) : DeclInfo := ⟨d.params.val, d.ty, d.kind, d.unsafe_, d.«partial»⟩

/-- The class `View::class` reads off a `DeclMeta` class code (`nbe.rs:1000-1010`). -/
def codeClass (c : U8) : nbe.Class :=
  match c with
  | 1#uscalar => .Definition
  | 2#uscalar => .Recursor
  | 3#uscalar => .Constructor
  | 4#uscalar => .Inductive
  | 5#uscalar => .QuotLift
  | 6#uscalar => .QuotInd
  | 7#uscalar => .QuotMk
  | _ => .Opaque

def declSafe (d : env.Decl) : Prop := d.unsafe_ = false ∧ d.«partial» = false

def plainKind : env.Kind → Prop
  | .Axiom | .Opaque | .Definition _ _ => True
  | _ => False

/-- Transport keeps safe declarations exactly. For flagged declarations it preserves the type
and retains the kind and nonpartial flag of each nonplain, nonpartial source. -/
def RowKept (d d' : env.Decl) : Prop :=
  (declSafe d → d' = d) ∧
  (¬ declSafe d → ¬ declSafe d' ∧ d'.ty = d.ty ∧
    (¬ plainKind d.kind → d.«partial» = false → d'.kind = d.kind ∧ d'.«partial» = false))

theorem RowKept.refl (d : env.Decl) : RowKept d d :=
  ⟨fun _ => rfl, fun h => ⟨h, rfl, fun _ hp => ⟨rfl, hp⟩⟩⟩

def RowsKept (evs evt : env.Environment) : Prop :=
  ∀ m d, lookupDeclInMap evs.decls m = Result.ok (some d) →
    ∃ d', lookupDeclInMap evt.decls m = Result.ok (some d') ∧ RowKept d d'

theorem RowsKept.safe {evs evt : env.Environment} (h : RowsKept evs evt) {m : U32} {d : env.Decl}
    (hd : lookupDeclInMap evs.decls m = Result.ok (some d)) (hs : declSafe d) :
    lookupDeclInMap evt.decls m = Result.ok (some d) := by
  obtain ⟨d', hd', hk⟩ := h m d hd
  rwa [hk.1 hs] at hd'

/-- An eta-enabled inductive declaration as recognized by `View::nonrec_structure` in `nbe.rs` (`has_eta = true`). -/
def NonrecRow : Option env.Decl → Prop
  | some d => ∃ np ni ctors rec nst all res idx isImp isK hasProj hasLarge,
      d.kind = .Inductive np ni ctors rec nst all res idx isImp isK hasProj true hasLarge
  | none => False

/-- `rows` is the declaration map of `env`, and the checking tables agree with it. -/
structure EnvRows (ev : env.Environment) (rows : U32 → Option env.Decl) : Prop where
  map : ∀ n, lookupDeclInMap ev.decls n = Result.ok (rows n)
  names : ∀ n d, rows n = some d → d.name = n
  dense : ∀ c ds, ev.checking_cache = some c → c.dense_decls = some ds →
    ∀ n : U32, (ds.val[n.val]?).join = rows n
  metaAbsent : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ n : U32, ms.val[n.val]? = none → rows n = none
  metaClass : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ (n : U32) m, ms.val[n.val]? = some m → codeClass m.«class» = classOf ((rows n).map declInfo)
  metaNonrec : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 2#u8) != 0#u8) = true ↔ NonrecRow (rows n))
  metaPresent : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 1#u8) != 0#u8) = true ↔ (rows n).isSome)

/-- Term `e` of the store is closed: it reads a raw term with no free variable. -/
def TermClosed (t : term.Terms) (e : U32) : Prop :=
  ∃ raw, RawTermDenotes (termCell t.scope) e raw ∧ raw.freeBound = 0

/-- Term `e` of the store is value-closed: it reads a raw term with no free variable and no loose de Bruijn index. -/
def ValueClosed (t : term.Terms) (e : U32) : Prop :=
  ∃ raw, RawTermDenotes (termCell t.scope) e raw ∧ raw.freeBound = 0 ∧ raw.maxBound = 0

/-- A value-closed term is free-variable-closed. -/
theorem ValueClosed.toTermClosed {t : term.Terms} {e : U32} (h : ValueClosed t e) :
    TermClosed t e :=
  let ⟨raw, hr, hf, _⟩ := h
  ⟨raw, hr, hf⟩

/-- Value-closedness is preserved when existing term cells are retained. -/
theorem ValueClosed.mono {t t' : term.Terms} {e : U32} (h : ValueClosed t e)
    (grows : ∀ slot value, termCell t.scope slot = some value → termCell t'.scope slot = some value) :
    ValueClosed t' e :=
  let ⟨raw, hr, hf, hm⟩ := h
  ⟨raw, hr.mono grows, hf, hm⟩

/-- The reserved names whose rows `builtins::validate` requires to be safe and which native
results and numerals name (`builtins.rs:68-77`). -/
def reservedTexts : List Str :=
  [toStr "Nat", toStr "Nat.zero", toStr "Nat.succ", toStr "Bool.true", toStr "Bool.false"]

/-- The environment invariant. -/
structure EnvOK (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (rows : U32 → Option env.Decl) : Prop where
  table : EnvRows ev rows
  tyClosed : ∀ n d, rows n = some d → TermClosed t d.ty
  valueClosed : ∀ n d val hints, rows n = some d → d.kind = .Definition val hints → ValueClosed t val
  rhsClosed : ∀ n d np ni nm nmin rules k ind r, rows n = some d →
    d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val → TermClosed t r.rhs
  resLevel : ∀ n d np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge, rows n = some d →
    d.kind = .Inductive np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge →
    res.val < arenaLen t.u.levels
  ctorFields : ∀ n d parent cparams fields, rows n = some d →
    d.kind = .Constructor parent cparams fields → fields.val ≤ 2 ^ 32
  reservedSafe : ∀ n d text, rows n = some d → arenaCell ev.names n.val = some text → text ∈ reservedTexts →
    d.unsafe_ = false ∧ d.«partial» = false
  reservedNamed : ∀ text n, text ∈ reservedTexts → synthetic.resolve ev ctx text = Result.ok (some n) →
    arenaCell ev.names n.val = some text
  rowsNamed : ∀ n d, rows n = some d → n.val < arenaLen ev.names
  namesWF : ArenaWF ev.names
  declsFlat : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameMapFlat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  quotKind : ∀ n d q, rows n = some d → d.kind = .Quot q → ∃ x, StdModel.strOfString q = Result.ok x

/-- The number of resolutions stored in a synthetic checking context. -/
abbrev spellingSlotCount : Usize :=
  (fun {n : Usize} (_ : Array Str n) => n) synthetic.SPELLINGS

/-- Each known constant's slot with the name it resolves (`nbe::Known::resolved`). -/
def knownSlots (k : nbe.Known) : List (Option U32 × Str) :=
  [(k.nat, toStr "Nat"), (k.nat_zero, toStr "Nat.zero"), (k.nat_succ, toStr "Nat.succ"),
   (k.string, toStr "String"), (k.string_of_list, toStr "String.ofList"), (k.char_, toStr "Char"),
   (k.char_of_nat, toStr "Char.ofNat"), (k.list, toStr "List"), (k.list_nil, toStr "List.nil"),
   (k.list_cons, toStr "List.cons"), (k.bool_true, toStr "Bool.true"),
   (k.bool_false, toStr "Bool.false"), (k.array, toStr "Array"), (k.array_mk, toStr "Array.mk"),
   (k.byte_array, toStr "ByteArray"), (k.byte_array_mk, toStr "ByteArray.mk"),
   (k.uint8, toStr "UInt8"), (k.uint8_of_nat, toStr "UInt8.ofNat")]

/-- Every known constant is what its name resolves to. -/
def KnownOK (ev : env.Environment) (ctx : synthetic.Context) (known : nbe.Known) : Prop :=
  ∀ slot text, (slot, text) ∈ knownSlots known → synthetic.resolve ev ctx text = Result.ok slot

/-- Every index read of `a` answers the same in `b`. -/
def IndexExtends {α : Type} [Leap.EndStatement.ArenaRecord α] (a b : verified_arena.Arena α) : Prop :=
  ∀ i x, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record a i = Result.ok x →
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record b i = Result.ok x

theorem IndexExtends.refl {α : Type} [Leap.EndStatement.ArenaRecord α] (a : verified_arena.Arena α) : IndexExtends a a :=
  fun _ _ h => h

/-- The name-map lookup of a live context (`synthetic.rs:96-104`). -/
noncomputable def nameGet (ev : env.Environment) (q : Str) : Result (Option U32) :=
  storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
    Str.Insts.Leap_kernelStorageStableHash (core.borrow.BorrowArc Str)
    PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref ev.name_map) q

/-- The texts `synthetic::known` resolves (`synthetic.rs:107-113`). -/
def knownTexts : List String :=
  ["Nat", "Nat.zero", "Nat.succ", "String", "String.ofList", "Char", "Char.ofNat", "List", "List.nil",
    "List.cons", "Bool.true", "Bool.false", "eagerReduce", "And",
    "Array", "Array.mk", "ByteArray", "ByteArray.mk", "UInt8", "UInt8.ofNat"]

def knownOptions (k : nbe.Known) : List (Option U32) :=
  [k.nat, k.nat_zero, k.nat_succ, k.string, k.string_of_list, k.char_, k.char_of_nat,
   k.list, k.list_nil, k.list_cons, k.bool_true, k.bool_false, k.eager_reduce, k.and,
   k.array, k.array_mk, k.byte_array, k.byte_array_mk, k.uint8, k.uint8_of_nat]

def KnownResolutions (ev : env.Environment) (ctx : synthetic.Context) (k : nbe.Known) : Prop :=
  ∀ (i : Nat) text o, (knownTexts.map toStr)[i]? = some text → (knownOptions k)[i]? = some o →
    synthetic.resolve ev ctx text = Result.ok o

def HeadsKept (evs : env.Environment) (ctxs : synthetic.Context) (evt : env.Environment) (ctxt : synthetic.Context) : Prop :=
  ∀ text ∈ knownTexts.map toStr, ∀ m, synthetic.resolve evs ctxs text = Result.ok (some m) → synthetic.resolve evt ctxt text = Result.ok (some m)

def PartialShape (ev : env.Environment) : Prop :=
  ∀ n d, lookupDeclInMap ev.decls n = Result.ok (some d) → d.«partial» = true → plainKind d.kind

/-- The handles a node points to. -/
def nodeChildren : expr_ast.Node → List U32
  | .App a b => [a, b]
  | .Lam a b => [a, b]
  | .Pi a b => [a, b]
  | .Let a b c => [a, b, c]
  | .Proj _ _ a => [a]
  | _ => []

/-- The constants a node names directly. -/
def nodeConsts : expr_ast.Node → List U32
  | .Const n _ => [n]
  | .Proj n _ _ => [n]
  | _ => []

/-- The constant `n` is named at or below the node `u`. -/
inductive ConstReach (nodes : Nat → Option expr_ast.Node) : U32 → U32 → Prop
  | here {u n : U32} {x : expr_ast.Node} : nodes u.val = some x → n ∈ nodeConsts x → ConstReach nodes u n
  | child {u c n : U32} {x : expr_ast.Node} :
      nodes u.val = some x → c ∈ nodeChildren x → ConstReach nodes c n → ConstReach nodes u n

def natLitNames : List Lean.Name := [`Nat, `Nat.zero, `Nat.succ]
def strLitNames : List Lean.Name := Leap.SessionTheory.stringLiteralNames
def byteArrayLitNames : List Lean.Name := Leap.SessionTheory.byteArrayLiteralNames

def declRoots (d : env.Decl) : List U32 :=
  d.ty :: match d.kind with
    | .Definition v _ => [v]
    | .Recursor _ _ _ _ rules _ _ => rules.val.map (·.rhs)
    | _ => []

def declMeta (d : env.Decl) : List U32 :=
  match d.kind with
  | .Constructor ind _ _ => [ind]
  | .Recursor _ _ _ _ rules _ ind => ind :: rules.val.map (·.ctor)
  | .Inductive _ _ ctors _ _ all _ _ _ _ _ _ _ => ctors.val ++ all.val
  | _ => []

inductive NodeBelow (nodes : Nat → Option expr_ast.Node) (root : U32) : U32 → Prop
  | root : NodeBelow nodes root root
  | child {e x c} : NodeBelow nodes root e → nodes e.val = some x → c ∈ nodeChildren x → NodeBelow nodes root c

/-- The text of `nm`, its components joined by dots, maps to a declared slot that denotes `nm`. Stated for names whose components need no quoting, such as the literal support names, for which the joined text is the displayed text. -/
def Spelled (ev : env.Environment) (nm : Lean.Name) : Prop :=
  ∃ (n : U32) (d : env.Decl), nameGet ev (toStr (nm.toStringWithSep "." false)) = Result.ok (some n) ∧
    NameKeyDenotes (arenaCell ev.name_keys) n nm ∧ lookupDeclInMap ev.decls n = Result.ok (some d)

structure DeclsClosed (t : term.Terms) (ev : env.Environment) : Prop where
  partialShape : PartialShape ev
  consts : ∀ m d, lookupDeclInMap ev.decls m = Result.ok (some d) → ∀ root ∈ declRoots d, ∀ n,
    ConstReach (termCell t.scope) root n → ∃ d', lookupDeclInMap ev.decls n = Result.ok (some d')
  blockMeta : ∀ m d, lookupDeclInMap ev.decls m = Result.ok (some d) → ∀ n ∈ declMeta d,
    ∃ d', lookupDeclInMap ev.decls n = Result.ok (some d')
  nat : ∀ m d, lookupDeclInMap ev.decls m = Result.ok (some d) → ∀ root ∈ declRoots d, ∀ e k,
    NodeBelow (termCell t.scope) root e → termCell t.scope e.val = some (.Nat k) →
    ∀ nm ∈ natLitNames, Spelled ev nm
  str : ∀ m d, lookupDeclInMap ev.decls m = Result.ok (some d) → ∀ root ∈ declRoots d, ∀ e x,
    NodeBelow (termCell t.scope) root e → termCell t.scope e.val = some (.Str x) →
    ∀ nm ∈ strLitNames, Spelled ev nm
  byteArray : ∀ m d, lookupDeclInMap ev.decls m = Result.ok (some d) → ∀ root ∈ declRoots d, ∀ e x,
    NodeBelow (termCell t.scope) root e → termCell t.scope e.val = some (.ByteArray x) →
    ∀ nm ∈ byteArrayLitNames, Spelled ev nm

/-- The cached context is the earlier one or has a generation above the earlier counter, and the counter only
grows. -/
def ContextProgress (a b : parse.Input) : Prop :=
  b.generations.val ≤ a.generations.val ∧ (a.context = b.context ∨ b.generations.val < a.context.generation.val)

theorem ContextProgress.refl (a : parse.Input) : ContextProgress a a := ⟨le_refl _, .inl rfl⟩

theorem ContextProgress.of_eq {a b : parse.Input} (hc : a.context = b.context) (hg : a.generations = b.generations) :
    ContextProgress a b := ⟨by rw [hg], .inl hc⟩

theorem ContextProgress.trans {a b c : parse.Input} (h1 : ContextProgress a b) (h2 : ContextProgress b c) :
    ContextProgress a c := by
  obtain ⟨g1, c1⟩ := h1
  obtain ⟨g2, c2⟩ := h2
  refine ⟨le_trans g2 g1, ?_⟩
  rcases c1 with e1 | l1
  · rcases c2 with e2 | l2
    · exact .inl (e1.trans e2)
    · exact .inr (by rw [e1]; exact l2)
  · exact .inr (lt_of_le_of_lt g2 l1)

end Layered.Check
