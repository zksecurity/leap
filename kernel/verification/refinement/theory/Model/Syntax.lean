module

public import Lean.Data.Name

/-!
# Model syntax, state, freshness, and identical redeclaration

Abstract trees (`ULevel`, `Term`), installed rows (`Row`, `Kind`), submitted declarations (`Decl`),
model state (`Entry`, `K`), freshness (`FreshName`), and identical redeclaration (`Identical`).
-/

@[expose] public section

namespace Model

abbrev Name := Lean.Name

inductive ULevel where
  | zero
  | succ (l : ULevel)
  | max (a b : ULevel)
  | imax (a b : ULevel)
  | param (n : Name)
  deriving DecidableEq, Repr

/-- The kernel's `expr_ast::Node` as a tree. `free` occurs only in a query. -/
inductive Term where
  | bound (i : Nat)
  | free (i : Nat)
  | sort (l : ULevel)
  | const (n : Name) (us : List ULevel)
  | app (f a : Term)
  | lam (dom body : Term)
  | pi (dom body : Term)
  | letE (ty val body : Term)
  | proj (owner : Name) (idx : Nat) (subject : Term)
  | natLit (k : Nat)
  | strLit (s : String)
  | byteArrayLit (bytes : List UInt8)
  deriving DecidableEq, Repr

inductive Hints where
  | opaque
  | abbrev
  | regular (height : Nat)
  deriving DecidableEq, Repr

structure Rule where
  ctor : Name
  nfields : Nat
  rhs : Term
  deriving DecidableEq, Repr

inductive QuotKind where
  | type
  | ctor
  | lift
  | ind
  deriving DecidableEq, Repr

/-- What a row of each kind holds: the kernel's `env::Kind`. -/
inductive Kind where
  | axiom
  | definition (value : Term) (hints : Hints)
  | opaque
  | former (params indices : Nat) (ctors : List Name) (recursive : Bool) (nested : Nat)
      (all : List Name) (result index : ULevel)
      (isImpredicative isK hasProjections hasEta hasLargeElim : Bool)
  | ctor (induct : Name) (params fields : Nat)
  | recursor (params indices motives minors : Nat) (rules : List Rule) (k : Bool) (induct : Name)
  | quotient (q : QuotKind) (family eqName : Name)
  deriving DecidableEq, Repr

/-- One installed row: the kernel's `env::Decl` without its identity field. -/
structure Row where
  name : Name
  params : List Name
  type : Term
  kind : Kind
  unsafeFlag : Bool
  partialFlag : Bool
  deriving DecidableEq, Repr

/-- A declaration as the caller submits it: `declaration::Declaration`. -/
structure Signature where
  name : Name
  params : List Name
  type : Term
  deriving DecidableEq, Repr

inductive Safety where
  | safe
  | «unsafe»
  | «partial»
  deriving DecidableEq, Repr

structure CtorDecl where
  sig : Signature
  fields : Nat
  unsafeFlag : Bool
  deriving DecidableEq, Repr

structure IndDecl where
  sig : Signature
  indices : Nat
  ctors : List CtorDecl
  unsafeFlag : Bool
  isImpredicative : Bool
  isK : Bool
  hasProjections : Bool
  hasEta : Bool
  hasLargeElim : Bool
  deriving DecidableEq, Repr

structure MutualDef where
  sig : Signature
  value : Term
  hints : Hints
  deriving DecidableEq, Repr

inductive Decl where
  | axiom (sig : Signature) (unsafeFlag : Bool)
  | definition (sig : Signature) (value : Term) (hints : Hints) (safety : Safety)
  | theorem (sig : Signature) (value : Term)
  | opaque (sig : Signature) (value : Term) (unsafeFlag : Bool)
  | inductive (params : Nat) (types : List IndDecl)
  | quotient (sig : Signature) (kind : QuotKind)
  | mutualDefs (defs : List MutualDef) (safety : Safety)
  deriving DecidableEq, Repr

/-! ### State -/

/-- One accepted declaration, the rows it installed, whether its checks are established, and the
spelled names its check resolved. -/
structure Entry where
  decl : Decl
  rows : List Row
  checked : Bool
  spelled : List Name
  deriving DecidableEq, Repr

structure K where
  entries : List Entry
  marks : List Nat
  failed : Bool
  deriving DecidableEq, Repr

def K.init : K := ⟨[], [], false⟩

/-- The rows that belong to the logical environment: the safe ones. A flagged row is installed and
seen by duplicate tests and by flagged declarations, and denotes nothing. -/
def logical (es : List Entry) : List Row :=
  (es.flatMap (·.rows)).filter (fun r => !r.unsafeFlag && !r.partialFlag)

def checkedPrefix (es : List Entry) : List Entry :=
  es.takeWhile (·.checked)

def allRows (es : List Entry) : List Row :=
  es.flatMap (·.rows)

def K.flushed (k : K) : K :=
  { k with entries := k.entries.map (fun e => { e with checked := true }) }

/-- Immediate declarations are checked and installed synchronously on `declare`; safe ordinary
constants are deferred to `flush`. -/
def Immediate : Decl → Prop
  | .axiom _ false => False
  | .definition _ _ _ .safe => False
  | .theorem _ _ => False
  | .opaque _ _ false => False
  | _ => True

/-! ### Freshness and identical redeclaration -/

/-- `n` is a generated recursor name (`T.rec` or `T₀.rec_k` for `1 ≤ k ≤ nested`) of an installed
inductive row. -/
def IsGeneratedRecName (rows : List Row) (n : Name) : Prop :=
  ∃ r ∈ rows, ∃ np ni ctors rec nst all res idx imp isK hasProj hasEta large,
    r.kind = .former np ni ctors rec nst all res idx imp isK hasProj hasEta large ∧
    (n = .str r.name "rec" ∨
      (all.head? = some r.name ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ nst ∧ n = .str r.name s!"rec_{k}"))

def FreshName (before : List Entry) (n : Name) : Prop :=
  n ≠ .anonymous ∧
  n ∉ (allRows before).map (·.name) ∧
  ¬ IsGeneratedRecName (allRows before) n

theorem FreshName.not_mem_logical {before : List Entry} {n : Name} (h : FreshName before n) :
    n ∉ (logical before).map (·.name) := by
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨r, hr, rfl⟩ := hmem
  have hrAll : r ∈ allRows before := (List.mem_filter.mp hr).1
  exact h.2.1 (List.mem_map_of_mem hrAll)

def SigEq (s : Signature) (r : Row) : Prop :=
  s.name = r.name ∧ s.params = r.params ∧ s.type = r.type

def declName : Decl → Option Name
  | .axiom sig _ => some sig.name
  | .definition sig _ _ _ => some sig.name
  | .theorem sig _ => some sig.name
  | .opaque sig _ _ => some sig.name
  | .quotient sig _ => some sig.name
  | .inductive _ _ => none
  | .mutualDefs _ _ => none

def findRow (before : List Entry) (n : Name) : Option Row :=
  (allRows before).find? (·.name == n)

def SingleIdentical (before : List Entry) (d : Decl) (r : Row) : Prop :=
  match d with
  | .axiom sig u =>
      SigEq sig r ∧ r.kind = .axiom ∧ r.unsafeFlag = u ∧ r.partialFlag = false
  | .definition sig v h s =>
      SigEq sig r ∧ r.kind = .definition v h ∧
      r.unsafeFlag = (s == .«unsafe») ∧ r.partialFlag = (s == .«partial»)
  | .theorem sig _ =>
      SigEq sig r ∧ r.kind = .opaque ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
      ∃ e ∈ before, ∃ v', e.decl = .theorem sig v'
  | .opaque sig v u =>
      SigEq sig r ∧ r.kind = .opaque ∧ r.unsafeFlag = u ∧ r.partialFlag = false ∧
      ∃ e ∈ before, e.decl = .opaque sig v u
  | .quotient sig qk =>
      SigEq sig r ∧ (∃ fam eqName, r.kind = .quotient qk fam eqName) ∧
      r.unsafeFlag = false ∧ r.partialFlag = false
  | _ => False

def Identical (before : List Entry) : Decl → Prop
  | .mutualDefs defs s =>
      defs ≠ [] ∧ (defs.map (·.sig.name)).Nodup ∧
      ∀ m ∈ defs, ∃ r, findRow before m.sig.name = some r ∧
        SingleIdentical before (.definition m.sig m.value m.hints s) r
  | .inductive np types =>
      let names := types.map (·.sig.name)
      let allSubmitted := types.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)
      allSubmitted ≠ [] ∧ allSubmitted.Nodup ∧
      ∀ i ∈ types, ∃ r, findRow before i.sig.name = some r ∧
        SigEq i.sig r ∧ r.partialFlag = false ∧ r.unsafeFlag = i.unsafeFlag ∧
        (∃ rec nst res idx,
          r.kind = .former np i.indices (i.ctors.map (·.sig.name)) rec nst names res idx
            i.isImpredicative i.isK i.hasProjections i.hasEta i.hasLargeElim) ∧
        ∀ c ∈ i.ctors, ∃ rc, findRow before c.sig.name = some rc ∧
          SigEq c.sig rc ∧ rc.partialFlag = false ∧ rc.unsafeFlag = c.unsafeFlag ∧
          rc.kind = .ctor i.sig.name np c.fields
  | d =>
      ∃ n r, declName d = some n ∧ findRow before n = some r ∧ SingleIdentical before d r

theorem logical_append (es₁ es₂ : List Entry) :
    logical (es₁ ++ es₂) = logical es₁ ++ logical es₂ := by
  simp [logical, List.flatMap_append, List.filter_append]

theorem logical_nil : logical [] = [] := rfl

/-! ### Canonical `Eq` block prerequisite at an arbitrary name -/

/-- Expected type tree of a canonical `Eq`-shaped inductive former at `eqName`. -/
def expectedEqType (_eqName : Name) : List Name → Term
  | [u] => .pi (.sort (.param u)) (.pi (.bound 0) (.pi (.bound 1) (.sort .zero)))
  | _ => .sort .zero

/-- Expected type tree of a canonical `Eq.refl`-shaped constructor for `eqName`. -/
def expectedEqReflType (eqName : Name) : List Name → Term
  | [u] =>
      .pi (.sort (.param u))
        (.pi (.bound 0)
          (.app (.app (.app (.const eqName [.param u]) (.bound 1)) (.bound 0)) (.bound 0)))
  | _ => .sort .zero

/-- Canonical `Eq` block prerequisite at name `eqName`. -/
def HasCanonicalEqAt (eqName : Name) (rows : List Row) : Prop :=
  ∃ rEq rRefl, rEq ∈ rows ∧ rRefl ∈ rows ∧
    rEq.name = eqName ∧ rEq.params.length = 1 ∧
    (∃ rec res idx imp isK hasProj hasEta large,
      rEq.kind = .former 2 1 [rRefl.name] rec 0 [eqName] res idx imp isK hasProj hasEta large) ∧
    rRefl.params.length = 1 ∧ rRefl.kind = .ctor eqName 2 0 ∧
    rEq.type = expectedEqType eqName rEq.params ∧
    rRefl.type = expectedEqReflType eqName rRefl.params

end Model
