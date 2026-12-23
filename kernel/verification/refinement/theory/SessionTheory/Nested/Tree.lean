module

public import SessionTheory.DiscoverRun
public import SessionTheory.Nested.Metadata

/-!
# Annotated nested parameters

The identity of a copy uses the represented syntax of each abstracted parameter.
Erasure supplies the tree used for typing at the chosen registry position.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

inductive BinderInfo where
  | default | implicit | strictImplicit | instImplicit
deriving DecidableEq

inductive Tree (Hd : Type) where
  | bound (idx : Nat)
  | sort (u : RawUniv)
  | const (hd : Hd) (us : List RawUniv)
  | app (f a : Tree Hd)
  | lam (name : Lean.Name) (info : BinderInfo) (ty body : Tree Hd)
  | pi (name : Lean.Name) (info : BinderInfo) (ty body : Tree Hd)
  | letE (name : Lean.Name) (nondep : Bool) (ty val body : Tree Hd)
  | proj (owner : Hd) (idx : Nat) (struct : Tree Hd)
  | mdata (entries : List (Lean.Name × MetadataValue)) (child : Tree Hd)
  | natLit (n : Nat)
  | strLit (s : String)
  | byteArrayLit (bytes : List UInt8)
deriving DecidableEq

namespace Tree
variable {Hd : Type}

def erase : Tree Hd → DExpr Hd
  | .bound i => .bound i
  | .sort u => .sort u
  | .const h us => .const h us
  | .app f a => .app f.erase a.erase
  | .lam _ _ t b => .lam t.erase b.erase
  | .pi _ _ t b => .pi t.erase b.erase
  | .letE _ _ t v b => .letE t.erase v.erase b.erase
  | .proj o i s => .proj o i s.erase
  | .mdata _ e => e.erase
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .byteArrayLit s => .byteArrayLit s

def peelPis : Nat → Tree Hd → Option (Tree Hd)
  | 0, e => some e
  | k + 1, .pi _ _ _ b => peelPis k b
  | _ + 1, _ => none

theorem erase_peelPis {k : Nat} {e out : Tree Hd} (h : e.peelPis k = some out) :
    e.erase.peelPis k = some out.erase := by
  induction k generalizing e with
  | zero => simp [peelPis] at h; subst e; rfl
  | succ k ih =>
    cases e <;> simp only [peelPis, reduceCtorEq] at h
    exact ih h

def lift (amount cutoff : Nat) : Tree Hd → Tree Hd
  | .bound i => .bound (if i < cutoff then i else i + amount)
  | .sort u => .sort u
  | .const hd us => .const hd us
  | .app f a => .app (lift amount cutoff f) (lift amount cutoff a)
  | .lam label info t b => .lam label info (lift amount cutoff t) (lift amount (cutoff + 1) b)
  | .pi label info t b => .pi label info (lift amount cutoff t) (lift amount (cutoff + 1) b)
  | .letE label info t v b => .letE label info (lift amount cutoff t) (lift amount cutoff v) (lift amount (cutoff + 1) b)
  | .proj o i s => .proj o i (lift amount cutoff s)
  | .mdata md e => .mdata md (lift amount cutoff e)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .byteArrayLit s => .byteArrayLit s

def abstractParam (np ctorBinders innerBinders : Nat) : Tree Hd → Option (Tree Hd)
  | .bound idx =>
    if idx < innerBinders then some (.bound idx)
    else if idx < innerBinders + ctorBinders then none
    else if idx < innerBinders + ctorBinders + np then some (.bound (idx - ctorBinders))
    else none
  | .sort u => some (.sort u)
  | .const hd us => some (.const hd us)
  | .app f a => do
    let f' ← abstractParam np ctorBinders innerBinders f
    let a' ← abstractParam np ctorBinders innerBinders a
    some (.app f' a')
  | .lam label info t b => do
    let t' ← abstractParam np ctorBinders innerBinders t
    let b' ← abstractParam np ctorBinders (innerBinders + 1) b
    some (.lam label info t' b')
  | .pi label info t b => do
    let t' ← abstractParam np ctorBinders innerBinders t
    let b' ← abstractParam np ctorBinders (innerBinders + 1) b
    some (.pi label info t' b')
  | .letE label info t v b => do
    let t' ← abstractParam np ctorBinders innerBinders t
    let v' ← abstractParam np ctorBinders innerBinders v
    let b' ← abstractParam np ctorBinders (innerBinders + 1) b
    some (.letE label info t' v' b')
  | .proj o i s => do
    let s' ← abstractParam np ctorBinders innerBinders s
    some (.proj o i s')
  | .mdata md e => (abstractParam np ctorBinders innerBinders e).map (.mdata md ·)
  | .natLit n => some (.natLit n)
  | .strLit s => some (.strLit s)
  | .byteArrayLit s => some (.byteArrayLit s)

def copyLevels (ps : List Lean.Name) (ls : List RawUniv) : Tree Hd → Option (Tree Hd)
  | .bound i => some (.bound i)
  | .sort u => (univCopy ps ls u).map fun (u', _) => .sort u'
  | .const hd us => (us.mapM fun u => (univCopy ps ls u).map (·.1)).map (.const hd ·)
  | .app f a => do
    let f' ← copyLevels ps ls f
    let a' ← copyLevels ps ls a
    some (.app f' a')
  | .lam label info t b => do
    let t' ← copyLevels ps ls t
    let b' ← copyLevels ps ls b
    some (.lam label info t' b')
  | .pi label info t b => do
    let t' ← copyLevels ps ls t
    let b' ← copyLevels ps ls b
    some (.pi label info t' b')
  | .letE label info t v b => do
    let t' ← copyLevels ps ls t
    let v' ← copyLevels ps ls v
    let b' ← copyLevels ps ls b
    some (.letE label info t' v' b')
  | .proj o i s => (copyLevels ps ls s).map (.proj o i ·)
  | .mdata md e => (copyLevels ps ls e).map (.mdata md ·)
  | .natLit n => some (.natLit n)
  | .strLit s => some (.strLit s)
  | .byteArrayLit s => some (.byteArrayLit s)

def instTerms (ds : List (Tree Hd)) (depth : Nat) : Tree Hd → Tree Hd
  | .bound idx =>
    if h0 : idx < depth then .bound idx
    else if h : idx < depth + ds.length then lift depth 0 (ds[ds.length - 1 - (idx - depth)]'(by omega))
    else .bound idx
  | .sort u => .sort u
  | .const hd us => .const hd us
  | .app f a => .app (instTerms ds depth f) (instTerms ds depth a)
  | .lam label info t b => .lam label info (instTerms ds depth t) (instTerms ds (depth + 1) b)
  | .pi label info t b => .pi label info (instTerms ds depth t) (instTerms ds (depth + 1) b)
  | .letE label info t v b => .letE label info (instTerms ds depth t) (instTerms ds depth v) (instTerms ds (depth + 1) b)
  | .proj o i s => .proj o i (instTerms ds depth s)
  | .mdata md e => .mdata md (instTerms ds depth e)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .byteArrayLit s => .byteArrayLit s

theorem erase_lift (e : Tree Hd) (amount cutoff : Nat) :
    (e.lift amount cutoff).erase = e.erase.lift amount cutoff := by
  induction e generalizing cutoff <;> simp only [erase, lift, DExpr.lift, *]

theorem erase_instTerms (e : Tree Hd) (ds : List (Tree Hd)) (depth : Nat) :
    (e.instTerms ds depth).erase = e.erase.instTerms (ds.map erase) depth := by
  induction e generalizing depth <;> simp only [erase, instTerms, DExpr.instTerms, *]
  simp only [List.length_map]
  split
  · rfl
  split <;> simp only [erase, erase_lift, List.getElem_map]

theorem erase_abstractParam (e : Tree Hd) (np cb d : Nat) :
    (e.abstractParam np cb d).map erase = e.erase.abstractParam np cb d := by
  symm
  induction e generalizing d <;>
    simp only [erase, abstractParam, DExpr.abstractParam, Option.map_some, bind, *,
      Option.map_bind, Option.bind_map, Option.map_map, Function.comp_def]
  split_ifs <;> rfl

theorem erase_copyLevels (e : Tree Hd) (ps : List Lean.Name) (ls : List RawUniv) :
    (e.copyLevels ps ls).map erase = e.erase.copyLevels ps ls := by
  symm
  induction e <;> simp only [erase, copyLevels, DExpr.copyLevels, Option.map_some, bind, *,
      Option.map_bind, Option.bind_map, Option.map_map, Function.comp_def]

end Tree
end Leap.SessionTheory.Nested
