module

public import SessionTheory.Heads

@[expose] public section

/-!
# Trees with typed declaration heads

A closed tree whose constants and projection owners are declaration heads of a type supplied by the
instance, its structural operations, and the comparison of two such trees up to the evaluation of their
universe trees over ordered parameter names.
-/

namespace Leap.SessionTheory

open Metalean Leap.EndStatement

set_option autoImplicit false

/-- A closed tree with declaration heads of type `Hd`. -/
inductive DExpr (Hd : Type) where
  | bound (idx : Nat)
  | sort (u : RawUniv)
  | const (hd : Hd) (us : List RawUniv)
  | app (f a : DExpr Hd)
  | lam (ty body : DExpr Hd)
  | pi (ty body : DExpr Hd)
  | letE (ty val body : DExpr Hd)
  | proj (owner : Hd) (idx : Nat) (struct : DExpr Hd)
  | natLit (n : Nat)
  | strLit (s : String)
  | byteArrayLit (bytes : List UInt8)
deriving DecidableEq

namespace DExpr

variable {Hd : Type}

/-- The head and arguments of an application spine. -/
def spine : DExpr Hd → DExpr Hd × List (DExpr Hd)
  | .app f a => let (h, xs) := spine f; (h, xs ++ [a])
  | e => (e, List.nil)

/-- Lift the loose bound indices at or above `cutoff` by `amount`. -/
def lift (amount cutoff : Nat) : DExpr Hd → DExpr Hd
  | .bound i => .bound (if i < cutoff then i else i + amount)
  | .sort u => .sort u
  | .const hd us => .const hd us
  | .app f a => .app (lift amount cutoff f) (lift amount cutoff a)
  | .lam t b => .lam (lift amount cutoff t) (lift amount (cutoff + 1) b)
  | .pi t b => .pi (lift amount cutoff t) (lift amount (cutoff + 1) b)
  | .letE t v b => .letE (lift amount cutoff t) (lift amount cutoff v) (lift amount (cutoff + 1) b)
  | .proj o i s => .proj o i (lift amount cutoff s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .byteArrayLit s => .byteArrayLit s

/-- Substitute `v` for the loose bound variable `d`. -/
def instAt (v : DExpr Hd) : Nat → DExpr Hd → DExpr Hd
  | d, .bound i => if i < d then .bound i else if i = d then lift d 0 v else .bound (i - 1)
  | _, .sort u => .sort u
  | _, .const hd us => .const hd us
  | d, .app f a => .app (instAt v d f) (instAt v d a)
  | d, .lam t b => .lam (instAt v d t) (instAt v (d + 1) b)
  | d, .pi t b => .pi (instAt v d t) (instAt v (d + 1) b)
  | d, .letE t w b => .letE (instAt v d t) (instAt v d w) (instAt v (d + 1) b)
  | d, .proj o i s => .proj o i (instAt v d s)
  | _, .natLit n => .natLit n
  | _, .strLit s => .strLit s
  | _, .byteArrayLit s => .byteArrayLit s

/-- Substitute the universe levels `us` for the parameters `ps`. -/
def instLevels (ps : List Lean.Name) (us : List RawUniv) : DExpr Hd → DExpr Hd
  | .bound i => .bound i
  | .sort u => .sort (rawUnivSubst ps us u)
  | .const hd ls => .const hd (ls.map (rawUnivSubst ps us))
  | .app f a => .app (instLevels ps us f) (instLevels ps us a)
  | .lam t b => .lam (instLevels ps us t) (instLevels ps us b)
  | .pi t b => .pi (instLevels ps us t) (instLevels ps us b)
  | .letE t v b => .letE (instLevels ps us t) (instLevels ps us v) (instLevels ps us b)
  | .proj o i s => .proj o i (instLevels ps us s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .byteArrayLit s => .byteArrayLit s

/-- Some loose bound variable refers to a context position satisfying `S` (position 0 is the
innermost enclosing binder). -/
def refs (S : Nat → Bool) : Nat → DExpr Hd → Bool
  | d, .bound i => decide (d ≤ i) && S (i - d)
  | d, .app f a => refs S d f || refs S d a
  | d, .lam t b | d, .pi t b => refs S d t || refs S (d + 1) b
  | d, .letE t v b => refs S d t || refs S d v || refs S (d + 1) b
  | d, .proj _ _ s => refs S d s
  | _, _ => false

/-- The literal Π domains of the first `n` binders, each in the context of the earlier ones. -/
def piDomains : Nat → DExpr Hd → Option (List (DExpr Hd))
  | 0, _ => some List.nil
  | n + 1, .pi A B => (piDomains n B).map (A :: ·)
  | _ + 1, _ => none

/-- Apply a map to every constant head and projection owner. -/
def mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) : DExpr Hd₁ → DExpr Hd₂
  | .bound i => .bound i
  | .sort u => .sort u
  | .const hd us => .const (f hd) us
  | .app fn a => .app (mapHead f fn) (mapHead f a)
  | .lam t b => .lam (mapHead f t) (mapHead f b)
  | .pi t b => .pi (mapHead f t) (mapHead f b)
  | .letE t v b => .letE (mapHead f t) (mapHead f v) (mapHead f b)
  | .proj o i s => .proj (f o) i (mapHead f s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .byteArrayLit s => .byteArrayLit s

end DExpr

/-- Two universe trees decode over the parameters `ps` to levels with equal evaluations. -/
def UnivAtLevels (ps : List Lean.Name) (u u' : RawUniv) : Prop :=
  ∃ l, rawUnivToLevel ps u = some l ∧ rawUnivToLevel ps u' = some l

/-- Two decoded trees agree structurally, with universe trees compared by `UnivAtLevels`. -/
inductive DExprAtLevels {Hd : Type} (ps : List Lean.Name) : DExpr Hd → DExpr Hd → Prop where
  | bound {i} : DExprAtLevels ps (.bound i) (.bound i)
  | sort {u u'} : UnivAtLevels ps u u' → DExprAtLevels ps (.sort u) (.sort u')
  | const {hd us us'} : List.Forall₂ (UnivAtLevels ps) us us' → DExprAtLevels ps (.const hd us) (.const hd us')
  | app {f a f' a'} : DExprAtLevels ps f f' → DExprAtLevels ps a a' → DExprAtLevels ps (.app f a) (.app f' a')
  | lam {t b t' b'} : DExprAtLevels ps t t' → DExprAtLevels ps b b' → DExprAtLevels ps (.lam t b) (.lam t' b')
  | pi {t b t' b'} : DExprAtLevels ps t t' → DExprAtLevels ps b b' → DExprAtLevels ps (.pi t b) (.pi t' b')
  | letE {t v b t' v' b'} : DExprAtLevels ps t t' → DExprAtLevels ps v v' → DExprAtLevels ps b b' →
      DExprAtLevels ps (.letE t v b) (.letE t' v' b')
  | proj {o i s s'} : DExprAtLevels ps s s' → DExprAtLevels ps (.proj o i s) (.proj o i s')
  | natLit {n} : DExprAtLevels ps (.natLit n) (.natLit n)
  | strLit {s} : DExprAtLevels ps (.strLit s) (.strLit s)
  | byteArrayLit {s} : DExprAtLevels ps (.byteArrayLit s) (.byteArrayLit s)

/-- The decoding succeeds and agrees with `ys` in length and pointwise up to universe evaluation
over `ps`. -/
def TreesAtLevelsEq {Hd : Type} (ps : List Lean.Name) (xs : Option (List (DExpr Hd))) (ys : List (DExpr Hd)) :
    Prop :=
  ∃ zs, xs = some zs ∧ List.Forall₂ (DExprAtLevels ps) zs ys

/-- The expected IH domain and index trees of every selected field, by expanded member, constructor
and induction hypothesis, with the number of selected fields of each constructor and the member each
one targets. -/
structure SourcePresentation (Hd : Type) where
  domains : Nat → Nat → Nat → List (DExpr Hd)
  indices : Nat → Nat → Nat → List (DExpr Hd)
  nIhs : Nat → Nat → Nat
  targets : Nat → Nat → Nat → Nat

end Leap.SessionTheory
