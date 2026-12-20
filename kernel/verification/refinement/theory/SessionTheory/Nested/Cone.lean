module

public import SessionTheory.Nested.MemoQueue

/-!
# Declaration heads retained by erasure

The cone includes constant heads and projection owners. Literal support
is observed by the guard and is fixed separately by a session renaming.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested

variable {Hd : Type} {D : Hd → Prop}

def InCone (D : Hd → Prop) : DExpr Hd → Prop
  | .const h _ => D h
  | .app t b | .lam t b | .pi t b => InCone D t ∧ InCone D b
  | .letE t v b => InCone D t ∧ InCone D v ∧ InCone D b
  | .proj o _ s => D o ∧ InCone D s
  | _ => True

theorem Tree.erase_cone (t : Tree Hd) : InCone D t.erase ↔ t.Within D := by
  induction t <;> simp only [erase, InCone, Within, *, iff_self]

theorem Tree.Within.read {t : Tree Hd} (h : t.Within D) {x : Hd} (hx : t.Occurs (· = x)) :
    D x := by
  induction t <;> simp only [Within, Occurs] at h hx
  case const => subst x; exact h
  case app ih ih' | lam ih ih' | pi ih ih' => exact hx.elim (ih h.1) (ih' h.2)
  case letE ih ih' ih'' => exact hx.elim (ih h.1) (fun u => u.elim (ih' h.2.1) (ih'' h.2.2))
  case proj ih => exact ih h.2 hx
  case mdata ih => exact ih h hx

/-- Renaming on the erased side has no metadata or binder label to update. -/
def renameErased (f : Hd → Hd) : DExpr Hd → DExpr Hd
  | .bound i => .bound i
  | .sort u => .sort u
  | .const h us => .const (f h) us
  | .app t a => .app (renameErased f t) (renameErased f a)
  | .lam t b => .lam (renameErased f t) (renameErased f b)
  | .pi t b => .pi (renameErased f t) (renameErased f b)
  | .letE t v b => .letE (renameErased f t) (renameErased f v) (renameErased f b)
  | .proj o i s => .proj (f o) i (renameErased f s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

theorem Tree.erase_rename (f : Hd → Hd) (t : Tree Hd) :
    (t.rename f).erase = renameErased f t.erase := by
  induction t <;> simp only [rename, erase, renameErased, *]

theorem Tree.fixed_mentions {f : SessionHead → SessionHead} {a b : SessionHead → Prop}
    (nat : ∀ n ∈ natLiteralNames, f (.name n) = .name n)
    (str : ∀ n ∈ stringLiteralNames, f (.name n) = .name n)
    (test : ∀ x, b (f x) ↔ a x) (t : Tree SessionHead) :
    (t.rename f).erase.Mentions b sessionLitSupport ↔ t.erase.Mentions a sessionLitSupport := by
  have fixed (k : Bool) (x : SessionHead) (hx : sessionLitSupport k x) : f x = x := by
    cases k <;> obtain ⟨n, hn, rfl⟩ := hx
    · exact str n hn
    · exact nat n hn
  have all : t.Within (fun _ => True) := by induction t <;> simp [Within, *]
  apply rename_mentions all (fun x _ => test x)
  apply literal_test (f := f) _ (fun _ x _ => test x)
  intro k y
  constructor
  · exact fun h => ⟨y, h, fixed k y h⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [fixed k x hx]

end Leap.SessionTheory.Nested
