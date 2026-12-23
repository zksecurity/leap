module

public import LeapRefinement.Terms.Subst
public import Metalean.Syntax.Weakening

/-!
# Calculus Bridge: De Bruijn Index Lifting & Substitution vs Metalean `Expr`

Pin-independent and `EndStatement`-independent bridge connecting `RawTerm.{shift, substOne,
substBlock}` (Rust de Bruijn indices: `0` = innermost) to `Metalean.Expr.{wkN, inst, rename,
subst}` (Metalean de Bruijn levels: `0` = outermost, `n - 1` = innermost).

Combined with `Terms/Subst.lean`, this yields end-to-end soundness from `verified_scope_engine.
{shift, block, subst}` directly into Metalean's calculus operations.
-/

@[expose] public section

open Metalean

namespace Leap.Refinement.Terms

/-! ### Abstract leaf decoder into `Metalean.Expr ζ ℓ n` -/

/-- Interpret the rigid leaves of a raw term as closed expressions or levels. -/
structure LeafDecoder (ζ : Sigs) (ℓ : Nat) where
  decodeFree : Aeneas.Std.U32 → Option (Expr ζ ℓ 0)
  decodeSort : Aeneas.Std.U32 → Option (Level ℓ)
  decodeConst : Aeneas.Std.U32 → List Aeneas.Std.U32 → Option (Expr ζ ℓ 0)
  decodeNat : Nat → Option (Expr ζ ℓ 0)
  decodeStr : String → Option (Expr ζ ℓ 0)
  decodeBytes : List UInt8 → Option (Expr ζ ℓ 0)

/-- Decode a `RawTerm` at context depth `n` into a Metalean `Expr ζ ℓ n` (translating de Bruijn
index `i < n` to de Bruijn level `n - 1 - i`, and preserving `let` binders as `Expr.letE` to
match `Leap.EndStatement.ExprDenotes`). -/
def RawTerm.toExpr {ζ : Sigs} {ℓ : Nat} (D : LeafDecoder ζ ℓ) :
    (n : Nat) → RawTerm → Option (Expr ζ ℓ n)
  | n, .bound i =>
    if h : i < n then some (.var ⟨n - 1 - i, by omega⟩) else none
  | n, .free fv => (D.decodeFree fv).map (·.wkClosed (n := n))
  | _, .sort l => (D.decodeSort l).map .sort
  | n, .const nm us => (D.decodeConst nm us).map (·.wkClosed (n := n))
  | n, .app f a => do
    let ef ← f.toExpr D n
    let ea ← a.toExpr D n
    some (.app ef ea)
  | n, .lam t b => do
    let et ← t.toExpr D n
    let eb ← b.toExpr D (n + 1)
    some (.lam et eb)
  | n, .pi t b => do
    let et ← t.toExpr D n
    let eb ← b.toExpr D (n + 1)
    some (.forallE et eb)
  | n, .letE t v b => do
    let et ← t.toExpr D n
    let ev ← v.toExpr D n
    let eb ← b.toExpr D (n + 1)
    some (.letE et ev eb)
  | _, .proj _ _ _ => none
  | n, .natLit k => (D.decodeNat k).map (·.wkClosed (n := n))
  | n, .strLit s => (D.decodeStr s).map (·.wkClosed (n := n))
  | n, .byteArrayLit bs => (D.decodeBytes bs).map (·.wkClosed (n := n))

/-! ### Helper lemmas for closed weakening under renaming and substitution -/

theorem wkClosed_rename {ζ : Sigs} {ℓ m n : Nat} (e : Expr ζ ℓ 0) (ρ : Ren m n) :
    (e.wkClosed (n := m)).rename ρ = e.wkClosed (n := n) := by
  have hm : e.wkClosed (n := m) = e.rename Fin.elim0 := by
    clear ρ
    induction m with
    | zero =>
      simp only [Expr.wkClosed]
      conv_lhs => rw [← Expr.rename_id e]
      congr 1; funext v; exact Fin.elim0 v
    | succ m ih =>
      rw [Expr.wkClosed, ih, Expr.wk, Expr.wkFrom, Expr.rename_rename]
      congr 1; funext v; exact Fin.elim0 v
  have hn : e.wkClosed (n := n) = e.rename Fin.elim0 := by
    clear ρ hm
    induction n with
    | zero =>
      simp only [Expr.wkClosed]
      conv_lhs => rw [← Expr.rename_id e]
      congr 1; funext v; exact Fin.elim0 v
    | succ n ih =>
      rw [Expr.wkClosed, ih, Expr.wk, Expr.wkFrom, Expr.rename_rename]
      congr 1; funext v; exact Fin.elim0 v
  rw [hm, hn, Expr.rename_rename]
  congr 1; funext v; exact Fin.elim0 v

theorem wkClosed_subst {ζ : Sigs} {ℓ m n : Nat} (e : Expr ζ ℓ 0) (σ : Subst ζ ℓ m n) :
    (e.wkClosed (n := m)).subst σ = e.wkClosed (n := n) := by
  have hm : e.wkClosed (n := m) = e.subst Fin.elim0 := by
    clear σ
    induction m with
    | zero =>
      simp only [Expr.wkClosed]
      conv_lhs => rw [← Expr.subst_id e]
      congr 1; funext v; exact Fin.elim0 v
    | succ m ih =>
      rw [Expr.wkClosed, ih, Expr.wk, Expr.wkFrom_eq_subst, Expr.subst_subst]
      congr 1; funext v; exact Fin.elim0 v
  have hn : e.wkClosed (n := n) = e.subst Fin.elim0 := by
    clear σ hm
    induction n with
    | zero =>
      simp only [Expr.wkClosed]
      conv_lhs => rw [← Expr.subst_id e]
      congr 1; funext v; exact Fin.elim0 v
    | succ n ih =>
      rw [Expr.wkClosed, ih, Expr.wk, Expr.wkFrom_eq_subst, Expr.subst_subst]
      congr 1; funext v; exact Fin.elim0 v
  rw [hm, hn, Expr.subst_subst]
  congr 1; funext v; exact Fin.elim0 v

/-! ### Renaming corresponding to `RawTerm.shift` -/

/-- Metalean de Bruijn level renaming corresponding to Rust de Bruijn index lifting
`RawTerm.shift cutoff amount` in ambient context depth `n` (with `cutoff ≤ n`):
levels `< n - cutoff` stay fixed, while levels `≥ n - cutoff` shift up by `amount`. -/
def renShift (n m cutoff amount : Nat) (hm : m = n + amount) : Ren n m := fun v =>
  if v.val < n - cutoff then ⟨v.val, by omega⟩ else ⟨v.val + amount, by omega⟩

theorem renShift_zero (n amount : Nat) :
    renShift n (n + amount) 0 amount rfl = Ren.wkN amount := by
  funext v
  apply Fin.ext
  simp [renShift, Ren.wkN]

theorem renShift_lift {n m cutoff amount : Nat} (hm : m = n + amount) (hcut : cutoff ≤ n) :
    (renShift n m cutoff amount hm).lift =
      renShift (n + 1) (m + 1) (cutoff + 1) amount (by omega) := by
  funext v
  simp only [Ren.lift, renShift]
  by_cases hlt : v.val < n
  · simp only [hlt, ↓reduceDIte]
    have hsub : n + 1 - (cutoff + 1) = n - cutoff := by omega
    rw [hsub]
    by_cases hv : v.val < n - cutoff
    · simp [hv, Fin.castSucc]
    · simp [hv, Fin.castSucc]
  · have hlast : v.val = n := by omega
    have hnot : ¬ v.val < n + 1 - (cutoff + 1) := by omega
    simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte, Fin.last]
    apply Fin.ext; dsimp; omega

/-- Exact bridge for lifting (`RawTerm.shift`): shifting a `RawTerm` at `(cutoff, amount)`
corresponds directly to Metalean renaming `Expr.rename (renShift n m cutoff amount hm)`. -/
theorem toExpr_shift {ζ : Sigs} {ℓ : Nat} (D : LeafDecoder ζ ℓ)
    (t : RawTerm) :
    ∀ {n m cutoff amount : Nat} (hm : m = n + amount) {e : Expr ζ ℓ n},
      cutoff ≤ n →
      t.toExpr D n = some e →
      (t.shift cutoff amount).toExpr D m = some (e.rename (renShift n m cutoff amount hm)) := by
  induction t with
  | bound i =>
    intro n m cutoff amount hm e hcut h
    simp only [RawTerm.toExpr] at h
    split at h
    · next hi =>
      cases Option.some.inj h
      change (RawTerm.shift cutoff amount (RawTerm.bound i)).toExpr D m =
        some (Expr.var (renShift n m cutoff amount hm ⟨n - 1 - i, by omega⟩))
      simp only [RawTerm.shift, RawTerm.toExpr, renShift]
      by_cases hlt : i < cutoff
      · have hlt' : i < m := by omega
        have hnot : ¬ (n - 1 - i < n - cutoff) := by omega
        simp only [hlt, ↓reduceIte, hlt', ↓reduceDIte, hnot]
        congr 1; congr 1; apply Fin.ext; dsimp; omega
      · have hlt' : i + amount < m := by omega
        have hlt2 : n - 1 - i < n - cutoff := by omega
        simp only [hlt, ↓reduceIte, hlt', ↓reduceDIte, hlt2]
        congr 1; congr 1; apply Fin.ext; dsimp; omega
    · cases h
  | free fv =>
    intro n m cutoff amount hm e _ h
    simp only [RawTerm.toExpr, Option.map_eq_some_iff] at h
    obtain ⟨e0, he0, rfl⟩ := h
    simp only [RawTerm.shift, RawTerm.toExpr, he0, Option.map_some, wkClosed_rename]
  | sort l =>
    intro n m cutoff amount hm e _ h
    simp only [RawTerm.toExpr, Option.map_eq_some_iff] at h
    obtain ⟨lv, hlv, rfl⟩ := h
    simp only [RawTerm.shift, RawTerm.toExpr, hlv, Option.map_some]
    rfl
  | const nm us =>
    intro n m cutoff amount hm e _ h
    simp only [RawTerm.toExpr, Option.map_eq_some_iff] at h
    obtain ⟨e0, he0, rfl⟩ := h
    simp only [RawTerm.shift, RawTerm.toExpr, he0, Option.map_some, wkClosed_rename]
  | app f a ihf iha =>
    intro n m cutoff amount hm e hcut h
    simp only [RawTerm.toExpr, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ef, hef, ea, hea, rfl⟩ := h
    simp only [RawTerm.shift, RawTerm.toExpr, Bind.bind, ihf hm hcut hef, iha hm hcut hea, Option.bind_some]
    rfl
  | lam ty b iht ihb =>
    intro n m cutoff amount hm e hcut h
    simp only [RawTerm.toExpr, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨et, het, eb, heb, rfl⟩ := h
    have hb := ihb (n := n + 1) (m := m + 1) (cutoff := cutoff + 1) (amount := amount) (by omega) (by omega) heb
    simp only [RawTerm.shift, RawTerm.toExpr, Bind.bind, iht hm hcut het, Option.bind_some]
    rw [show (b.shift (cutoff + 1) amount).toExpr D (m + 1) =
        some (eb.rename (renShift n m cutoff amount hm).lift) by
      rw [renShift_lift hm hcut]; exact hb]
    rfl
  | pi ty b iht ihb =>
    intro n m cutoff amount hm e hcut h
    simp only [RawTerm.toExpr, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨et, het, eb, heb, rfl⟩ := h
    have hb := ihb (n := n + 1) (m := m + 1) (cutoff := cutoff + 1) (amount := amount) (by omega) (by omega) heb
    simp only [RawTerm.shift, RawTerm.toExpr, Bind.bind, iht hm hcut het, Option.bind_some]
    rw [show (b.shift (cutoff + 1) amount).toExpr D (m + 1) =
        some (eb.rename (renShift n m cutoff amount hm).lift) by
      rw [renShift_lift hm hcut]; exact hb]
    rfl
  | letE ty v b iht ihv ihb =>
    intro n m cutoff amount hm e hcut h
    simp only [RawTerm.toExpr, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨et, het, ev, hev, eb, heb, rfl⟩ := h
    have hb := ihb (n := n + 1) (m := m + 1) (cutoff := cutoff + 1) (amount := amount) (by omega) (by omega) heb
    simp only [RawTerm.shift, RawTerm.toExpr, Bind.bind, iht hm hcut het, ihv hm hcut hev, Option.bind_some]
    rw [show (b.shift (cutoff + 1) amount).toExpr D (m + 1) =
        some (eb.rename (renShift n m cutoff amount hm).lift) by
      rw [renShift_lift hm hcut]; exact hb]
    rfl
  | proj _ _ _ _ =>
    intro n m cutoff amount hm e _ h; cases h
  | natLit k =>
    intro n m cutoff amount hm e _ h
    simp only [RawTerm.toExpr, Option.map_eq_some_iff] at h
    obtain ⟨e0, he0, rfl⟩ := h
    simp only [RawTerm.shift, RawTerm.toExpr, he0, Option.map_some, wkClosed_rename]
  | strLit _ | byteArrayLit _ =>
    intro n m cutoff amount hm e _ h
    simp only [RawTerm.toExpr, Option.map_eq_some_iff] at h
    obtain ⟨e0, he0, rfl⟩ := h
    simp only [RawTerm.shift, RawTerm.toExpr, he0, Option.map_some, wkClosed_rename]

/-- Corollary: `RawTerm.shift 0 amount` corresponds directly to Metalean `Expr.wkN amount`. -/
theorem toExpr_shift_zero {ζ : Sigs} {ℓ : Nat} (D : LeafDecoder ζ ℓ)
    {t : RawTerm} {n amount : Nat} {e : Expr ζ ℓ n}
    (h : t.toExpr D n = some e) :
    (t.shift 0 amount).toExpr D (n + amount) = some (e.wkN amount) := by
  rw [Expr.wkN_eq_rename, ← renShift_zero]
  exact toExpr_shift D t rfl (Nat.zero_le n) h

/-! ### Substitution corresponding to `RawTerm.substOne` -/

/-- Evaluation of `(Subst.id.extend ev).liftN depth` at every variable `v : Var (n + 1 + depth)`. -/
theorem liftN_extend_id_apply {ζ : Sigs} {ℓ n : Nat} (ev : Expr ζ ℓ n) :
    ∀ (depth : Nat) (v : Var (n + 1 + depth)),
      ((Subst.id.extend ev).liftN depth) v =
        if hlt : v.val < n then .var ⟨v.val, by omega⟩
        else if heq : v.val = n then ev.wkN depth
        else .var ⟨v.val - 1, by omega⟩ := by
  intro depth
  induction depth with
  | zero =>
    intro v
    simp only [Subst.liftN, Expr.wkN]
    by_cases hlt : v.val < n
    · have hv : v = (⟨v.val, hlt⟩ : Var n).castSucc := by apply Fin.ext; rfl
      rw [hv, Subst.extend_castSucc]
      simp [Subst.id, hlt]
    · have heq : v.val = n := by omega
      have hv : v = Fin.last n := by apply Fin.ext; exact heq
      rw [hv, Subst.extend_last]
      simp
  | succ d ih =>
    intro v
    simp only [Subst.liftN, Subst.lift]
    by_cases hltLast : v.val < n + 1 + d
    · simp only [hltLast, ↓reduceDIte]
      rw [ih ⟨v.val, hltLast⟩]
      by_cases hlt : v.val < n
      · simp only [hlt, ↓reduceDIte, Expr.wk, Expr.wkFrom_var]
        have hlt2 : v.val < n + d := by omega
        simp [hlt2, Fin.castSucc]
      · by_cases heq : v.val = n
        · simp [heq, Expr.wkN]
        · simp only [hlt, heq, ↓reduceDIte, Expr.wk, Expr.wkFrom_var]
          have hlt2 : v.val - 1 < n + d := by omega
          simp [hlt2, Fin.castSucc]
    · have hvLast : v.val = n + 1 + d := by omega
      have h1 : ¬ v.val < n := by omega
      have h2 : ¬ v.val = n := by omega
      simp only [hltLast, ↓reduceDIte, h1, h2]
      congr 1; apply Fin.ext; simp [Fin.last]; omega

/-- Exact bridge for single substitution (`RawTerm.substOne`): substituting `val` at binder depth
`depth` corresponds directly to Metalean `Expr.subst ((Subst.id.extend ev).liftN depth)`. -/
theorem toExpr_substOne {ζ : Sigs} {ℓ : Nat} (D : LeafDecoder ζ ℓ)
    (t : RawTerm) :
    ∀ {n depth : Nat} {val : RawTerm} {e : Expr ζ ℓ (n + 1 + depth)} {ev : Expr ζ ℓ n},
      t.toExpr D (n + 1 + depth) = some e →
      val.toExpr D n = some ev →
      (t.substOne val depth).toExpr D (n + depth) =
        some (e.subst ((Subst.id.extend ev).liftN depth)) := by
  induction t with
  | bound i =>
    intro n depth val e ev ht hv
    simp only [RawTerm.toExpr] at ht
    split at ht
    · next hi =>
      cases Option.some.inj ht
      simp only [RawTerm.substOne, RawTerm.substBlock, Expr.subst_var, liftN_extend_id_apply]
      by_cases hlt : i < depth
      · have hlt' : i < n + depth := by omega
        have h1 : ¬ (n + 1 + depth - 1 - i < n) := by omega
        have h2 : ¬ (n + 1 + depth - 1 - i = n) := by omega
        simp only [hlt, ↓reduceIte, RawTerm.toExpr, hlt', ↓reduceDIte, h1, h2]
        congr 1; congr 1; apply Fin.ext; dsimp; omega
      · by_cases heq : i = depth
        · have hlt1 : i - depth < 1 := by omega
          have h1 : ¬ (n + 1 + depth - 1 - i < n) := by omega
          have h2 : n + 1 + depth - 1 - i = n := by omega
          simp only [hlt, ↓reduceIte, List.length_singleton, hlt1, ↓reduceDIte, h2]
          have h0 : 1 - 1 - (i - depth) = 0 := by omega
          simpa [h0] using toExpr_shift_zero D (amount := depth) hv
        · have hnot1 : ¬ (i - depth < 1) := by omega
          have hlt' : i - 1 < n + depth := by omega
          have h1 : n + 1 + depth - 1 - i < n := by omega
          simp only [hlt, ↓reduceIte, List.length_singleton, hnot1, ↓reduceDIte,
            RawTerm.toExpr, hlt', h1]
          congr 1; congr 1; apply Fin.ext; dsimp; omega
    · cases ht
  | free fv =>
    intro n depth val e ev ht _
    simp only [RawTerm.toExpr, Option.map_eq_some_iff] at ht
    obtain ⟨e0, he0, rfl⟩ := ht
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.toExpr, he0, Option.map_some, wkClosed_subst]
  | sort l =>
    intro n depth val e ev ht _
    simp only [RawTerm.toExpr, Option.map_eq_some_iff] at ht
    obtain ⟨lv, hlv, rfl⟩ := ht
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.toExpr, hlv, Option.map_some, Expr.subst_sort]
  | const nm us =>
    intro n depth val e ev ht _
    simp only [RawTerm.toExpr, Option.map_eq_some_iff] at ht
    obtain ⟨e0, he0, rfl⟩ := ht
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.toExpr, he0, Option.map_some, wkClosed_subst]
  | app f a ihf iha =>
    intro n depth val e ev ht hv
    simp only [RawTerm.toExpr, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at ht
    obtain ⟨ef, hef, ea, hea, rfl⟩ := ht
    have hf := ihf hef hv; unfold RawTerm.substOne at hf
    have ha := iha hea hv; unfold RawTerm.substOne at ha
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.toExpr, Bind.bind,
      hf, ha, Option.bind_some, Expr.subst_app]
  | lam ty b iht ihb =>
    intro n depth val e ev ht hv
    simp only [RawTerm.toExpr, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at ht
    obtain ⟨et, het, eb, heb, rfl⟩ := ht
    have ht' := iht het hv; unfold RawTerm.substOne at ht'
    have hb := ihb (n := n) (depth := depth + 1) heb hv; unfold RawTerm.substOne at hb
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.toExpr, Bind.bind,
      ht', Option.bind_some, Expr.subst_lam]
    rw [show RawTerm.toExpr D (n + depth + 1) (RawTerm.substBlock [val] (depth + 1) b) =
        some (eb.subst ((Subst.id.extend ev).liftN depth).lift) from hb]
    rfl
  | pi ty b iht ihb =>
    intro n depth val e ev ht hv
    simp only [RawTerm.toExpr, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at ht
    obtain ⟨et, het, eb, heb, rfl⟩ := ht
    have ht' := iht het hv; unfold RawTerm.substOne at ht'
    have hb := ihb (n := n) (depth := depth + 1) heb hv; unfold RawTerm.substOne at hb
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.toExpr, Bind.bind,
      ht', Option.bind_some, Expr.subst_forallE]
    rw [show RawTerm.toExpr D (n + depth + 1) (RawTerm.substBlock [val] (depth + 1) b) =
        some (eb.subst ((Subst.id.extend ev).liftN depth).lift) from hb]
    rfl
  | letE ty v b iht ihv ihb =>
    intro n depth val e ev ht hv
    simp only [RawTerm.toExpr, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at ht
    obtain ⟨et, het, ev', hev', eb, heb, rfl⟩ := ht
    have ht' := iht het hv; unfold RawTerm.substOne at ht'
    have hv' := ihv hev' hv; unfold RawTerm.substOne at hv'
    have hb := ihb (n := n) (depth := depth + 1) heb hv; unfold RawTerm.substOne at hb
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.toExpr, Bind.bind,
      ht', hv', Option.bind_some, Expr.subst_letE]
    rw [show RawTerm.toExpr D (n + depth + 1) (RawTerm.substBlock [val] (depth + 1) b) =
        some (eb.subst ((Subst.id.extend ev).liftN depth).lift) from hb]
    rfl
  | proj _ _ _ _ =>
    intro n depth val e ev ht _; cases ht
  | natLit k =>
    intro n depth val e ev ht _
    simp only [RawTerm.toExpr, Option.map_eq_some_iff] at ht
    obtain ⟨e0, he0, rfl⟩ := ht
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.toExpr, he0, Option.map_some, wkClosed_subst]
  | strLit _ | byteArrayLit _ =>
    intro n depth val e ev ht _
    simp only [RawTerm.toExpr, Option.map_eq_some_iff] at ht
    obtain ⟨e0, he0, rfl⟩ := ht
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.toExpr, he0, Option.map_some, wkClosed_subst]

/-- Top-level corollary: `RawTerm.substOne val 0 t` corresponds directly to `Metalean.Expr.inst`. -/
theorem toExpr_substOne_zero {ζ : Sigs} {ℓ : Nat} (D : LeafDecoder ζ ℓ)
    {t val : RawTerm} {n : Nat} {e : Expr ζ ℓ (n + 1)} {ev : Expr ζ ℓ n}
    (ht : t.toExpr D (n + 1) = some e) (hv : val.toExpr D n = some ev) :
    (t.substOne val 0).toExpr D n = some (e.inst ev) :=
  toExpr_substOne D t (depth := 0) ht hv

end Leap.Refinement.Terms
