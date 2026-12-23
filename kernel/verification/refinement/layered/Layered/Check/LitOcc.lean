import Layered.Check.HasOcc
import Layered.Check.RigidTele
import Layered.Nbe.LitRaw
import Layered.Check.EnvInvariant
import Layered.Check.Iter

/-!
# Literal occurrences of a block's names

`inductive::uniform` refuses a literal in a constructor type when the block declares one of the literal's
support names, and a literal occurrence found by `has_occ` is a literal of the term it walks. Together these
rule out a literal occurrence in a field of an accepted constructor.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Terms Leap.Refinement.Fixpoint
open Leap.EndStatement (arenaCell termCell)
open Layered.Terms Layered.Nbe

namespace Layered.Check

/-- A gated literal of an application is in its head or in one of its arguments. -/
theorem RawHasLit.spine {g : LitGate} : ∀ {e : RawTerm}, RawHasLit g e →
    RawHasLit g (RawTerm.spine e).1 ∨ ∃ a ∈ (RawTerm.spine e).2, RawHasLit g a
  | .app f a, h => by
    simp only [RawHasLit] at h
    simp only [RawTerm.spine]
    rcases h with h | h
    · rcases RawHasLit.spine h with h' | ⟨b, hb, h'⟩
      · exact .inl h'
      · exact .inr ⟨b, List.mem_append_left _ hb, h'⟩
    · exact .inr ⟨a, by simp, h⟩
  | .bound _, h | .free _, h | .sort _, h | .const .., h | .lam .., h | .pi .., h | .letE .., h
  | .proj .., h | .natLit _, h | .strLit _, h | .byteArrayLit _, h => .inl h

/-- A gated literal of a uniform term is admitted by the walk's literal flag of its kind. -/
theorem Uniform.hasLit {names levels : List U32} {np : Nat} {natOK strOK bytesOK : Prop} {g : LitGate}
    {d : Nat} {r : RawTerm} (h : Uniform names levels np natOK strOK bytesOK d r) (hl : RawHasLit g r) :
    (g.nat = true ∧ natOK) ∨ (g.str = true ∧ strOK) ∨ (g.byteArray = true ∧ bytesOK) := by
  induction h with
  | hit hhead _ hlen _ _ hargs =>
    exfalso
    rcases RawHasLit.spine hl with h' | ⟨a, ha, h'⟩
    · rw [hhead] at h'
      exact h'
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have := hargs i (hlen ▸ hi)
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at this
      rw [this] at h'
      exact h'
  | bound | free | sort | const _ => exact hl.elim
  | app _ _ _ ihf iha =>
    simp only [RawHasLit] at hl
    exact hl.elim ihf iha
  | lam _ _ iht ihb | pi _ _ iht ihb =>
    simp only [RawHasLit] at hl
    exact hl.elim iht ihb
  | letE _ _ _ iht ihv ihb =>
    simp only [RawHasLit] at hl
    exact hl.elim iht (fun h => h.elim ihv ihb)
  | proj _ _ ih =>
    simp only [RawHasLit] at hl
    exact ih hl
  | natLit h => exact .inl ⟨hl, h⟩
  | strLit h => exact .inr (.inl ⟨hl, h⟩)
  | byteArrayLit h => exact .inr (.inr ⟨hl, h⟩)

/-- An occurrence of a block's names is a constant occurrence, or a literal of the walked term whose kind's
occurrence flag holds. -/
theorem Occ.lit_cases {names : List U32} {natOcc strOcc bytesOcc : Prop} {r : RawTerm}
    (h : Occ names natOcc strOcc bytesOcc r) :
    (natOcc ∧ RawHasLit ⟨true, false, false⟩ r) ∨ (strOcc ∧ RawHasLit ⟨false, true, false⟩ r) ∨
    (bytesOcc ∧ RawHasLit ⟨false, false, true⟩ r) ∨ Occ names False False False r := by
  induction h with
  | const hn => exact .inr (.inr (.inr (.const hn)))
  | projOwner hn => exact .inr (.inr (.inr (.projOwner hn)))
  | natLit h => exact .inl ⟨h, rfl⟩
  | strLit h => exact .inr (.inl ⟨h, rfl⟩)
  | byteArrayLit h => exact .inr (.inr (.inl ⟨h, rfl⟩))
  | appF _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inl l⟩
    · exact .inr (.inl ⟨h, .inl l⟩)
    · exact .inr (.inr (.inl ⟨h, .inl l⟩))
    · exact .inr (.inr (.inr (.appF o)))
  | appA _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inr l⟩
    · exact .inr (.inl ⟨h, .inr l⟩)
    · exact .inr (.inr (.inl ⟨h, .inr l⟩))
    · exact .inr (.inr (.inr (.appA o)))
  | lamT _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inl l⟩
    · exact .inr (.inl ⟨h, .inl l⟩)
    · exact .inr (.inr (.inl ⟨h, .inl l⟩))
    · exact .inr (.inr (.inr (.lamT o)))
  | lamB _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inr l⟩
    · exact .inr (.inl ⟨h, .inr l⟩)
    · exact .inr (.inr (.inl ⟨h, .inr l⟩))
    · exact .inr (.inr (.inr (.lamB o)))
  | piT _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inl l⟩
    · exact .inr (.inl ⟨h, .inl l⟩)
    · exact .inr (.inr (.inl ⟨h, .inl l⟩))
    · exact .inr (.inr (.inr (.piT o)))
  | piB _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inr l⟩
    · exact .inr (.inl ⟨h, .inr l⟩)
    · exact .inr (.inr (.inl ⟨h, .inr l⟩))
    · exact .inr (.inr (.inr (.piB o)))
  | letT _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inl l⟩
    · exact .inr (.inl ⟨h, .inl l⟩)
    · exact .inr (.inr (.inl ⟨h, .inl l⟩))
    · exact .inr (.inr (.inr (.letT o)))
  | letV _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inr (.inl l)⟩
    · exact .inr (.inl ⟨h, .inr (.inl l)⟩)
    · exact .inr (.inr (.inl ⟨h, .inr (.inl l)⟩))
    · exact .inr (.inr (.inr (.letV o)))
  | letB _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inr (.inr l)⟩
    · exact .inr (.inl ⟨h, .inr (.inr l)⟩)
    · exact .inr (.inr (.inl ⟨h, .inr (.inr l)⟩))
    · exact .inr (.inr (.inr (.letB o)))
  | projS _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, l⟩
    · exact .inr (.inl ⟨h, l⟩)
    · exact .inr (.inr (.inl ⟨h, l⟩))
    · exact .inr (.inr (.inr (.projS o)))

/-- A gated literal of a peeled binder domain is a literal of the whole term. -/
theorem RawHasLit.of_piPeel {g : LitGate} {a b : RawTerm} : ∀ {k : Nat} {r : RawTerm},
    rawPiPeel r k = some (.pi a b) → RawHasLit g a → RawHasLit g r
  | 0, r, h, hl => by
    simp only [rawPiPeel, Option.some.injEq] at h
    subst h
    exact .inl hl
  | k + 1, .pi _ b', h, hl => .inr (RawHasLit.of_piPeel (k := k) (r := b') h hl)
  | _ + 1, .bound _, h, _ | _ + 1, .free _, h, _ | _ + 1, .sort _, h, _ | _ + 1, .const .., h, _
  | _ + 1, .app .., h, _ | _ + 1, .lam .., h, _ | _ + 1, .letE .., h, _ | _ + 1, .proj .., h, _
  | _ + 1, .natLit _, h, _ | _ + 1, .strLit _, h, _ | _ + 1, .byteArrayLit _, h, _ => by simp [rawPiPeel] at h

/-- A free variable of a peeled binder domain is a free variable of the whole term. -/
theorem RawFree.of_piPeel {a b : RawTerm} {i : Nat} : ∀ {k : Nat} {r : RawTerm},
    rawPiPeel r k = some (.pi a b) → RawFree a i → RawFree r i
  | 0, r, h, hf => by
    simp only [rawPiPeel, Option.some.injEq] at h
    subst h
    exact .inl hf
  | k + 1, .pi _ b', h, hf => .inr (RawFree.of_piPeel (k := k) (r := b') h hf)
  | _ + 1, .bound _, h, _ | _ + 1, .free _, h, _ | _ + 1, .sort _, h, _ | _ + 1, .const .., h, _
  | _ + 1, .app .., h, _ | _ + 1, .lam .., h, _ | _ + 1, .letE .., h, _ | _ + 1, .proj .., h, _
  | _ + 1, .natLit _, h, _ | _ + 1, .strLit _, h, _ | _ + 1, .byteArrayLit _, h, _ => by simp [rawPiPeel] at h

/-- Free-variable arguments have no literal. -/
theorem RawHasLit.not_free_map {α : Type} {g : LitGate} (f : α → U32) (l : List α) :
    ∀ x ∈ l.map (fun a => RawTerm.free (f a)), ¬ RawHasLit g x := fun x hx => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact id

/-- A field of a constructor whose type `rc` has no gated literal of a kind whose occurrence flag holds,
read after substituting literal-free arguments for the earlier binders, has no literal occurrence: an
occurrence of the block's names in it is a constant occurrence. -/
theorem Occ.const_of_piPeel {names : List U32} {natOcc strOcc bytesOcc : Prop} {rc ra rb : RawTerm} {k : Nat}
    {args : List RawTerm} (hPeel : rawPiPeel rc k = some (.pi ra rb))
    (hargs : ∀ g : LitGate, ∀ x ∈ args, ¬ RawHasLit g x)
    (hnat : natOcc → ¬ RawHasLit ⟨true, false, false⟩ rc) (hstr : strOcc → ¬ RawHasLit ⟨false, true, false⟩ rc)
    (hbytes : bytesOcc → ¬ RawHasLit ⟨false, false, true⟩ rc)
    (h : Occ names natOcc strOcc bytesOcc (ra.substBlock args 0)) : Occ names False False False (ra.substBlock args 0) := by
  rcases Occ.lit_cases h with ⟨ho, l⟩ | ⟨ho, l⟩ | ⟨ho, l⟩ | o
  · exact absurd (RawHasLit.of_piPeel hPeel (RawHasLit.substBlock (hargs _) l)) (hnat ho)
  · exact absurd (RawHasLit.of_piPeel hPeel (RawHasLit.substBlock (hargs _) l)) (hstr ho)
  · exact absurd (RawHasLit.of_piPeel hPeel (RawHasLit.substBlock (hargs _) l)) (hbytes ho)
  · exact o


/-! ### The literal check reads the lookups of the literal names -/

/-- The literal check finds an occurrence exactly when a remaining literal name resolves to one of `names`. -/
theorem literal_has_occ_loop_spec (names : Slice U32) (ev : env.Environment) :
    ∀ (iter : core.slice.iter.Iter Str) (b : Bool), inductive.literal_has_occ_loop names iter ev = Result.ok b →
      (b = true ↔ ∃ t ∈ sliceRest iter, ∃ n, nameGet ev t = Result.ok (some n) ∧ n ∈ names.val) := by
  partial_induct inductive.literal_has_occ_loop
  intro loop ih iter b h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons x xs => rw [hr] at ho; simp at ho
    simp [hnil]
  | some t =>
    have hcons : sliceRest iter = t :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho; simp at ho
      | cons x xs => rw [hr] at ho hrest; simp at ho hrest; subst ho; rw [hrest]
    rw [hcons]
    simp only [env.Environment.impl.name_map, bind_ok] at h1
    obtain ⟨o1, hres, h2⟩ := bind_eq_ok h1
    have hres' : nameGet ev t = Result.ok o1 := hres
    cases o1 with
    | none =>
      rw [ih iter1 b h2]
      constructor
      · rintro ⟨t', ht', n, hn, hmem⟩
        exact ⟨t', List.mem_cons_of_mem _ ht', n, hn, hmem⟩
      · rintro ⟨t', ht', n, hn, hmem⟩
        rcases List.mem_cons.mp ht' with rfl | ht'
        · cases Result.ok_injective (hn.symm.trans hres')
        · exact ⟨t', ht', n, hn, hmem⟩
    | some n =>
      dsimp only at h2
      rw [Leap.Refinement.Levels.slice_contains_u32_spec, bind_ok] at h2
      by_cases hn : n ∈ names.val
      · simp only [hn, decide_true, ↓reduceIte] at h2
        cases Result.ok_injective h2
        exact ⟨fun _ => ⟨t, List.mem_cons_self .., n, hres', hn⟩, fun _ => rfl⟩
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
        rw [ih iter1 b h2]
        constructor
        · rintro ⟨t', ht', n', hn', hmem⟩
          exact ⟨t', List.mem_cons_of_mem _ ht', n', hn', hmem⟩
        · rintro ⟨t', ht', n', hn', hmem⟩
          rcases List.mem_cons.mp ht' with rfl | ht'
          · cases Result.ok_injective (hn'.symm.trans hres'); exact absurd hmem hn
          · exact ⟨t', ht', n', hn', hmem⟩

/-- Two environments that resolve the literal names alike give the literal check the same answer. -/
theorem literal_has_occ_texts {ev ev' : env.Environment} {lits : Slice Str} {names : Slice U32} {b b' : Bool}
    (h : ∀ t ∈ lits.val, nameGet ev' t = nameGet ev t)
    (h1 : inductive.literal_has_occ ev lits names = Result.ok b)
    (h2 : inductive.literal_has_occ ev' lits names = Result.ok b') : b' = b := by
  unfold inductive.literal_has_occ SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h1 h2
  simp only [bind_ok] at h1 h2
  have s1 := literal_has_occ_loop_spec names ev _ b h1
  have s2 := literal_has_occ_loop_spec names ev' _ b' h2
  simp only [sliceRest, List.drop_zero] at s1 s2
  have hiff : b' = true ↔ b = true := by
    rw [s2, s1]
    constructor
    · rintro ⟨t, ht, n, hn, hm⟩; exact ⟨t, ht, n, by rw [← h t ht]; exact hn, hm⟩
    · rintro ⟨t, ht, n, hn, hm⟩; exact ⟨t, ht, n, by rw [h t ht]; exact hn, hm⟩
  cases b <;> cases b' <;> simp_all

theorem nat_literal_names_known : ∀ t ∈ (Array.to_slice term.NAT_LITERAL_NAMES).val, ∃ K ∈ knownTexts, t = toStr K := by
  intro t ht
  simp [term.NAT_LITERAL_NAMES, Array.to_slice, Array.make] at ht
  rcases ht with rfl | rfl | rfl <;> exact ⟨_, by simp [knownTexts], rfl⟩

theorem string_literal_names_known :
    ∀ t ∈ (Array.to_slice term.STRING_LITERAL_NAMES).val, ∃ K ∈ knownTexts, t = toStr K := by
  intro t ht
  simp [term.STRING_LITERAL_NAMES, Array.to_slice, Array.make] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, by simp [knownTexts], rfl⟩

theorem byte_array_literal_names_known :
    ∀ t ∈ (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES).val, ∃ K ∈ knownTexts, t = toStr K := by
  intro t ht
  simp [term.BYTE_ARRAY_LITERAL_NAMES, Array.to_slice, Array.make] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, by simp [knownTexts], rfl⟩

/-- A constructor type that `inductive::uniform` accepted over the block's names `names` in an environment `ev`
has no literal whose occurrence flag holds in any environment `ev'` resolving the known names alike, read over
any extension of its node arena. -/
theorem uniform_lit_raw {t t' : term.Terms} {ev ev' : env.Environment} {names : alloc.vec.Vec U32}
    {levels : List U32} {np : Nat} {ty : U32}
    (hU : ∀ raw, RawTermDenotes (termCell t.scope) ty raw →
      Uniform names.val levels np
        (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) (alloc.vec.Vec.deref names) = Result.ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) (alloc.vec.Vec.deref names) =
          Result.ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES) (alloc.vec.Vec.deref names) =
          Result.ok false) 0 raw)
    (hcl : TermClosed t ty) (hx : TermArenasExtend t.scope t'.scope)
    (htexts : ∀ K ∈ knownTexts, nameGet ev' (toStr K) = nameGet ev (toStr K)) :
    ∀ rc, RawTermDenotes (termCell t'.scope) ty rc → ∀ nm : alloc.vec.Vec U32, nm.val = names.val →
      (inductive.literal_has_occ ev' (Array.to_slice term.NAT_LITERAL_NAMES) (alloc.vec.Vec.deref nm) =
          Result.ok true → ¬ RawHasLit ⟨true, false, false⟩ rc) ∧
        (inductive.literal_has_occ ev' (Array.to_slice term.STRING_LITERAL_NAMES) (alloc.vec.Vec.deref nm) =
          Result.ok true → ¬ RawHasLit ⟨false, true, false⟩ rc) ∧
        (inductive.literal_has_occ ev' (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES) (alloc.vec.Vec.deref nm) =
          Result.ok true → ¬ RawHasLit ⟨false, false, true⟩ rc) := by
  intro rc hrc nm hnm
  have hnmEq : nm = names := by apply alloc.vec.Vec.ext; exact hnm
  subst hnmEq
  obtain ⟨raw, hraw, -⟩ := hcl
  have hrc' : rc = raw := RawTermDenotes.functional hrc (RawTermDenotes.mono hx.cells hraw)
  subst hrc'
  have hu := hU rc hraw
  have hlits : ∀ lits : Slice Str, (∀ t ∈ lits.val, ∃ K ∈ knownTexts, t = toStr K) →
      ∀ t ∈ lits.val, nameGet ev' t = nameGet ev t := fun lits hl t ht => by
    obtain ⟨K, hK, rfl⟩ := hl t ht
    exact htexts K hK
  refine ⟨fun hocc hl => ?_, fun hocc hl => ?_, fun hocc hl => ?_⟩
  · rcases Uniform.hasLit hu hl with ⟨-, hok⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
    · exact absurd (literal_has_occ_texts (hlits _ nat_literal_names_known) hok hocc) (by decide)
    · cases hs
    · cases hs
  · rcases Uniform.hasLit hu hl with ⟨hs, -⟩ | ⟨-, hok⟩ | ⟨hs, -⟩
    · cases hs
    · exact absurd (literal_has_occ_texts (hlits _ string_literal_names_known) hok hocc) (by decide)
    · cases hs
  · rcases Uniform.hasLit hu hl with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨-, hok⟩
    · cases hs
    · cases hs
    · exact absurd (literal_has_occ_texts (hlits _ byte_array_literal_names_known) hok hocc) (by decide)

end Layered.Check
