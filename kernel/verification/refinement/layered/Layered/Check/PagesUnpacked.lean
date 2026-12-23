import Layered.Check.InputShape
import Layered.Check.EnvTransaction

/-!
# Page trimming on unpacked inputs

Visiting a page cache through an exclusive `Arc` borrow, and `trim_decoded_pages` as the identity on an input none of whose tables is packed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models

namespace Layered.Check

theorem arc_pages_mut_agree {C Record : Type}
    (inst : storage.PageCache C Record)
    {x : alloc.sync.Arc C} {o : Option (storage.page_cache.Pages Record)}
    {back : Option (storage.page_cache.Pages Record) → alloc.sync.Arc C}
    (h : alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut inst x = Result.ok (o, back)) :
    (o = none ∧ back none = x) ∨
    (∃ back0 : Option (storage.page_cache.Pages Record) → C,
      inst.pages_mut x = Result.ok (o, back0) ∧ ∀ o', back o' = back0 o') := by
  unfold alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut at h
  obtain ⟨⟨o0, gm⟩, hgm, h⟩ := bind_eq_ok h
  rcases arcGetMutLaw x o0 gm hgm with ⟨rfl, hback⟩ | ⟨rfl, hback⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨rfl, hback⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨o1, b1⟩, hpm, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr ⟨b1, hpm, fun o' => hback (b1 o')⟩

theorem visit_of_pages_mut_agree {C Record : Type}
    (inst : storage.PageCache C Record)
    {Rel : C → C → Prop} (hRefl : ∀ x, Rel x x)
    {b b' : parse.pages.Budget} {x x' : C}
    (hMut : ∀ o back, inst.pages_mut x = Result.ok (o, back) →
      (o = none → back none = x) ∧
      (∀ p, o = some p → back (some p) = x ∧
        ∀ p' budget, storage.page_cache.Pages.trim p budget = Result.ok p' →
          Rel x (back (some p'))))
    (h : parse.pages.Budget.visit inst b x = Result.ok (b', x')) :
    Rel x x' := by
  unfold parse.pages.Budget.visit at h
  obtain ⟨⟨o, pb⟩, hpm, h⟩ := bind_eq_ok h
  obtain ⟨hNone, hSome⟩ := hMut o pb hpm
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsRel : (∀ c1, s = Sum.inl c1 → Rel x c1) ∧ (∀ b1 c1, s = Sum.inr (b1, c1) → Rel x c1) := by
    cases o with
    | none =>
      cases Result.ok_injective hs
      exact ⟨(fun _ he => by cases Sum.inl.inj he; rw [hNone rfl]; exact hRefl x),
        fun _ _ he => by cases he⟩
    | some p =>
      obtain ⟨hId, hTr⟩ := hSome p rfl
      obtain ⟨bsh, _, hs⟩ := bind_eq_ok hs
      cases bsh with
      | true =>
        cases Result.ok_injective hs
        exact ⟨(fun _ he => by cases Sum.inl.inj he; rw [hId]; exact hRefl x),
          fun _ _ he => by cases he⟩
      | false =>
        obtain ⟨bytes, _, hs⟩ := bind_eq_ok hs
        cases hk : b.keep with
        | none =>
          rw [hk] at hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          exact ⟨(fun _ he => by cases he), fun _ _ he => by
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj he); rw [hId]; exact hRefl x⟩
        | some keep =>
          rw [hk] at hs
          iterate 6 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨p', htr, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          exact ⟨(fun _ he => by cases he), fun _ _ he => by
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj he); exact hTr p' _ htr⟩
  cases s with
  | inr p =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hsRel.2 p.1 p.2 rfl
  | inl c1 =>
    have hc1 := hsRel.1 c1 rfl
    dsimp only at h
    by_cases hkb : core.option.Option.is_none b.keep = true
    · simp only [hkb] at h
      obtain ⟨o1, _, h⟩ := bind_eq_ok h
      cases o1 with
      | none =>
        have h2 := (Prod.mk.inj (Result.ok_injective h)).2
        exact h2 ▸ hc1
      | some _ =>
        iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
        have h2 := (Prod.mk.inj (Result.ok_injective h)).2
        exact h2 ▸ hc1
    · simp only [hkb] at h
      have h2 := (Prod.mk.inj (Result.ok_injective h)).2
      exact h2 ▸ hc1

/-- `parse.pages.trim_decoded_pages` is the literal identity on any unpacked (`flat = none`) input; the proof
reads each page cache through the `Arc::get_mut` contract (`arc_pages_mut_agree`). -/
theorem trim_decoded_pages_unpacked
    {inp inp' : parse.Input} (hu : InputUnpacked inp)
    (h : parse.pages.trim_decoded_pages inp = Result.ok inp') :
    inp' = inp := by
  have hVisit : ∀ {b b' : parse.pages.Budget} {i i' : parse.Input}, InputUnpacked i →
      parse.pages.Budget.visit_input b i = Result.ok (b', i') → i' = i := by
    intro b b' i i' hu0 hv
    have hNoneVisit : ∀ {C R : Type} (inst : storage.PageCache C R) {bb bb' : parse.pages.Budget}
        {x x' : C}, (∀ o pb, inst.pages_mut x = Result.ok (o, pb) → o = none ∧ pb none = x) →
        parse.pages.Budget.visit inst bb x = Result.ok (bb', x') → x' = x := by
      intro C R inst bb bb' x x' hN hv0
      exact visit_of_pages_mut_agree (Rel := fun a b => b = a) inst (fun _ => rfl)
        (fun o pb hpm => ⟨fun _ => (hN o pb hpm).2, fun _ hp => by rw [(hN o pb hpm).1] at hp; cases hp⟩) hv0
    have hArcNone : ∀ {C R : Type} (inst : storage.PageCache C R) {x : alloc.sync.Arc C}
        (hpm0 : inst.pages_mut x = Result.ok (none, fun _ => x)) o pb,
        alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut inst x = Result.ok (o, pb) →
        o = none ∧ pb none = x := fun {C R} inst {x} hpm0 o pb hpm => by
      rcases arc_pages_mut_agree inst hpm with ⟨rfl, hb⟩ | ⟨b1, hpm1, hb⟩
      · exact ⟨rfl, hb⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hpm0.symm.trans hpm1))
        exact ⟨rfl, hb none⟩
    have hBaseN : ∀ {T : Type} {x : storage.Base T}, x.flat = none →
        storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut x = Result.ok (none, fun _ => x) :=
      fun {T} {x} hf => by unfold storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut; rw [hf]
    have hMapN : ∀ {K V : Type} {x : storage.Map K V}, x.flat = none →
        storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut x = Result.ok (none, fun _ => x) :=
      fun {K V} {x} hf => by unfold storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut; rw [hf]
    have hAr : ∀ {T : Type} {bb bb' : parse.pages.Budget} {x x' : verified_arena.Arena T},
        x.base.flat = none →
        parse.pages.Budget.visit (verified_arena.Arena.Insts.Leap_kernelStoragePageCache T) bb x = Result.ok (bb', x') →
        x' = x := fun hf h0 => hNoneVisit _ (fun o pb hpm => by
          unfold verified_arena.Arena.Insts.Leap_kernelStoragePageCache at hpm; dsimp only at hpm
          unfold verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut at hpm
          obtain ⟨⟨o0, pb0⟩, hpm0, hpm⟩ := bind_eq_ok hpm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm)
          obtain ⟨rfl, hb⟩ := hArcNone _ (hBaseN hf) o0 pb0 hpm0
          exact ⟨rfl, by simp [hb]⟩) h0
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, h1, h4, h5, h6, h7, h8, h9⟩ := hu0
    unfold parse.pages.Budget.visit_input at hv
    obtain ⟨⟨s, b1⟩, hs, hv⟩ := bind_eq_ok hv
    obtain ⟨⟨b2, a⟩, ha, hv⟩ := bind_eq_ok hv
    obtain ⟨⟨b3, it⟩, hit, hv⟩ := bind_eq_ok hv
    obtain ⟨⟨e, b4⟩, he, hv⟩ := bind_eq_ok hv
    have es : s = i.t.scope := by
      unfold scope_backend.Storage.trim_pass at hs
      obtain ⟨⟨_, x1⟩, hx1, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, x2⟩, hx2, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, x3⟩, hx3, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, x4⟩, hx4, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, x5⟩, hx5, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, x6⟩, hx6, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, x7⟩, hx7, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, x8⟩, hx8, hs⟩ := bind_eq_ok hs
      have ex1 := hAr p1 hx1
      have ex2 := hAr p2 hx2
      have ex3 := hAr p3 hx3
      have ex4 := hAr p4 hx4
      have ex5 := hAr p5 hx5
      have ex6 := hAr p6 hx6
      have ex7 := hAr p7 hx7
      have ex8 := hAr p8 hx8
      cases (Prod.mk.inj (Result.ok_injective hs)).1
      subst ex1 ex2 ex3 ex4 ex5 ex6 ex7 ex8; rfl
    have ea := hAr h1 ha
    have eit : it = i.t.u.map := hNoneVisit _ (fun o pb hpm => by
      unfold verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair at hpm; dsimp only at hpm
      unfold verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages_mut at hpm
      obtain ⟨⟨o0, pb0⟩, hpm0, hpm⟩ := bind_eq_ok hpm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm)
      obtain ⟨rfl, hb⟩ := hArcNone _ (hMapN h4) o0 pb0 hpm0
      exact ⟨rfl, by simp [hb]⟩) hit
    have ee : e = i.env := by
      unfold env.Environment.trim_pass at he
      obtain ⟨⟨_, x1⟩, hx1, he⟩ := bind_eq_ok he
      obtain ⟨⟨_, x2⟩, hx2, he⟩ := bind_eq_ok he
      obtain ⟨⟨_, x3⟩, hx3, he⟩ := bind_eq_ok he
      obtain ⟨⟨_, x4⟩, hx4, he⟩ := bind_eq_ok he
      obtain ⟨⟨_, x5⟩, hx5, he⟩ := bind_eq_ok he
      have ex1 := hAr h5 hx1
      have ex2 := hAr h6 hx2
      have ex3 : x3 = i.env.name_map := hNoneVisit _ (fun o pb hpm => hArcNone _ (hMapN h7) o pb hpm) hx3
      have ex4 : x4 = i.env.name_intern := hNoneVisit _ (fun o pb hpm => by
        unfold storage.Map.Insts.Leap_kernelStoragePageCachePair at hpm; dsimp only at hpm
        rw [hMapN h8] at hpm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm); exact ⟨rfl, rfl⟩) hx4
      have ex5 : x5 = i.env.decls := hNoneVisit _ (fun o pb hpm => hArcNone _ (hMapN h9) o pb hpm) hx5
      cases (Prod.mk.inj (Result.ok_injective he)).1
      subst ex1 ex2 ex3 ex4 ex5; rfl
    cases (Prod.mk.inj (Result.ok_injective hv)).2
    subst es ea eit ee; rfl
  unfold parse.pages.trim_decoded_pages at h
  obtain ⟨lim, _, h1⟩ := bind_eq_ok h
  unfold parse.pages.trim at h1
  obtain ⟨b0, _, h2⟩ := bind_eq_ok h1
  obtain ⟨⟨b1, i1⟩, hv1, h3⟩ := bind_eq_ok h2
  have hi1 := hVisit hu hv1
  subst hi1
  simp only [Aeneas.Std.uncurry_apply_pair, lift, bind_ok] at h3
  split at h3
  · obtain ⟨⟨_, i2⟩, hv2, h4⟩ := bind_eq_ok h3
    cases Result.ok_injective h4
    exact hVisit hu hv2
  · exact (Result.ok_injective h3).symm

end Layered.Check
