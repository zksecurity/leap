import Layered.Check.Uniform

/-!
# Structural Equality of Supplied Recursors (`inductive.rs:120-145`)

`verify_recs` compares a supplied recursor's type and rule right-hand sides with the generated ones by
`same_term`, a structural walk that compares compound nodes child by child, leaves by `Node::eq`, and
remembers the pairs it has accepted. An accepted comparison means the two handles read to the same
raw term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

theorem allM_eq_true {f : U32 × U32 → Result Bool} (hf : ∀ p, f p = ok (decide (p.1 = p.2))) :
    ∀ (xs ys : List U32), List.allM f (xs.zip ys) = ok true → xs.length = ys.length → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ hl
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x xs ih =>
    intro ys hall hl
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM_cons, hf, bind_tc_ok] at hall
      by_cases hxy : x = y
      · subst hxy
        simp only [decide_true, ↓reduceIte] at hall
        rw [ih ys hall (by simpa using hl)]
      · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte] at hall
        exact absurd (Result.ok_injective hall) (by decide)

theorem vec_u32_eq_true {v1 v2 : alloc.vec.Vec U32}
    (h : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 v1 v2 = ok true) : v1.val = v2.val := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq at h
  split at h
  · rename_i hlen
    exact allM_eq_true (fun _ => rfl) _ _ h hlen
  · simp at h

theorem universeArgs_eq_true {x y : expr_ast.universe_args.UniverseArgs}
    (h : expr_ast.universe_args.UniverseArgs.Insts.CoreCmpPartialEqUniverseArgs.eq x y = ok true) :
    UniverseArgs.toList x = UniverseArgs.toList y := by
  unfold expr_ast.universe_args.UniverseArgs.Insts.CoreCmpPartialEqUniverseArgs.eq at h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some _ => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h
  | some a =>
    cases y with
    | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h
    | some b =>
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, alloc.sync.Arc.eq] at h
      exact vec_u32_eq_true h

/-- `Node::eq` accepts only nodes that read alike. -/
theorem node_eq_same {l r : expr_ast.Node} (h : expr_ast.Node.Insts.CoreCmpPartialEqNode.eq l r = ok true) :
    NodeSame l r := by
  cases l <;> cases r <;>
    (try simp only [expr_ast.Node.Insts.CoreCmpPartialEqNode.eq, expr_ast.Node.read_discriminant, NodeSame,
      ↓reduceIte] at h ⊢)
  all_goals first
    | (simp at h; done)
    | (simp only [lift, core.cmp.impls.PartialEqU32.eq] at h
       exact of_decide_eq_true (Result.ok_injective h))
    | (simp only [lift, core.cmp.impls.PartialEqU32.eq, bind_ok] at h
       split at h
       · rename_i h1
         first
           | exact ⟨of_decide_eq_true h1, universeArgs_eq_true h⟩
           | exact ⟨of_decide_eq_true h1, of_decide_eq_true (Result.ok_injective h)⟩
           | (split at h
              · rename_i h2
                exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true (Result.ok_injective h)⟩
              · cases Result.ok_injective h)
       · cases Result.ok_injective h)
    | (unfold alloc.sync.Arc.eq num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint at h
       simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq_spec] at h
       exact of_decide_eq_true (Result.ok_injective h))
    | (simp only [alloc.sync.Arc.eq, alloc.string.String.Insts.CoreCmpPartialEqString.eq] at h
       exact beq_iff_eq.mp (Result.ok_injective h))

/-- Membership in the seen set as `HashSet::contains` reports it. -/
theorem seen_contains {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher
      alloc.alloc.Global} {k : U32 × U32} {b : Bool}
    (h : std.collections.hash.set.HashSet.contains (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket (U32 × U32))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) seen k = ok b) (hb : b = true) : SetMem seen k := by
  rw [hashset_contains _ _ _ (B := core.borrow.Borrow.Blanket (U32 × U32)) (f := id) (fun _ => rfl) _
    lawfulEq_pair_u32] at h
  subst hb
  obtain ⟨p, hp, hpe⟩ := List.find?_isSome.mp (Result.ok_injective h)
  simp only [id_eq, decide_eq_true_eq] at hpe
  exact List.mem_map.mpr ⟨p, hp, hpe⟩

/-- Every pair of the seen set reads to the same raw term on both sides. -/
def SameSeen (N : Nat → Option expr_ast.Node)
    (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global) : Prop :=
  ∀ k, SetMem seen k → ∀ ra rb, RawTermDenotes N k.1 ra → RawTermDenotes N k.2 rb → ra = rb

/-- `inductive::same_term` (`inductive.rs:120-145`): `true` means the two handles read to the same raw
term, and the seen set keeps only such pairs. -/
theorem same_term_ok (t : term.Terms) :
    ∀ (a b : U32) seen out, inductive.same_term t a b seen = ok out →
      InMemoryArenaWF t.scope.nodes → SameSeen (arenaCell t.scope.nodes) seen →
      SameSeen (arenaCell t.scope.nodes) out.2 ∧
        (out.1 = true → ∀ ra rb, RawTermDenotes (arenaCell t.scope.nodes) a ra →
          RawTermDenotes (arenaCell t.scope.nodes) b rb → ra = rb) := by
  partial_induct inductive.same_term
  intro loop ih a b seen out h hw hS
  dsimp only at h
  split at h
  · rename_i hab
    subst hab
    cases Result.ok_injective h
    exact ⟨hS, fun _ ra rb hra hrb => hra.functional hrb⟩
  · obtain ⟨c, hc, h⟩ := bind_eq_ok h
    split at h
    · rename_i hct
      cases Result.ok_injective h
      exact ⟨hS, fun _ => hS (a, b) (seen_contains hc hct)⟩
    · obtain ⟨s, hs, h⟩ := bind_eq_ok h
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
      cases Result.ok_injective hs
      simp only [lift, bind_ok] at h
      obtain ⟨n, hn, h⟩ := bind_eq_ok h
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      have hl := arena_index_cell hw hn
      have hrc := arena_index_cell hw hn1
      rw [cast_usize_val] at hl hrc
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      obtain ⟨⟨seen1, same⟩, hss, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have key : (∃ x y u v, s1 = .inl (x, y, u, v) ∧
          ((n = .App x y ∧ n1 = .App u v) ∨ (n = .Lam x y ∧ n1 = .Lam u v) ∨ (n = .Pi x y ∧ n1 = .Pi u v))) ∨
        (∃ p, s1 = .inr (.inl p) ∧ p = (n, n1)) ∨
        (∃ p, s1 = .inr (.inr p) ∧ SameSeen (arenaCell t.scope.nodes) p.1 ∧
          (p.2 = true → ∀ ra rb, RawTermDenotes (arenaCell t.scope.nodes) a ra →
            RawTermDenotes (arenaCell t.scope.nodes) b rb → ra = rb)) := by
        split at hs1 <;> (try split at hs1)
        all_goals first
          | (cases Result.ok_injective hs1; exact .inl ⟨_, _, _, _, rfl, by simp⟩)
          | (cases Result.ok_injective hs1; exact .inr (.inl ⟨_, rfl, rfl⟩))
          | (obtain ⟨⟨b2, sn1⟩, h1, hs1⟩ := bind_eq_ok hs1
             try simp only [Aeneas.Std.uncurry_apply_pair] at hs1
             obtain ⟨i1, i2⟩ := ih _ _ seen _ h1 hw hS
             obtain ⟨⟨sn2, sm⟩, h2, hs1⟩ := bind_eq_ok hs1
             try simp only [Aeneas.Std.uncurry_apply_pair] at hs1
             cases Result.ok_injective hs1
             refine .inr (.inr ⟨_, rfl, ?_⟩)
             cases b2 with
             | false =>
               simp only [Bool.false_eq_true, ↓reduceIte] at h2
               obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
               exact ⟨i1, fun hf => by cases hf⟩
             | true =>
               simp only [↓reduceIte] at h2
               obtain ⟨⟨b3, sn3⟩, h3, h2⟩ := bind_eq_ok h2
               try simp only [Aeneas.Std.uncurry_apply_pair] at h2
               obtain ⟨j1, j2⟩ := ih _ _ _ _ h3 hw i1
               cases b3 with
               | false =>
                 simp only [Bool.false_eq_true, ↓reduceIte] at h2
                 obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                 exact ⟨j1, fun hf => by cases hf⟩
               | true =>
                 simp only [↓reduceIte] at h2
                 obtain ⟨⟨sm1, sn4⟩, h4, h2⟩ := bind_eq_ok h2
                 try simp only [Aeneas.Std.uncurry_apply_pair] at h2
                 obtain ⟨k1, k2⟩ := ih _ _ _ _ h4 hw j1
                 obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                 refine ⟨k1, fun hsm ra rb hra hrb => ?_⟩
                 obtain ⟨rx, ry, rz, rfl, hx, hy, hz⟩ := raw_inv hl hra
                 obtain ⟨ru, rv, rw, rfl, hu, hv, hw'⟩ := raw_inv hrc hrb
                 rw [i2 rfl _ _ hx hu, j2 rfl _ _ hy hv, k2 hsm _ _ hz hw'])
          | (obtain ⟨⟨sn1, sm⟩, h2, hs1⟩ := bind_eq_ok hs1
             try simp only [Aeneas.Std.uncurry_apply_pair] at hs1
             cases Result.ok_injective hs1
             refine .inr (.inr ⟨_, rfl, ?_⟩)
             split at h2
             · rename_i hc1t
               split at h2
               · rename_i hc2t
                 simp only [core.cmp.impls.PartialEqU32.eq, decide_eq_true_eq] at hc1t hc2t
                 obtain ⟨⟨sm1, sn2⟩, h3, h2⟩ := bind_eq_ok h2
                 try simp only [Aeneas.Std.uncurry_apply_pair] at h2
                 obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                 obtain ⟨k1, k2⟩ := ih _ _ seen _ h3 hw hS
                 refine ⟨k1, fun hsm ra rb hra hrb => ?_⟩
                 obtain ⟨rx, rfl, hx⟩ := raw_inv hl hra
                 obtain ⟨ru, rfl, hu⟩ := raw_inv hrc hrb
                 rw [hc1t, hc2t, k2 hsm _ _ hx hu]
               · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                 exact ⟨hS, fun hf => by cases hf⟩
             · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
               exact ⟨hS, fun hf => by cases hf⟩)
      have hK : SameSeen (arenaCell t.scope.nodes) seen1 ∧
          (same = true → ∀ ra rb, RawTermDenotes (arenaCell t.scope.nodes) a ra →
            RawTermDenotes (arenaCell t.scope.nodes) b rb → ra = rb) := by
        rcases key with ⟨x, y, u, v, rfl, hk⟩ | ⟨p, rfl, rfl⟩ | ⟨p, rfl, hp1, hp2⟩
        · obtain ⟨⟨b2, sn1⟩, h1, hs2⟩ := bind_eq_ok hs2
          try simp only [Aeneas.Std.uncurry_apply_pair] at hs2
          obtain ⟨i1, i2⟩ := ih _ _ seen _ h1 hw hS
          split at hs2
          · rename_i hb2
            obtain ⟨⟨sm, sn2⟩, h2, hs2⟩ := bind_eq_ok hs2
            try simp only [Aeneas.Std.uncurry_apply_pair] at hs2
            obtain ⟨j1, j2⟩ := ih _ _ _ _ h2 hw i1
            cases Result.ok_injective hs2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hss)
            refine ⟨j1, fun hsm ra rb hra hrb => ?_⟩
            rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            all_goals
              obtain ⟨rx, ry, rfl, hx, hy⟩ := raw_inv hl hra
              obtain ⟨ru, rv, rfl, hu, hv⟩ := raw_inv hrc hrb
              rw [i2 hb2 _ _ hx hu, j2 hsm _ _ hy hv]
          · cases Result.ok_injective hs2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hss)
            exact ⟨i1, fun hf => by cases hf⟩
        · cases Result.ok_injective hs2
          try simp only [Aeneas.Std.uncurry_apply_pair] at hss
          obtain ⟨sm, hsm, hss⟩ := bind_eq_ok hss
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hss)
          exact ⟨hS, fun ht ra rb hra hrb => nodeSame_raw hl hrc (node_eq_same (ht ▸ hsm)) hra hrb⟩
        · cases Result.ok_injective hs2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hss)
          exact ⟨hp1, hp2⟩
      split at h
      · rename_i hsm
        obtain ⟨⟨_, seen2⟩, hins, h⟩ := bind_eq_ok h
        try simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h
        obtain ⟨-, -, hmem⟩ := seen_insert hins
        refine ⟨fun k hk => ?_, fun _ => hK.2 hsm⟩
        rcases (hmem k).mp hk with rfl | hk
        · exact hK.2 hsm
        · exact hK.1 k hk
      · rename_i hsm
        cases Result.ok_injective h
        exact ⟨hK.1, fun ht => absurd ht hsm⟩

#print axioms same_term_ok

end Layered.Check
