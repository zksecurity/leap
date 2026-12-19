module

public import LeapRefinement.Terms.ArenaWF
public import LeapRefinement.Levels.Universe

/-!
# Universe store interning, smart constructors, and level substitution

Pin-independent and `EndStatement`-independent proofs of soundness of
`Kernel.verified_level_store.{fits,same,intern,make_max,make_imax}`,
`Kernel.verified_level_subst.substitute`, and `Kernel.term.Universes.{level,imax,subst_level}`
against `Leap.Refinement.Terms.{RawUnivDenotes, UnivDenotes}` and `Metalean.Level.{max,imax,inst}`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Metalean Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Leap.Refinement.Levels

/-! ### Live universe arena invariant -/

/-- Combined well-formedness of a live universe arena: in-memory, topologically ordered, and
canonical `.Zero` at slot `0`. -/
structure LevelArenaWF (a : Kernel.verified_arena.Arena Kernel.level_ast.Univ) : Prop where
  mem : ArenaWF a
  earlier : LevelArenaEarlier a
  zeroAt0 : arenaCell a 0 = some .Zero

theorem LevelArenaWF.zero_denotes {a : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hw : LevelArenaWF a) {ps : List U32} (hnodup : ps.Nodup) :
    UnivDenotes (arenaCell a) ps hnodup 0#u32 .zero :=
  ⟨.zero, .zero hw.zeroAt0, rfl⟩

/-- Pushing onto an in-memory arena extends all old cells and writes `value` at `arenaLen a`. -/
theorem level_arena_push_spec {α : Type} [ArenaRecord α] {a a' : Kernel.verified_arena.Arena α} {value : α}
    (hw : ArenaWF a) (hbound : arenaLen a < Usize.max)
    (h : Kernel.verified_arena.Arena.push a value = ok a') :
    ArenaWF a' ∧
    ArenaExtends a a' ∧
    arenaCell a' (arenaLen a) = some value ∧
    (∀ i x, arenaCell a' i = some x → i = arenaLen a ∧ x = value ∨ arenaCell a i = some x) := by
  obtain ⟨hw', hext, _, hnew, hother⟩ := arena_push_wf hw hbound h
  refine ⟨hw', hext, hnew, fun i x hx => ?_⟩
  by_cases heq : i = arenaLen a
  · subst heq
    rw [hnew] at hx
    exact Or.inl ⟨rfl, (Option.some.inj hx).symm⟩
  · rw [hother i heq] at hx
    exact Or.inr hx

/-! ### `verified_level_store.{fits,same,intern,make_max,make_imax}` -/

theorem fits_spec {node : Kernel.level_ast.Univ} {length : Usize}
    (h : Kernel.verified_level_store.fits node length = ok true) :
    UnivNodeEarlier node length.val := by
  unfold Kernel.verified_level_store.fits at h
  cases node with
  | Zero | Param _ => trivial
  | Succ a =>
    simp only [lift, bind_ok] at h
    have hlt := of_decide_eq_true (Result.ok_injective h)
    simpa [UnivNodeEarlier, UScalar.lt_equiv, U32.cast_Usize_val_eq] using hlt
  | Max a b | IMax a b =>
    simp only [bind_ok, lift] at h
    change (if UScalar.cast UScalarTy.Usize a < length then ok (decide (UScalar.cast UScalarTy.Usize b < length)) else ok false) = ok true at h
    split at h
    · next ha =>
      have hb := of_decide_eq_true (Result.ok_injective h)
      refine ⟨?_, ?_⟩
      · simpa [UScalar.lt_equiv, U32.cast_Usize_val_eq] using ha
      · simpa [UScalar.lt_equiv, U32.cast_Usize_val_eq] using hb
    · simp at h

theorem same_spec {a b : Kernel.level_ast.Univ}
    (h : Kernel.verified_level_store.same a b = ok true) : a = b := by
  unfold Kernel.verified_level_store.same at h
  cases a <;> cases b <;>
    simp [lift, core.cmp.impls.PartialEqU32.eq] at h <;>
    try rfl
  · exact congrArg Kernel.level_ast.Univ.Param h
  · exact congrArg Kernel.level_ast.Univ.Succ h
  · split at h
    · next ha => exact congrArg₂ Kernel.level_ast.Univ.Max ha (of_decide_eq_true (Result.ok_injective h))
    · simp at h
  · split at h
    · next ha => exact congrArg₂ Kernel.level_ast.Univ.IMax ha (of_decide_eq_true (Result.ok_injective h))
    · simp at h

/-- `verified_level_store.intern` returning `some idx` preserves `LevelArenaWF`, extends `source`,
and guarantees `arenaCell source' idx.val = some node`. -/
theorem intern_spec {source source' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {hints hints' : Kernel.verified_interner.Interner Kernel.level_ast.Univ U32}
    {node : Kernel.level_ast.Univ} {idx : U32}
    (hw : LevelArenaWF source)
    (h : Kernel.verified_level_store.intern source hints node = ok (some idx, source', hints')) :
    LevelArenaWF source' ∧
    ArenaExtends source source' ∧
    arenaCell source' idx.val = some node := by
  unfold Kernel.verified_level_store.intern at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  have hlen' := arena_len_of_bounded hw.mem.bounded hlen
  obtain ⟨bf, hbf, h⟩ := bind_eq_ok h
  cases bf with
  | false => simp at h
  | true =>
    have hfits := fits_spec hbf
    simp only [↓reduceIte] at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr t =>
      cases Result.ok_injective h
      cases o with
      | none => simp at hs
      | some hit =>
        simp only [lift, bind_ok] at hs
        obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
        have ho1' := (arenaCell_of_try_get ho1).symm
        simp only [U32.cast_Usize_val_eq] at ho1'
        cases o1 with
        | none => simp at hs
        | some old =>
          simp only [Aeneas.Std.bind_assoc] at hs
          obtain ⟨bs, hbs, hs⟩ := bind_eq_ok hs
          cases bs with
          | false => simp at hs
          | true =>
            simp only [↓reduceIte, bind_ok] at hs
            cases Result.ok_injective hs
            have heq := same_spec hbs
            subst heq
            exact ⟨hw, .refl _, ho1'.symm⟩
    | inl _ =>
      dsimp only at h
      split at h
      · simp at h
      · next hneMax =>
        simp only [lift, bind_ok] at h
        split at h
        · simp at h
        · next hleU32 =>
          obtain ⟨source1, hpush, h⟩ := bind_eq_ok h
          obtain ⟨hints1, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hbound : arenaLen source < Usize.max := by
            rw [← hlen']
            have hmax : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
            have hle : len.val ≤ Usize.max := by scalar_tac
            have hne : len.val ≠ Usize.max := fun heq =>
              hneMax (UScalar.eq_of_val_eq (heq.trans hmax.symm))
            omega
          obtain ⟨hw1, hext, hnew, hcases⟩ := level_arena_push_spec hw.mem hbound hpush
          have hidxVal : (UScalar.cast .U32 len).val = arenaLen source := by
            have hle : len.val ≤ U32.max := by
              have hnotgt : ¬ (len.val > U32.max) := by
                intro hgt
                apply hleU32
                change (UScalar.cast .Usize core.num.U32.MAX).val < len.val
                rw [U32.cast_Usize_val_eq]
                have hmax : core.num.U32.MAX.val = U32.max := by
                  simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
                omega
              omega
            rw [UScalar.cast_val_eq]
            have hlt : len.val < 2 ^ UScalarTy.U32.numBits := by
              simp [U32.max, U32.numBits] at hle; simp [UScalarTy.numBits]; omega
            rw [Nat.mod_eq_of_lt hlt, hlen']
          refine ⟨⟨hw1, ?_, hext 0 .Zero hw.zeroAt0⟩, hext, ?_⟩
          · intro j n hj
            rcases hcases j n hj with ⟨rfl, rfl⟩ | hold
            · rw [← hlen']; exact hfits
            · exact hw.earlier j n hold
          · rw [hidxVal]
            exact hnew

/-- `verified_level_store.make_max` preserves `LevelArenaWF` and produces a handle denoting `u.max v`. -/
theorem make_max_spec {source source' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {hints hints' : Kernel.verified_interner.Interner Kernel.level_ast.Univ U32}
    {ps : List U32} {hnodup : ps.Nodup} {a b idx : U32} {u v : Level ps.length}
    (hw : LevelArenaWF source)
    (ha : UnivDenotes (arenaCell source) ps hnodup a u)
    (hb : UnivDenotes (arenaCell source) ps hnodup b v)
    (h : Kernel.verified_level_store.make_max source hints a b = ok (some idx, source', hints')) :
    LevelArenaWF source' ∧
    ArenaExtends source source' ∧
    UnivDenotes (arenaCell source') ps hnodup idx (u.max v) := by
  unfold Kernel.verified_level_store.make_max at h
  split at h
  · next ha0 =>
    cases Result.ok_injective h
    subst ha0
    have hu0 : u = .zero := ha.functional (hw.zero_denotes hnodup)
    subst hu0
    have hmax : (Level.zero : Level ps.length).max v = v := by
      apply Level.ext; intro ν; simp
    rw [hmax]
    exact ⟨hw, .refl _, hb⟩
  · split at h
    · next hab =>
      cases Result.ok_injective h
      subst hab
      have huv : u = v := ha.functional hb
      subst huv
      have hmax : u.max u = u := by
        apply Level.ext; intro ν; simp
      rw [hmax]
      exact ⟨hw, .refl _, hb⟩
    · split at h
      · next hb0 =>
        cases Result.ok_injective h
        subst hb0
        have hv0 : v = .zero := hb.functional (hw.zero_denotes hnodup)
        subst hv0
        have hmax : u.max Level.zero = u := by
          apply Level.ext; intro ν; simp
        rw [hmax]
        exact ⟨hw, .refl _, ha⟩
      · obtain ⟨hw', hext, hcell⟩ := intern_spec hw h
        obtain ⟨ra, hra, rfl⟩ := ha
        obtain ⟨rb, hrb, rfl⟩ := hb
        exact ⟨hw', hext, .max ra rb, .max hcell (hra.mono hext) (hrb.mono hext), rfl⟩

/-- `verified_level_store.make_imax` preserves `LevelArenaWF` and produces a handle denoting `u.imax v`. -/
theorem make_imax_spec {source source' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {hints hints' : Kernel.verified_interner.Interner Kernel.level_ast.Univ U32}
    {ps : List U32} {hnodup : ps.Nodup} {a b idx : U32} {u v : Level ps.length}
    (hw : LevelArenaWF source)
    (ha : UnivDenotes (arenaCell source) ps hnodup a u)
    (hb : UnivDenotes (arenaCell source) ps hnodup b v)
    (h : Kernel.verified_level_store.make_imax source hints a b = ok (some idx, source', hints')) :
    LevelArenaWF source' ∧
    ArenaExtends source source' ∧
    UnivDenotes (arenaCell source') ps hnodup idx (u.imax v) := by
  unfold Kernel.verified_level_store.make_imax at h
  split at h
  · next hb0 =>
    cases Result.ok_injective h
    subst hb0
    have hv0 : v = .zero := hb.functional (hw.zero_denotes hnodup)
    subst hv0
    rw [Level.imax_zero]
    exact ⟨hw, .refl _, hw.zero_denotes hnodup⟩
  · split at h
    · next ha0 =>
      cases Result.ok_injective h
      subst ha0
      have hu0 : u = .zero := ha.functional (hw.zero_denotes hnodup)
      subst hu0
      have himax : (Level.zero : Level ps.length).imax v = v := by
        apply Level.ext; intro ν; simp [Nat.imax]
      rw [himax]
      exact ⟨hw, .refl _, hb⟩
    · split at h
      · next hab =>
        cases Result.ok_injective h
        subst hab
        have huv : u = v := ha.functional hb
        subst huv
        have himax : u.imax u = u := by
          apply Level.ext; intro ν; simp [Nat.imax]
        rw [himax]
        exact ⟨hw, .refl _, hb⟩
      · obtain ⟨bpos, hpos, h⟩ := bind_eq_ok h
        cases bpos with
        | true =>
          have hvpos := definitely_positive_sound hb hpos
          obtain ⟨hw', hext, hd⟩ := make_max_spec hw ha hb h
          have heq : u.max v = u.imax v := by
            apply Level.ext; intro ν
            have hlt := hvpos ν
            simp [Nat.imax, show v.eval ν ≠ 0 by omega]
          rw [← heq]
          exact ⟨hw', hext, hd⟩
        | false =>
          obtain ⟨hw', hext, hcell⟩ := intern_spec hw h
          obtain ⟨ra, hra, rfl⟩ := ha
          obtain ⟨rb, hrb, rfl⟩ := hb
          exact ⟨hw', hext, .imax ra rb, .imax hcell (hra.mono hext) (hrb.mono hext), rfl⟩

/-! ### `verified_level_subst.substitute` and `term.Universes.subst_level` -/

/-- `verified_level_subst.substitute` commutes with `Metalean.Level.inst`: substituting `args`
(denoting `σ`) for `params` in a handle denoting `u` extends the arena and denotes `u{σ}`. -/
theorem substitute_spec {ps qs : List U32} {hps : ps.Nodup} {hqs : qs.Nodup}
    {params args : Slice U32} (hpEq : params.val = ps) (hlen : ps.length = args.val.length)
    {σ : Param ps.length → Level qs.length}
    {source source' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {hints hints' : Kernel.verified_interner.Interner Kernel.level_ast.Univ U32}
    {index res : U32} {u : Level ps.length}
    (hw : LevelArenaWF source)
    (hargs : ∀ (i : Fin ps.length),
      UnivDenotes (arenaCell source) qs hqs (args.val[i.val]'(by omega)) (σ i))
    (hu : UnivDenotes (arenaCell source) ps hps index u)
    (h : Kernel.verified_level_subst.substitute source hints index params args =
      ok (some res, source', hints')) :
    LevelArenaWF source' ∧
    ArenaExtends source source' ∧
    UnivDenotes (arenaCell source') qs hqs res (u{σ}) := by
  obtain ⟨r, hr, rfl⟩ := hu
  induction r generalizing source source' hints hints' index res with
  | zero =>
    cases hr with
    | zero hi =>
      rw [Kernel.verified_level_subst.substitute.eq_def] at h
      simp only [lift, bind_ok] at h
      obtain ⟨node, hget, h⟩ := bind_eq_ok h
      have hcell := arenaCell_of_get hget
      simp only [U32.cast_Usize_val_eq, hi] at hcell
      cases Option.some.inj hcell
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact ⟨hw, .refl _, hw.zero_denotes hqs⟩
  | param i =>
    cases hr with
    | @param _ p _ hi hp =>
      rw [Kernel.verified_level_subst.substitute.eq_def] at h
      simp only [lift, bind_ok] at h
      obtain ⟨node, hget, h⟩ := bind_eq_ok h
      have hcell := arenaCell_of_get hget
      simp only [U32.cast_Usize_val_eq, hi] at hcell
      cases Option.some.inj hcell
      simp only [Aeneas.Std.bind_assoc] at h
      obtain ⟨found, hlook, h⟩ := bind_eq_ok h
      have hlook' := lookup_spec (by rw [hpEq]; exact hlen) hlook
      rw [hpEq, ← hp, selected_getElem hps hlen i] at hlook'
      subst found
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact ⟨hw, .refl _, hargs i⟩
  | succ ra ih =>
    cases hr with
    | succ hi hra =>
      rw [Kernel.verified_level_subst.substitute.eq_def] at h
      simp only [lift, bind_ok] at h
      obtain ⟨node, hget, h⟩ := bind_eq_ok h
      have hcell := arenaCell_of_get hget
      simp only [U32.cast_Usize_val_eq, hi] at hcell
      cases Option.some.inj hcell
      simp only [Aeneas.Std.bind_assoc] at h
      obtain ⟨⟨o, source1, hints1⟩, hsub, h⟩ := bind_eq_ok h
      cases o with
      | none => simp at h
      | some a' =>
        obtain ⟨hw1, hext1, ha'⟩ := ih hw hargs hsub hra
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        obtain ⟨⟨o2, source2, hints2⟩, hint, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        cases Result.ok_injective h
        obtain ⟨hw2, hext2, hcell2⟩ := intern_spec hw1 hint
        obtain ⟨ra', hra', hEq⟩ := ha'
        refine ⟨hw2, hext1.trans hext2, .succ ra', .succ hcell2 (hra'.mono hext2), ?_⟩
        change (Level.succ (⟦ra⟧ : Level ps.length)){σ} = ⟦.succ ra'⟧
        rw [Level.inst_succ, hEq]
        rfl
  | max ra rb ih₁ ih₂ =>
    cases hr with
    | @max _ left right _ _ hi hra hrb =>
      rw [Kernel.verified_level_subst.substitute.eq_def] at h
      simp only [lift, bind_ok] at h
      obtain ⟨node, hget, h⟩ := bind_eq_ok h
      have hcell := arenaCell_of_get hget
      simp only [U32.cast_Usize_val_eq, hi] at hcell
      cases Option.some.inj hcell
      simp only [bind_ok] at h
      change (do
        let (o1, source1, hints1) ← Kernel.verified_level_subst.substitute source hints left params args
        match o1 with
        | none => ok (none, source1, hints1)
        | some a => do
          let (o2, source2, hints2) ← Kernel.verified_level_subst.substitute source1 hints1 right params args
          match o2 with
          | none => ok (none, source2, hints2)
          | some b => Kernel.verified_level_store.make_max source2 hints2 a b) = ok (some res, source', hints') at h
      obtain ⟨⟨o1, source1, hints1⟩, hsub1, h⟩ := bind_eq_ok h
      cases o1 with
      | none => simp at h
      | some a' =>
        obtain ⟨hw1, hext1, ha'⟩ := ih₁ hw hargs hsub1 hra
        obtain ⟨⟨o2, source2, hints2⟩, hsub2, h⟩ := bind_eq_ok h
        cases o2 with
        | none => simp at h
        | some b' =>
          have hargs1 : ∀ i : Fin ps.length,
              UnivDenotes (arenaCell source1) qs hqs (args.val[i.val]'(by omega)) (σ i) :=
            fun i => (hargs i).mono hext1
          obtain ⟨hw2, hext2, hb'⟩ := ih₂ hw1 hargs1 hsub2 (hrb.mono hext1)
          obtain ⟨hw3, hext3, hm⟩ := make_max_spec hw2 (ha'.mono hext2) hb' h
          exact ⟨hw3, (hext1.trans hext2).trans hext3, hm⟩
  | imax ra rb ih₁ ih₂ =>
    cases hr with
    | @imax _ left right _ _ hi hra hrb =>
      rw [Kernel.verified_level_subst.substitute.eq_def] at h
      simp only [lift, bind_ok] at h
      obtain ⟨node, hget, h⟩ := bind_eq_ok h
      have hcell := arenaCell_of_get hget
      simp only [U32.cast_Usize_val_eq, hi] at hcell
      cases Option.some.inj hcell
      simp only [bind_ok] at h
      change (do
        let (o1, source1, hints1) ← Kernel.verified_level_subst.substitute source hints left params args
        match o1 with
        | none => ok (none, source1, hints1)
        | some a => do
          let (o2, source2, hints2) ← Kernel.verified_level_subst.substitute source1 hints1 right params args
          match o2 with
          | none => ok (none, source2, hints2)
          | some b => Kernel.verified_level_store.make_imax source2 hints2 a b) = ok (some res, source', hints') at h
      obtain ⟨⟨o1, source1, hints1⟩, hsub1, h⟩ := bind_eq_ok h
      cases o1 with
      | none => simp at h
      | some a' =>
        obtain ⟨hw1, hext1, ha'⟩ := ih₁ hw hargs hsub1 hra
        obtain ⟨⟨o2, source2, hints2⟩, hsub2, h⟩ := bind_eq_ok h
        cases o2 with
        | none => simp at h
        | some b' =>
          have hargs1 : ∀ i : Fin ps.length,
              UnivDenotes (arenaCell source1) qs hqs (args.val[i.val]'(by omega)) (σ i) :=
            fun i => (hargs i).mono hext1
          obtain ⟨hw2, hext2, hb'⟩ := ih₂ hw1 hargs1 hsub2 (hrb.mono hext1)
          obtain ⟨hw3, hext3, hm⟩ := make_imax_spec hw2 (ha'.mono hext2) hb' h
          exact ⟨hw3, (hext1.trans hext2).trans hext3, hm⟩

/-- `term.Universes.subst_level` commutes with `Metalean.Level.inst` and preserves `LevelArenaWF`. -/
theorem universes_subst_level_spec {u0 u1 : Kernel.term.Universes}
    {ps qs : List U32} {hps : ps.Nodup} {hqs : qs.Nodup}
    {params args : Slice U32} (hpEq : params.val = ps)
    {σ : Param ps.length → Level qs.length}
    {l res : U32} {lv : Level ps.length}
    (hw : LevelArenaWF u0.levels)
    (hargs : ∀ (i : Fin ps.length) (hi : i.val < args.val.length),
      UnivDenotes (arenaCell u0.levels) qs hqs (args.val[i.val]'hi) (σ i))
    (hl : UnivDenotes (arenaCell u0.levels) ps hps l lv)
    (h : Kernel.term.Universes.subst_level u0 l params args = ok (res, u1)) :
    LevelArenaWF u1.levels ∧
    ArenaExtends u0.levels u1.levels ∧
    UnivDenotes (arenaCell u1.levels) qs hqs res (lv{σ}) := by
  unfold Kernel.term.Universes.subst_level at h
  dsimp only at h
  split at h
  · next hlenEq =>
    have hlen : ps.length = args.val.length := by
      rw [← hpEq]
      simpa [Slice.len] using congrArg UScalar.val hlenEq
    obtain ⟨⟨o, a', m'⟩, hsub, h⟩ := bind_eq_ok h
    cases o with
    | none => simp [core.option.Option.expect] at h
    | some idx =>
      change (do
        let i1 ← core.option.Option.expect (some idx) (toStr "universe substitution exhausted its representation")
        ok (i1, { levels := a', map := m' })) = ok (res, u1) at h
      simp only [core.option.Option.expect, ofOption, bind_ok] at h
      cases Result.ok_injective h
      exact substitute_spec hpEq hlen hw (fun i => hargs i (by omega)) hl hsub
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h

end Leap.Refinement.Levels
