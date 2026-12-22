import Layered.Terms.MetaInline

/-!
# Term Metadata (`scope_backend.rs`: `Storage::meta_of`, `Storage::node`)

`Storage::meta_of` computes a new cell's metadata from its children's metadata, read back through
`Storage::meta_at`. Under `TermStoreOK` it is exact for the term the node decodes to, and a cell it
marks not polymorphic mentions only closed levels; `Terms::node` keeps `TermStoreOK`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

private theorem meta_child {s : scope_backend.Storage} {a : U32} {m : scope_backend.Meta}
    (h : scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call s a =
      ok m) : scope_backend.Storage.meta_at s a = ok m := h

/-- `Storage::meta_of` (`scope_backend.rs`): a new cell's metadata is exact for the term
the node decodes to over the existing cells. -/
theorem meta_of_exact {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool}
    {m : scope_backend.Meta} {raw : RawTerm} (hok : TermStoreOK L s)
    (h : scope_backend.Storage.meta_of s node leaf = ok (some m))
    (hr : RawOfNode (termCell s) node raw) : MetaExact m raw := by
  unfold scope_backend.Storage.meta_of at h
  cases node <;> simp only [RawOfNode] at hr
  case Bound i =>
    subst hr
    obtain ⟨lo, hlo, h⟩ := bind_eq_ok h
    have hlv : lo.val = (RawTerm.bound i.val).looseBound := variable_bound_val hlo
    split at h
    · rename_i hi
      have hi' : i.val < 64 := hi
      obtain ⟨mk, hmk, h⟩ := bind_eq_ok h
      obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      refine meta_new_exact hm' hlv (fun _ k => ?_) rfl
      rw [u64_shl_one hi' hmk, Nat.testBit_two_pow]
      simp only [RawTerm.Occurs, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    · obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact meta_new_exact hm' hlv (MaskP.all _) rfl
  case Free i =>
    subst hr
    simp only [lift, bind_ok] at h
    split at h
    · rename_i val hval
      obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      refine exact_of_default hm' ?_ ?_ val ?_
      · rfl
      · intro _ h; exact h
      have := U32.checked_add_bv_spec i 1#u32
      rw [hval] at this
      obtain ⟨_, hv, _⟩ := this
      exact hv
    · cases Result.ok_injective h
  case App a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine meta_combine_exact hm' (hok.exact (meta_child ha1) ha)
      (hok.exact (meta_child hb1) hb) (by simp [RawTerm.looseBound])
      (fun _ => by simp [RawTerm.Occurs]) ?_
    rw [max_free_val hi, hok.free (meta_child ha1) ha,
      hok.free (meta_child hb1) hb]
    rfl
  case Lam a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine meta_combine_exact hm' (hok.exact (meta_child ha1) ha)
      (hok.exact (meta_child hb1) hb) (by simp [RawTerm.looseBound])
      (fun _ => by simp [RawTerm.Occurs]) ?_
    rw [max_free_val hi, hok.free (meta_child ha1) ha,
      hok.free (meta_child hb1) hb]
    rfl
  case Pi a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine meta_combine_exact hm' (hok.exact (meta_child ha1) ha)
      (hok.exact (meta_child hb1) hb) (by simp [RawTerm.looseBound])
      (fun _ => by simp [RawTerm.Occurs]) ?_
    rw [max_free_val hi, hok.free (meta_child ha1) ha,
      hok.free (meta_child hb1) hb]
    rfl
  case Let a v b =>
    obtain ⟨ra, rv, rb, rfl, ha, hv, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    have ea := hok.exact (meta_child ha1) ha
    have ev := hok.exact (meta_child hv1) hv
    have eb := hok.exact (meta_child hb1) hb
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
    obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
    obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
    obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
    obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
    obtain ⟨i10, hi10, h⟩ := bind_eq_ok h
    obtain ⟨i11, hi11, h⟩ := bind_eq_ok h
    have hl : i3.val = (RawTerm.letE ra rv rb).looseBound := by
      rw [let_bound_val hi3, ea.loose_ok hi, ev.loose_ok hi1, eb.loose_ok hi2]
      rfl
    have hmk : MaskP i9 (RawTerm.letE ra rv rb).Occurs :=
      (union_maskP hi9 (union_maskP hi6 (ea.mask_ok hi4) (ev.mask_ok hi5))
        (under_maskP hi8 (eb.mask_ok hi7))).congr (fun _ => by simp [RawTerm.Occurs, or_assoc])
    have hfree : i11.val = (RawTerm.letE ra rv rb).freeBound := by
      rw [max_free_val hi11, max_free_val hi10, ea.free, ev.free, eb.free]
      rfl
    split at h
    · obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact meta_new_exact hm' hl hmk hfree
    · split at h
      · obtain ⟨m', hm', h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact meta_new_exact hm' hl hmk hfree
      · obtain ⟨m', hm', h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact meta_new_exact hm' hl hmk hfree
  case Proj n i a =>
    obtain ⟨ra, rfl, ha⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (hok.exact (meta_child ha1) ha).congr rfl rfl (fun _ => Iff.rfl)
  case Nat k =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine exact_of_default hm' ?_ ?_ _ ?_
    · rfl
    · intro _ h; exact h
    · exact (meta_default_spec hm').2.2.2
  case Str t | ByteArray t =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine exact_of_default hm' ?_ ?_ _ ?_
    · rfl
    · intro _ h; exact h
    · exact (meta_default_spec hm').2.2.2
  case «Sort» l =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine (exact_of_default hm' ?_ ?_ _ ?_).withPoly leaf
    · rfl
    · intro _ h; exact h
    · exact (meta_default_spec hm').2.2.2
  case Const n us =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine (exact_of_default hm' ?_ ?_ _ ?_).withPoly leaf
    · rfl
    · intro _ h; exact h
    · exact (meta_default_spec hm').2.2.2


/-- `Storage::meta_of`: a new cell not marked polymorphic mentions only closed levels, given that
the caller marks a leaf mentioning an open level as polymorphic. -/
theorem meta_of_poly {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {m : scope_backend.Meta} {raw : RawTerm}
    (hok : TermStoreOK L s)
    (hleaf : leaf = false → NodeLevelsOK (LevelClosedA (arenaCell L)) node)
    (h : scope_backend.Storage.meta_of s node leaf = ok (some m))
    (hr : RawOfNode (termCell s) node raw) :
    m.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L)) := by
  intro hp
  unfold scope_backend.Storage.meta_of at h
  cases node <;> simp only [RawOfNode] at hr
  case Bound i => subst hr; trivial
  case Free i => subst hr; trivial
  case Nat k => subst hr; trivial
  case Str t | ByteArray t => subst hr; trivial
  case «Sort» l =>
    subst hr
    obtain ⟨m', _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hleaf hp
  case Const n us =>
    subst hr
    obtain ⟨m', _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hleaf hp
  case App a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [meta_combine_poly hm', Bool.or_eq_false_iff] at hp
    exact ⟨hok.poly (meta_child ha1) ha hp.1, hok.poly (meta_child hb1) hb hp.2⟩
  case Lam a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [meta_combine_poly hm', Bool.or_eq_false_iff] at hp
    exact ⟨hok.poly (meta_child ha1) ha hp.1, hok.poly (meta_child hb1) hb hp.2⟩
  case Pi a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [meta_combine_poly hm', Bool.or_eq_false_iff] at hp
    exact ⟨hok.poly (meta_child ha1) ha hp.1, hok.poly (meta_child hb1) hb hp.2⟩
  case Let a v b =>
    obtain ⟨ra, rv, rb, rfl, ha, hv, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    iterate 12 obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rw [meta_new_poly hm'] at hp; cases hp
    · rename_i ha0
      split at h
      · obtain ⟨m', hm', h⟩ := bind_eq_ok h
        cases Result.ok_injective h; rw [meta_new_poly hm'] at hp; cases hp
      · rename_i hv0
        obtain ⟨m', hm', h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        rw [meta_new_poly hm'] at hp
        exact ⟨hok.poly (meta_child ha1) ha (by simpa using ha0),
          hok.poly (meta_child hv1) hv (by simpa using hv0),
          hok.poly (meta_child hb1) hb hp⟩
  case Proj n i a =>
    obtain ⟨ra, rfl, ha⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hok.poly (raw := ra) (meta_child ha1) ha hp


/-! ### `TermStoreOK` is kept by `Terms::node` -/

theorem free_variable_ok {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {var i : U32} (hok : TermStoreOK L s)
    (h : scope_backend.Storage.free_variable s var = ok (some i, s')) :
    TermStoreOK L s' ∧ TermArenasExtend s s' := by
  obtain ⟨hwf', hx, hf, -⟩ := free_variable_spec hok.store h
  rcases free_variable_meta (L := L) hok.store hok.tailBase h with rfl | ⟨hk, hlen, hi, -, hcell⟩
  · exact ⟨hok, hx⟩
  · refine ⟨hok.push_cell (hshape := hk.shape) (hend := hk.tailEnd hok.freeBounds.tailEnd) (hbl := hk.baseLen) hwf' hx hlen hi hf trivial trivial hk.bounds hk.older
      (fun hne => by rw [hlen]; exact hk.base hne) (fun p raw hp hr => ?_), hx⟩
    simp only [RawOfNode] at hr
    subst hr
    exact hcell p hp

private theorem node_tail_ok {L : verified_arena.Arena level_ast.Univ} {S2 s' : scope_backend.Storage}
    {index i : U32} {uh : Bool} {hash : U64} (hS : TermStoreOK L S2)
    (h : (if uh = true then
            do
            let i1 ← lift (UScalar.cast .U32 hash)
            let th ← scope_backend.TermHints.insert S2.hints i1 index
            ok (some index, { S2 with hints := th })
          else ok (some index, S2)) = ok (some i, s')) : TermStoreOK L s' := by
  split at h
  · simp only [lift, bind_ok] at h
    obtain ⟨th, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hS.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · cases Result.ok_injective h
    exact hS

/-- `Storage::node` (`scope_backend.rs`): a written cell keeps `TermStoreOK`, given that its levels
are in `L` and a leaf it does not mark polymorphic mentions only closed levels. -/
theorem storage_node_ok {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {node : expr_ast.Node} {leaf uh : Bool} {i : U32} (hok : TermStoreOK L s)
    (hleaf : leaf = false → NodeLevelsOK (LevelClosedA (arenaCell L)) node)
    (hin : NodeLevelsOK (fun l => l.val < arenaLen L) node)
    (h : scope_backend.Storage.node s node leaf uh = ok (some i, s')) :
    TermStoreOK L s' ∧ TermArenasExtend s s' := by
  obtain ⟨-, hx, -⟩ := storage_node_spec hok.store h
  refine ⟨?_, hx⟩
  have hwf := hok.store
  unfold scope_backend.Storage.node at h
  split at h
  · exact (free_variable_ok hok h).1
  · obtain ⟨len, hlen, h1⟩ := bind_eq_ok h
    have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    split at h2
    · rename_i hbt
      subst hbt
      have hcb : NodeChildrenBefore node (termLen s) := by
        have := children_before_spec hb
        rw [hlenv] at this
        exact this
      obtain ⟨hash, -, h3⟩ := bind_eq_ok h2
      obtain ⟨sm, hsm, h4⟩ := bind_eq_ok h3
      cases sm with
      | inr p =>
        have hp : p.2 = s := by
          rcases ite_ok hsm with ⟨-, hsm⟩ | ⟨-, hsm⟩
          · obtain ⟨ib, -, hsm⟩ := bind_eq_ok hsm
            obtain ⟨o, -, hsm⟩ := bind_eq_ok hsm
            cases o with
            | none => cases Result.ok_injective hsm
            | some id => cases Sum.inr.inj (Result.ok_injective hsm); rfl
          · cases Result.ok_injective hsm
        cases Result.ok_injective h4
        have hp' : s' = s := hp
        rw [hp']
        exact hok
      | inl _ =>
        dsimp only at h4
        obtain ⟨⟨o, self1⟩, hti, h5⟩ := bind_eq_ok h4
        have hpr := try_push_inline_spec hwf hti
        obtain ⟨s1, hs1, h6⟩ := bind_eq_ok h5
        obtain ⟨raw0, hraw0⟩ := rawOfNode_exists hcb hok.decodes
        cases o with
        | none =>
          cases (hpr : self1 = s)
          obtain ⟨⟨o1, self2⟩, hslow, hs1'⟩ := bind_eq_ok hs1
          cases o1 with
          | none =>
            cases Result.ok_injective hs1'
            cases Result.ok_injective h6
          | some val =>
            cases Result.ok_injective hs1'
            refine node_tail_ok ?_ h6
            unfold scope_backend.Storage.push_node_slow at hslow
            obtain ⟨om, hom, hslow'⟩ := bind_eq_ok hslow
            cases om with
            | none => cases (Prod.mk.inj (Result.ok_injective hslow')).1
            | some mt =>
              simp only at hslow'
              obtain ⟨hwf', hx', hf', hlen', hi', -⟩ := pack_and_push_spec hwf hslow'
              obtain ⟨hk, -⟩ := pack_and_push_meta (L := L) hwf hok.tailBase hraw0 (meta_of_exact hok hom hraw0)
                (meta_of_poly hok hleaf hom hraw0) hslow'
              exact hok.push_cell (hshape := hk.shape) (hend := hk.tailEnd hok.freeBounds.tailEnd) (hbl := hk.baseLen) hwf' hx' hlen' hi' hf' hcb hin hk.bounds hk.older
                (fun hne => by rw [hlen']; exact hk.base hne)
                (fun p raw hp hr => (pack_and_push_meta hwf hok.tailBase hr (meta_of_exact hok hom hr)
                  (meta_of_poly hok hleaf hom hr) hslow').2 p hp)
        | some res =>
          cases res with
          | none =>
            cases Result.ok_injective hs1
            cases Result.ok_injective h6
          | some val =>
            cases Result.ok_injective hs1
            refine node_tail_ok ?_ h6
            obtain ⟨hwf', hx', hf', hlen', hi', -⟩ := hpr
            obtain ⟨hk, -⟩ := try_push_inline_meta hok hraw0 hleaf hti
            exact hok.push_cell (hshape := hk.shape) (hend := hk.tailEnd hok.freeBounds.tailEnd) (hbl := hk.baseLen) hwf' hx' hlen' hi' hf' hcb hin hk.bounds hk.older
              (fun hne => by rw [hlen']; exact hk.base hne)
              (fun p raw hp hr => (try_push_inline_meta hok hr hleaf hti).2 p hp)
    · cases Result.ok_injective h2

/-- `Terms::node` keeps `TermStoreOK`, and the new handle decodes to the expected raw term. -/
theorem terms_node_ok {t t' : term.Terms} {node : expr_ast.Node} {i : U32} {r : RawTerm}
    (hok : TermStoreOK t.u.levels t.scope) (hr : RawOfNode (termCell t.scope) node r)
    (h : term.Terms.node t node = ok (i, t')) :
    TermStoreOK t'.u.levels t'.scope ∧ TermArenasExtend t.scope t'.scope ∧ t'.u = t.u ∧
      RawTermDenotes (termCell t'.scope) i r := by
  obtain ⟨-, hx, hu, hraw⟩ := node_raw hok.store hr h
  refine ⟨?_, hx, hu, hraw⟩
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨i', hi', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi'
  | some j =>
    simp only [core.option.Option.expect] at hi'
    cases Result.ok_injective hi'
    unfold scope_backend.Storage.construct at hc
    obtain ⟨len, hlen, hc⟩ := bind_eq_ok hc
    obtain ⟨b, hb, hc⟩ := bind_eq_ok hc
    split at hc
    · rename_i hbt
      obtain ⟨leaf, hleaf, hc⟩ := bind_eq_ok hc
      have hin := levels_before_true (hbt ▸ hb)
      rw [arena_len_of_bounded hok.levelsWF.bounded hlen] at hin
      exact (storage_node_ok hok (fun hf => parameters_false (hf ▸ hleaf)) hin hc).1
    · cases Result.ok_injective hc


end Layered.Terms
