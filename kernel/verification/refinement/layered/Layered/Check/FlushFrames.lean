import Layered.Check.FlushBinds
import Layered.Check.StorePool
import Layered.Check.ParseSoundness
import Layered.Check.InputBuilders
import Layered.Check.InstallFrame
import Layered.Check.CtorFieldsWF
import Layered.Check.CtorWorld
import Layered.Check.QuotientDeclareSound
import Layered.Check.InternName
import Layered.Check.ValidateAll
import Layered.Check.EnvOKSteps
import Layered.Check.NativeAuthorization
import Layered.Check.Scoping
import Layered.Terms.Abstract
import LeapRefinement.Models.Host

/-!
# The flush pipeline of an input

Snapshots for checking, the worker dispatch loop and `dispatch_batch`, the settlement of a batch in `settle_batch`, and the composed `check_queued` and `flush`: what each keeps of the input's environment, terms, views and stores, and the dispatch facts of every spawned worker handle (its private fork of the frozen terms and the store it was given, popped from the pool or seeded with the base verdicts). The worker's own check is not described here.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes termCell)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

private theorem classify_decl_meta_ok {d : env.Decl} {cls flags : U8} {hgt : U32}
    (h : env.classify_decl_meta d.kind = Result.ok (cls, flags, hgt)) :
    codeClass cls = classOf (some (declInfo d)) ∧
    (((flags &&& 1#u8) != 0#u8) = true) ∧
    ((((flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d)) := by
  unfold env.classify_decl_meta at h
  cases hk : d.kind with
  | Axiom =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Opaque =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Definition val hints =>
    rw [hk] at h; dsimp only at h
    cases hints with
    | Opaque =>
      dsimp only at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
    | Abbrev =>
      dsimp only at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hiEq : i = 8#u8 := (Result.ok_injective hi).symm
      subst hiEq
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
    | Regular rh =>
      dsimp only at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hiEq : i = 4#u8 := (Result.ok_injective hi).symm
      subst hiEq
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Constructor _ _ _ =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Recursor _ _ _ _ _ _ _ =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Inductive np ni ctors rec refl nst all res idx =>
    rw [hk] at h; dsimp only at h
    by_cases hni : ni = 0#usize
    · subst hni
      simp only [↓reduceIte] at h
      cases rec with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
        constructor
        · intro hbad; simp at hbad
        · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlen : alloc.vec.Vec.len ctors = 1#usize
        · simp only [hlen, ↓reduceIte, lift, bind_ok] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hclen : ctors.val.length = 1 := by
            have := congrArg UScalar.val hlen; simpa [alloc.vec.Vec.len] using this
          refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
          exact ⟨fun _ => ⟨np, ctors, refl, nst, all, res, idx, hk, hclen⟩, fun _ => by decide⟩
        · simp only [hlen, ↓reduceIte] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
          constructor
          · intro hbad; simp at hbad
          · rintro ⟨_, _, _, _, _, _, _, hbad, hclen⟩
            rw [hk] at hbad; cases hbad
            exact (hlen (UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hclen))).elim
    · simp only [hni, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad; exact (hni rfl).elim
  | Quot q =>
    rw [hk] at h; dsimp only at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsEq : ∀ (t : String), t.toByteArray.size ≤ U32.max →
        Str.Insts.CoreCmpPartialEqStr.eq s (toStr t) = Result.ok (decide (q = t)) := by
      intro t ht
      change Str.Insts.CoreCmpEq.partialEqInst.eq s (toStr t) = Result.ok (decide (q = t))
      rw [lawfulEq_str]
      congr 1; simp only [strOfString_eq_toStr hs ht]
    have h4 : ("lift").toByteArray.size ≤ U32.max := by
      have : ("lift").toByteArray.size = 4 := by decide
      rw [this]; scalar_tac
    have h3s : ("ind").toByteArray.size ≤ U32.max := by
      have : ("ind").toByteArray.size = 3 := by decide
      rw [this]; scalar_tac
    have h4c : ("ctor").toByteArray.size ≤ U32.max := by
      have : ("ctor").toByteArray.size = 4 := by decide
      rw [this]; scalar_tac
    rw [hsEq "lift" h4, bind_ok] at h
    by_cases h1 : q = "lift"
    · simp only [h1, decide_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨by simp only [codeClass, classOf, declInfo, hk, h1]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      rw [hsEq "ind" h3s, bind_ok] at h
      by_cases h2 : q = "ind"
      · simp only [h2, decide_true, ↓reduceIte] at h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨by simp only [codeClass, classOf, declInfo, hk, h2]; rfl, by decide, ?_⟩
        constructor
        · intro hbad; simp at hbad
        · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        rw [hsEq "ctor" h4c, bind_ok] at h
        by_cases h3 : q = "ctor"
        · simp only [h3, decide_true, ↓reduceIte] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨by simp only [codeClass, classOf, declInfo, hk, h3]; rfl, by decide, ?_⟩
          constructor
          · intro hbad; simp at hbad
          · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨by simp only [codeClass, classOf, declInfo, hk, h1, h2, h3, ↓reduceIte]; rfl, by decide, ?_⟩
          constructor
          · intro hbad; simp at hbad
          · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad

private theorem checking_tables_loop_ok (e : env.Environment) (n_names : Usize)
    (m : storage.Map U32 (alloc.sync.Arc env.Decl)) :
    ∀ (iter : std.collections.hash.map.Iter U32 (alloc.sync.Arc env.Decl))
      (dense dense' : alloc.vec.Vec (Option (alloc.sync.Arc env.Decl)))
      («meta» meta' : alloc.vec.Vec env.DeclMeta),
      (iter.remaining.map Prod.fst).Nodup →
      dense.val.length = n_names.val →
      «meta».val.length = n_names.val →
      (∀ (n : U32), n.val < n_names.val →
        (∀ d, (n, d) ∈ iter.remaining → dense.val[n.val]? = some none)) →
      (∀ (n : U32) (d : env.Decl), dense.val[n.val]? = some (some d) →
        ∃ dm, «meta».val[n.val]? = some dm ∧
          codeClass dm.«class» = classOf (some (declInfo d)) ∧
          (((dm.flags &&& 1#u8) != 0#u8) = true) ∧
          ((((dm.flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d))) →
      (∀ (n : U32), dense.val[n.val]? = some none →
        ∃ dm, «meta».val[n.val]? = some dm ∧
          codeClass dm.«class» = .Opaque ∧
          (((dm.flags &&& 1#u8) != 0#u8) = false) ∧
          (((dm.flags &&& 2#u8) != 0#u8) = false)) →
      env.Environment.checking_tables_loop iter e n_names dense «meta» m =
        Result.ok (dense', meta') →
      dense'.val.length = n_names.val ∧
      meta'.val.length = n_names.val ∧
      (∀ (n : U32), n.val < n_names.val →
        (∀ d, (n, d) ∈ iter.remaining → dense'.val[n.val]? = some (some d)) ∧
        ((∀ d, (n, d) ∉ iter.remaining) → dense'.val[n.val]? = dense.val[n.val]?)) ∧
      (∀ (n : U32) (d : env.Decl), dense'.val[n.val]? = some (some d) →
        ∃ dm, meta'.val[n.val]? = some dm ∧
          codeClass dm.«class» = classOf (some (declInfo d)) ∧
          (((dm.flags &&& 1#u8) != 0#u8) = true) ∧
          ((((dm.flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d))) ∧
      (∀ (n : U32), dense'.val[n.val]? = some none →
        ∃ dm, meta'.val[n.val]? = some dm ∧
          codeClass dm.«class» = .Opaque ∧
          (((dm.flags &&& 1#u8) != 0#u8) = false) ∧
          (((dm.flags &&& 2#u8) != 0#u8) = false)) := by
  partial_induct env.Environment.checking_tables_loop
  intro loop ih iter dense dense' «meta» meta' hnd hdlen hmlen hfresh hsome hnone h
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next at hnext
  cases hEnt : iter.remaining with
  | nil =>
    rw [hEnt] at hnext
    have hinj := Prod.mk.inj (Result.ok_injective hnext)
    cases hinj.1
    have hout := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := hout
    exact ⟨hdlen, hmlen, fun n _ => ⟨(fun _ hmem => by cases hmem), fun _ => rfl⟩, hsome, hnone⟩
  | cons hd tl =>
    rw [hEnt] at hnext hnd hfresh
    have hinj := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨rfl, rfl⟩ := hinj
    rcases hd with ⟨nm, decl⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hNotInTl : ∀ d, (nm, d) ∉ tl := fun d hmem =>
      hnd.1 (List.mem_map.mpr ⟨(nm, d), hmem, rfl⟩)
    simp only [lift, bind_ok] at h
    obtain ⟨⟨dense1, meta1⟩, hstep, h⟩ := bind_eq_ok h
    have hStepSpec :
        dense1.val.length = n_names.val ∧ meta1.val.length = n_names.val ∧
        (∀ (n : U32), n.val < n_names.val →
          if n = nm then dense1.val[n.val]? = some (some decl)
          else dense1.val[n.val]? = dense.val[n.val]?) ∧
        (∀ (n : U32) (d : env.Decl), dense1.val[n.val]? = some (some d) →
          ∃ dm, meta1.val[n.val]? = some dm ∧
            codeClass dm.«class» = classOf (some (declInfo d)) ∧
            (((dm.flags &&& 1#u8) != 0#u8) = true) ∧
            ((((dm.flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d))) ∧
        (∀ (n : U32), dense1.val[n.val]? = some none →
          ∃ dm, meta1.val[n.val]? = some dm ∧
            codeClass dm.«class» = .Opaque ∧
            (((dm.flags &&& 1#u8) != 0#u8) = false) ∧
            (((dm.flags &&& 2#u8) != 0#u8) = false)) := by
      split at hstep
      · rename_i hlt
        have hltVal : nm.val < n_names.val := by
          have : (UScalar.cast .Usize nm).val < n_names.val := hlt
          simpa [cast_usize_val] using this
        simp only [alloc.sync.Arc.deref, alloc.sync.Arc.clone] at hstep
        obtain ⟨⟨cls, flags, hgt⟩, hcls, hstep⟩ := bind_eq_ok hstep
        obtain ⟨⟨_, backM⟩, hmMut, hstep⟩ := bind_eq_ok hstep
        obtain ⟨⟨_, backD⟩, hdMut, hstep⟩ := bind_eq_ok hstep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep)
        have hmEq : (backM { «class» := cls, flags, height := hgt }).val =
            «meta».val.set nm.val { «class» := cls, flags, height := hgt } := by
          rw [alloc.vec.Vec.index_mut_slice_index] at hmMut
          unfold alloc.vec.Vec.index_mut_usize at hmMut
          obtain ⟨_, _, hmMut⟩ := bind_eq_ok hmMut
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hmMut)
          simp only [alloc.vec.Vec.set_val_eq, cast_usize_val]
        have hdEq : (backD (some decl)).val = dense.val.set nm.val (some decl) := by
          rw [alloc.vec.Vec.index_mut_slice_index] at hdMut
          unfold alloc.vec.Vec.index_mut_usize at hdMut
          obtain ⟨_, _, hdMut⟩ := bind_eq_ok hdMut
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hdMut)
          simp only [alloc.vec.Vec.set_val_eq, cast_usize_val]
        obtain ⟨hcc, hpr, hnr⟩ := classify_decl_meta_ok hcls
        refine ⟨by rw [hdEq, List.length_set, hdlen], by rw [hmEq, List.length_set, hmlen], ?_, ?_, ?_⟩
        · intro n hn
          by_cases hne : n = nm
          · subst hne
            simp only [↓reduceIte, hdEq, List.getElem?_set_self (by rw [hdlen]; exact hn)]
          · have hnv : nm.val ≠ n.val := fun h0 => hne (UScalar.eq_of_val_eq h0.symm)
            simp only [hne, ↓reduceIte, hdEq, List.getElem?_set_ne hnv]
        · intro n d hdAt
          by_cases hne : n = nm
          · subst hne
            rw [hdEq, List.getElem?_set_self (by rw [hdlen]; exact hltVal)] at hdAt
            cases Option.some.inj (Option.some.inj hdAt)
            exact ⟨{ «class» := cls, flags, height := hgt },
              by rw [hmEq, List.getElem?_set_self (by rw [hmlen]; exact hltVal)], hcc, hpr, hnr⟩
          · have hnv : nm.val ≠ n.val := fun h0 => hne (UScalar.eq_of_val_eq h0.symm)
            rw [hdEq, List.getElem?_set_ne hnv] at hdAt
            obtain ⟨dm, hdm, h1, h2, h3⟩ := hsome n d hdAt
            exact ⟨dm, by rw [hmEq, List.getElem?_set_ne hnv]; exact hdm, h1, h2, h3⟩
        · intro n hdAt
          by_cases hne : n = nm
          · subst hne
            rw [hdEq, List.getElem?_set_self (by omega)] at hdAt
            cases hdAt
          · have hnv : nm.val ≠ n.val := fun h0 => hne (UScalar.eq_of_val_eq h0.symm)
            rw [hdEq, List.getElem?_set_ne hnv] at hdAt
            obtain ⟨dm, hdm, h1, h2, h3⟩ := hnone n hdAt
            exact ⟨dm, by rw [hmEq, List.getElem?_set_ne hnv]; exact hdm, h1, h2, h3⟩
      · rename_i hge
        have hgeVal : ¬ nm.val < n_names.val := by
          intro hlt; exact hge (by simpa [cast_usize_val] using hlt)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep)
        refine ⟨hdlen, hmlen, ?_, hsome, hnone⟩
        intro n hn
        have hne : n ≠ nm := fun h0 => hgeVal (h0 ▸ hn)
        simp [hne]
    obtain ⟨hd1len, hm1len, h1at, h1some, h1none⟩ := hStepSpec
    have hfresh1 : ∀ (n : U32), n.val < n_names.val →
        ∀ d, (n, d) ∈ tl → dense1.val[n.val]? = some none := by
      intro n hn d hmem
      have hne : n ≠ nm := fun h0 => hNotInTl d (h0 ▸ hmem)
      have h0 := h1at n hn
      simp only [hne, ↓reduceIte] at h0
      rw [h0]
      exact hfresh n hn d (List.mem_cons_of_mem _ hmem)
    obtain ⟨hd'len, hm'len, h'at, h'some, h'none⟩ :=
      ih ⟨tl⟩ dense1 dense' meta1 meta' hnd.2 hd1len hm1len hfresh1 h1some h1none h
    refine ⟨hd'len, hm'len, fun n hn => ⟨?_, ?_⟩, h'some, h'none⟩
    · intro d hmem
      rcases List.mem_cons.mp hmem with heq | hmemTl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have h2 := (h'at n hn).2 hNotInTl
        have h1 := h1at n hn
        simp only [↓reduceIte] at h1
        exact h2.trans h1
      · exact (h'at n hn).1 d hmemTl
    · intro hnot
      have hne : n ≠ nm := fun h0 => hnot decl (by subst h0; exact List.mem_cons_self)
      have hnotTl : ∀ d, (n, d) ∉ tl := fun d hmem => hnot d (List.mem_cons_of_mem _ hmem)
      have h2 := (h'at n hn).2 hnotTl
      have h1 := h1at n hn
      simp only [hne, ↓reduceIte] at h1
      exact h2.trans h1

/-- `env.Environment.checking_tables` produces a `CheckingCache` satisfying all `EnvRows` table
invariants (`dense`, `metaAbsent`, `metaClass`, `metaNonrec`, `metaPresent`). -/
theorem checking_tables_envRows {ev : env.Environment} {rows : U32 → Option env.Decl}
    {cc : alloc.sync.Arc env.CheckingCache}
    (hE : EnvRows ev rows) (hNamed : ∀ n d, rows n = some d → n.val < arenaLen ev.names)
    (hNWF : ArenaWF ev.names)
    (h : env.Environment.checking_tables ev = Result.ok cc) :
    (∀ ds, (alloc.sync.Arc.deref cc).dense_decls = some ds →
      ∀ n : U32, (ds.val[n.val]?).join = rows n) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ n : U32, ms.val[n.val]? = none → rows n = none) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ (n : U32) m, ms.val[n.val]? = some m → codeClass m.«class» = classOf ((rows n).map declInfo)) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 2#u8) != 0#u8) = true ↔ NonrecRow (rows n))) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 1#u8) != 0#u8) = true ↔ (rows n).isSome)) := by
  unfold env.Environment.checking_tables at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold storage.Map.is_local_only at hb
  have hbEq : b = core.option.Option.is_none (alloc.sync.Arc.deref ev.decls).flat :=
    (Result.ok_injective hb).symm
  obtain ⟨⟨dd, dm⟩, hpair, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
    exact ⟨(fun _ h0 => by cases h0), (fun _ h0 => by cases h0), (fun _ h0 => by cases h0),
      (fun _ h0 => by cases h0), (fun _ h0 => by cases h0)⟩
  | true =>
    simp only [↓reduceIte] at hpair
    have hFlatNone : (alloc.sync.Arc.deref ev.decls).flat = none := by
      cases hf : (alloc.sync.Arc.deref ev.decls).flat with
      | none => rfl
      | some _ => rw [hf] at hbEq; cases hbEq
    obtain ⟨n_names, hn_names, hpair⟩ := bind_eq_ok hpair
    have hnLen : n_names.val = arenaLen ev.names := arena_len_of_bounded hNWF.bounded hn_names
    obtain ⟨dense0, hdense0, hpair⟩ := bind_eq_ok hpair
    obtain ⟨dm0, hdm0, hpair⟩ := bind_eq_ok hpair
    obtain ⟨meta0, hmeta0, hpair⟩ := bind_eq_ok hpair
    obtain ⟨iter, hiter, hpair⟩ := bind_eq_ok hpair
    obtain ⟨⟨dense1, meta1⟩, hloop, hpair⟩ := bind_eq_ok hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
    have hd0Val : dense0.val = List.replicate n_names.val none := by
      have hsp := alloc.vec.from_elem_spec
        (core.option.Option.Insts.CoreCloneClone (core.clone.CloneArc env.Decl)) none n_names rfl
      rw [hdense0, WP.spec_ok] at hsp; exact hsp.1
    have hm0Val : meta0.val = List.replicate n_names.val dm0 := by
      have hsp := alloc.vec.from_elem_spec env.DeclMeta.Insts.CoreCloneClone dm0 n_names rfl
      rw [hmeta0, WP.spec_ok] at hsp; exact hsp.1
    have hdm0Eq : dm0 = { «class» := 0#u8, flags := 0#u8, height := 0#u32 } := by
      unfold env.DeclMeta.Insts.CoreDefaultDefault.default at hdm0
      exact (Result.ok_injective hdm0).symm
    have hIterSpec : iter.remaining.Perm (alloc.sync.Arc.deref ev.decls).«local».contents.entries ∧
        (iter.remaining.map Prod.fst).Nodup := by
      unfold storage.Map.local_entries at hiter
      simp only [alloc.sync.Arc.deref] at hFlatNone ⊢
      rw [hFlatNone] at hiter
      simp only [core.option.Option.is_none, Option.isNone, massert, ↓reduceIte, bind_ok] at hiter
      unfold std.collections.hash.map.HashMap.iter at hiter
      cases Result.ok_injective hiter
      have hp := KernelModel.mapOrder_perm (alloc.sync.Arc.deref ev.decls).«local»
      exact ⟨hp, (hp.map Prod.fst).nodup_iff.mpr (alloc.sync.Arc.deref ev.decls).«local».contents.unique⟩
    have hRowsMem : ∀ (n : U32) (d : env.Decl), (n, d) ∈ iter.remaining ↔ rows n = some d := by
      intro n d
      have hmap := hE.map n
      unfold Leap.EndStatement.lookupDeclInMap storage.Map.get at hmap
      simp only [alloc.sync.Arc.deref] at hFlatNone hmap
      rw [hFlatNone] at hmap
      unfold std.collections.hash.map.HashMap.get at hmap
      rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩] at hmap
      have hlu : Option.map Prod.snd (List.find? (fun x => decide (x.1 = n)) ev.decls.«local».contents.entries) = rows n := by
        simp only [id, bind_ok] at hmap
        split at hmap
        · rename_i heq
          simp only [core.option.Option.is_none] at hmap
          convert heq.trans (Result.ok_injective hmap) using 3
          exact congrArg (@decide _) (Subsingleton.elim _ _)
        · convert Result.ok_injective hmap using 3
          exact congrArg (@decide _) (Subsingleton.elim _ _)
      rw [← hlu, hIterSpec.1.mem_iff]
      have huniq := (alloc.sync.Arc.deref ev.decls).«local».contents.unique
      simp only [alloc.sync.Arc.deref] at huniq ⊢
      constructor
      · intro hmem
        have hfind : ∃ p, ev.decls.«local».contents.entries.find? (fun p => decide (p.1 = n)) = some p := by
          cases hf : ev.decls.«local».contents.entries.find? (fun p => decide (p.1 = n)) with
          | none =>
            have hfa := List.find?_eq_none.mp hf (n, d) hmem
            simp at hfa
          | some p => exact ⟨p, rfl⟩
        obtain ⟨p, hp⟩ := hfind
        have hpMem : p ∈ ev.decls.«local».contents.entries := List.mem_of_find?_eq_some hp
        have hpFst : p.1 = n := of_decide_eq_true (by simpa using List.find?_some hp)
        have hpeq : p = (n, d) := by
          obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hpMem
          obtain ⟨j, hj, hdj⟩ := List.getElem_of_mem hmem
          have hij : i = j := by
            have hInj := (List.Nodup.getElem_inj_iff huniq (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).mp
            apply hInj
            simp only [List.getElem_map, hpi, hdj, hpFst]
          subst hij; rw [← hpi, hdj]
        rw [hp, hpeq]; rfl
      · intro hl
        cases hf : ev.decls.«local».contents.entries.find? (fun p => decide (p.1 = n)) with
        | none => rw [hf] at hl; cases hl
        | some p =>
          rw [hf] at hl
          have hps : p.2 = d := Option.some.inj hl
          have hpf : p.1 = n := of_decide_eq_true (by simpa using List.find?_some hf)
          have hpeq : p = (n, d) := Prod.ext hpf hps
          rw [← hpeq]; exact List.mem_of_find?_eq_some hf
    obtain ⟨hd1len, hm1len, hd1at, h1some, h1none⟩ :=
      checking_tables_loop_ok ev n_names (alloc.sync.Arc.deref ev.decls) iter dense0 dense1 meta0 meta1
        hIterSpec.2 (by rw [hd0Val, List.length_replicate]) (by rw [hm0Val, List.length_replicate])
        (fun n hn _ _ => by rw [hd0Val, List.getElem?_replicate]; simp [hn])
        (fun n d h0 => by rw [hd0Val, List.getElem?_replicate] at h0; split at h0 <;> cases h0)
        (fun n h0 => by
          have hn : n.val < n_names.val := by
            rw [hd0Val, List.getElem?_replicate] at h0
            split at h0
            · assumption
            · cases h0
          refine ⟨dm0, by rw [hm0Val, List.getElem?_replicate]; simp [hn], ?_, ?_, ?_⟩
          · rw [hdm0Eq]; rfl
          · rw [hdm0Eq]; decide
          · rw [hdm0Eq]; decide)
        hloop
    have hdJoin : ∀ n : U32, (dense1.val[n.val]?).join = rows n := by
      intro n
      cases hr : rows n with
      | none =>
        by_cases hn : n.val < n_names.val
        · have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hm => by
            rw [hRowsMem n d, hr] at hm; cases hm
          rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]
          simp [hn]
        · rw [List.getElem?_eq_none (by omega)]; rfl
      | some d =>
        have hn : n.val < n_names.val := by rw [hnLen]; exact hNamed n d hr
        rw [(hd1at n hn).1 d ((hRowsMem n d).mpr hr)]; rfl
    refine ⟨fun ds hds n => by cases Option.some.inj hds; exact hdJoin n,
      fun ms hms n hnone => by
        cases Option.some.inj hms
        have hge : n_names.val ≤ n.val := by
          by_contra hlt; rw [List.getElem?_eq_getElem (by omega)] at hnone; cases hnone
        cases hr : rows n with
        | none => rfl
        | some d =>
          have := hNamed n d hr; omega,
      fun ms hms n m hm => by
        cases Option.some.inj hms
        have hn : n.val < n_names.val := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
        cases hr : rows n with
        | none =>
          have hdNone : dense1.val[n.val]? = some none := by
            have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hmem => by
              rw [hRowsMem n d, hr] at hmem; cases hmem
            rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]; simp [hn]
          obtain ⟨dm', hdm', hcc, _, _⟩ := h1none n hdNone
          rw [hm] at hdm'; cases Option.some.inj hdm'; exact hcc
        | some d =>
          have hdSome : dense1.val[n.val]? = some (some d) :=
            (hd1at n hn).1 d ((hRowsMem n d).mpr hr)
          obtain ⟨dm', hdm', hcc, _, _⟩ := h1some n d hdSome
          rw [hm] at hdm'; cases Option.some.inj hdm'; exact hcc,
      fun ms hms n m hm => by
        cases Option.some.inj hms
        have hn : n.val < n_names.val := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
        cases hr : rows n with
        | none =>
          have hdNone : dense1.val[n.val]? = some none := by
            have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hmem => by
              rw [hRowsMem n d, hr] at hmem; cases hmem
            rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]; simp [hn]
          obtain ⟨dm', hdm', _, _, hnr⟩ := h1none n hdNone
          rw [hm] at hdm'; cases Option.some.inj hdm'
          simp [hnr, NonrecRow]
        | some d =>
          have hdSome : dense1.val[n.val]? = some (some d) :=
            (hd1at n hn).1 d ((hRowsMem n d).mpr hr)
          obtain ⟨dm', hdm', _, _, hnr⟩ := h1some n d hdSome
          rw [hm] at hdm'; cases Option.some.inj hdm'; exact hnr,
      fun ms hms n m hm => by
        cases Option.some.inj hms
        have hn : n.val < n_names.val := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
        cases hr : rows n with
        | none =>
          have hdNone : dense1.val[n.val]? = some none := by
            have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hmem => by
              rw [hRowsMem n d, hr] at hmem; cases hmem
            rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]; simp [hn]
          obtain ⟨dm', hdm', _, hpr, _⟩ := h1none n hdNone
          rw [hm] at hdm'; cases Option.some.inj hdm'
          simp [hpr]
        | some d =>
          have hdSome : dense1.val[n.val]? = some (some d) :=
            (hd1at n hn).1 d ((hRowsMem n d).mpr hr)
          obtain ⟨dm', hdm', _, hpr, _⟩ := h1some n d hdSome
          rw [hm] at hdm'; cases Option.some.inj hdm'
          simp [hpr]⟩

/-- `env.Environment.retire_snapshot` preserves `decls`, `name_map`, `name_intern`,
`checking_cache`, `ArenaWF`, `arenaLen`, `arenaCell names`, `arenaCell name_keys`,
and `FlushNameTablesOK`. -/
theorem retire_snapshot_framing {ev ev' : env.Environment} {lease : env.SnapshotLease}
    (h : env.Environment.retire_snapshot ev lease = Result.ok ev') :
    ev'.decls = ev.decls ∧
    ev'.name_map = ev.name_map ∧
    ev'.name_intern = ev.name_intern ∧
    ev'.checking_cache = ev.checking_cache ∧
    ev'.names.base = ev.names.base ∧
    ev'.name_keys.base = ev.name_keys.base ∧
    arenaLen ev'.names = arenaLen ev.names ∧
    arenaLen ev'.name_keys = arenaLen ev.name_keys ∧
    (∀ k, arenaCell ev'.names k = arenaCell ev.names k) ∧
    (∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) := by
  unfold env.Environment.retire_snapshot at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hnb, _, hln, hcn⟩ := arena_retire_ok ha
  obtain ⟨hkb, _, hlk, hck⟩ := arena_retire_ok ha1
  exact ⟨rfl, rfl, rfl, rfl, hnb, hkb, hln, hlk, hcn, hck⟩

/-- A fresh worker store clones the native verdicts in the supplied image. -/
theorem pooled_fresh_frame {image : alloc.sync.Arc (nbe.Known × NativeVerdicts)} {s : nbe.Store}
    (run : nbe.Store.pooled none image = Result.ok s) :
    ∃ prior, s = { prior with seed := some image } ∧
      ∃ hm, std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone core.clone.CloneU32
        core.clone.CloneBool rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal
        image.2 = Result.ok hm ∧ nbe.Store.with_verdicts image.1 hm = Result.ok prior := by
  unfold nbe.Store.pooled at run
  obtain ⟨prior, init, run⟩ := bind_eq_ok run
  refine ⟨prior, (Result.ok_injective run).symm, ?_⟩
  simp only [core.option.Option.unwrap_or_else,
    nbe.Store.pooled.closure.Insts.CoreOpsFunctionFnOnceTupleStore.call_once,
    lift, alloc.sync.Arc.deref, bind_ok] at init
  exact bind_eq_ok init

/-- The selected store carries the input's seed, whether it came from the pool or
was freshly allocated with a clone of the image verdicts. -/
theorem pooled_store_frame {inp rest : parse.Input} {s : nbe.Store} (h : inp.pooled_store = Result.ok (s, rest)) :
    rest = { inp with stores := rest.stores } ∧ rest.stores.val = inp.stores.val.dropLast ∧
      ∃ prior, s = { prior with seed := some inp.base_verdicts } ∧
      (prior ∈ inp.stores.val ∨ ∃ hm, std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone core.clone.CloneU32
        core.clone.CloneBool rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal
        inp.base_verdicts.2 = Result.ok hm ∧ nbe.Store.with_verdicts inp.base_verdicts.1 hm = Result.ok prior) := by
  unfold parse.Input.pooled_store at h
  obtain ⟨⟨o, v⟩, hpop, h⟩ := bind_eq_ok h
  obtain ⟨hv, ho⟩ := vec_pop_last hpop
  obtain ⟨_, cloned, h⟩ := bind_eq_ok h
  cases Result.ok_injective cloned
  obtain ⟨_, pooled, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨rfl, hv, ?_⟩
  cases o with
  | none =>
    obtain ⟨prior, eq, fresh⟩ := pooled_fresh_frame pooled
    exact ⟨prior, eq, .inr fresh⟩
  | some st =>
    simp only [nbe.Store.pooled, core.option.Option.unwrap_or_else, bind_ok] at pooled
    exact ⟨st, (Result.ok_injective pooled).symm, .inl (List.mem_of_getLast? ho.symm)⟩

end Layered.Check
