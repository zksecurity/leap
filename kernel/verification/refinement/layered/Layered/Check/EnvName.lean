import Layered.Check.EnvOK

/-!
# Interning Names Keeps the Declarations

`Environment::name` (`env.rs:421-439`) writes only the name tables, and drops the checking tables
when it adds a name. The declaration map is untouched, so `EnvRows` carries over.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Check

/-- `ev'` has `ev`'s declarations, and its checking tables or none. -/
def DeclsKept (ev ev' : env.Environment) : Prop :=
  ev'.decls = ev.decls ∧ (ev'.checking_cache = ev.checking_cache ∨ ev'.checking_cache = none)

theorem DeclsKept.refl (ev : env.Environment) : DeclsKept ev ev := ⟨rfl, .inl rfl⟩

theorem DeclsKept.trans {a b c : env.Environment} (h1 : DeclsKept a b) (h2 : DeclsKept b c) :
    DeclsKept a c := by
  refine ⟨h2.1.trans h1.1, ?_⟩
  rcases h2.2 with h | h
  · rw [h]; exact h1.2
  · exact .inr h

theorem EnvRows.kept {ev ev' : env.Environment} {rows : U32 → Option env.Decl} (h : EnvRows ev rows)
    (hk : DeclsKept ev ev') : EnvRows ev' rows where
  map n := by rw [hk.1]; exact h.map n
  names := h.names
  dense c ds hc hd := by
    rcases hk.2 with e | e
    · rw [e] at hc; exact h.dense c ds hc hd
    · rw [e] at hc; cases hc
  metaAbsent c ms hc hm := by
    rcases hk.2 with e | e
    · rw [e] at hc; exact h.metaAbsent c ms hc hm
    · rw [e] at hc; cases hc
  metaClass c ms hc hm := by
    rcases hk.2 with e | e
    · rw [e] at hc; exact h.metaClass c ms hc hm
    · rw [e] at hc; cases hc
  metaNonrec c ms hc hm := by
    rcases hk.2 with e | e
    · rw [e] at hc; exact h.metaNonrec c ms hc hm
    · rw [e] at hc; cases hc
  metaPresent c ms hc hm := by
    rcases hk.2 with e | e
    · rw [e] at hc; exact h.metaPresent c ms hc hm
    · rw [e] at hc; cases hc

private theorem name_map_mut_kept {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
    (back m').decls = ev.decls ∧ (back m').checking_cache = none := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

theorem intern_name_kept {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (h : env.Environment.intern_name ev key = ok (n, ev')) : DeclsKept ev ev' := by
  unfold env.Environment.intern_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨e, back⟩, _, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, .inl rfl⟩
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      cases Result.ok_injective h
      cases key1 with
      | Root =>
        obtain ⟨rfl⟩ := Result.ok_injective hs
        exact ⟨rfl, .inl rfl⟩
      | Str pre part =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨key2, pre, part⟩ := t
      change (if pre = 0#u32 then _ else _) = ok (n, ev') at h
      split at h
      · iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨(name_map_mut_kept hnm m2).1, .inr (name_map_mut_kept hnm m2).2⟩
      · iterate 19 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨(name_map_mut_kept hnm m2).1, .inr (name_map_mut_kept hnm m2).2⟩

theorem name_loop_kept (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = ok res → DeclsKept ev res.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i res h
  dsimp only at h
  split at h
  · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨ev1, n1, start1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨i3, _, h⟩ := bind_eq_ok h
    have hk1 : DeclsKept ev ev1 := by
      cases s1 with
      | inr t =>
        cases Result.ok_injective hb
        split at hs1
        · cases Result.ok_injective hs1
        · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · cases Result.ok_injective hs1
          · cases Result.ok_injective hs1
            exact DeclsKept.refl _
      | inl _ =>
        obtain ⟨⟨ev2, n2⟩, hb2, hb⟩ := bind_eq_ok hb
        obtain ⟨start2, _, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb
        split at hb2
        · obtain ⟨s2, _, hb2⟩ := bind_eq_ok hb2
          obtain ⟨⟨n3, ev3⟩, hsn, hb2⟩ := bind_eq_ok hb2
          cases Result.ok_injective hb2
          unfold env.Environment.str_name at hsn
          obtain ⟨_, _, hsn⟩ := bind_eq_ok hsn
          exact intern_name_kept hsn
        · cases Result.ok_injective hb2
          exact DeclsKept.refl _
    exact hk1.trans (ih ev1 n1 start1 i3 res h)
  · cases Result.ok_injective h
    exact DeclsKept.refl _

theorem name_kept {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = ok (n, ev')) : DeclsKept ev ev' := by
  unfold env.Environment.name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact DeclsKept.refl _
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact name_loop_kept s bytes ev 0#u32 0#usize 0#usize (n, ev') h

end Layered.Check
