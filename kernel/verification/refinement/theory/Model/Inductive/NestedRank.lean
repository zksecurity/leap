module

public import Model.Inductive.NestedSlots

/-!
# Descent at selected positions of a nested family
-/

@[expose] public section

namespace Model.Nested
open Metalean Leap.EndStatement
open Leap.SessionTheory (DExpr SessionHead)
open Leap.SessionTheory.Nested

/-- The own-prefix check uses the semantic parameters, including when a
wrapper or binder annotation distinguishes two discovery keys. -/
def NoOwnPrefix (sibs : List Name) (ds : List (Tree SessionHead)) : Prop :=
  ∀ d ∈ ds, ∀ sib ∈ sibs, ∀ ls xs, d.erase.spine = (.const (.name sib) ls, xs) →
    xs.length < ds.length → xs ≠ (ds.take xs.length).map Tree.erase

theorem noOwnPrefix_iff {sibs : List Name} {ds : List (Tree SessionHead)} :
    NoOwnPrefix sibs ds ↔
      ∀ param ∈ ds.map Tree.erase,
        match param.spine with
        | (.const (.name sib) _, pfx) =>
            sib ∈ sibs → pfx.length < (ds.map Tree.erase).length →
            pfx ≠ (ds.map Tree.erase).take pfx.length
        | _ => True := by
  constructor
  · intro h p hp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    split
    · rename_i sib ls xs he
      simpa only [List.length_map, List.map_take] using
        (fun hs => h d hd sib hs ls xs he)
    · trivial
  · intro h d hd sib hs ls xs he lt
    have hg := h d.erase (List.mem_map_of_mem hd)
    rw [he] at hg
    simpa only [List.map_take] using hg hs (by simpa using lt)

/-- Every ordinary edge in the projected queue still reads the actual
private ordinal. Distinct groups need not have distinct erasures. -/
theorem ordinary_decrease {reg : Copies} {outss : List (List (Tree SessionHead))} {p : Nat}
    {G : Type} {group : Fin reg.length → G} {nested pos : G → Nat}
    (check : ∀ i j, nested (group i) = 0 → nested (group j) = 0 → group i ≠ group j →
      ∀ ct ∈ outss[p + i.val]?.getD [],
        ct.erase.Mentions (fun hd => hd = .priv j.val) (fun _ _ => False) →
        pos (group j) < pos (group i))
    {i j : Fin reg.length} (hi : nested (group i) = 0) (hj : nested (group j) = 0)
    (hne : group i ≠ group j)
    (h : MentionsPriv (outss.map (List.map Tree.erase)) p i.val j.val) :
    pos (group j) < pos (group i) := by
  obtain ⟨ct, hm, hc⟩ := h
  rw [List.getElem?_map] at hm
  cases hs : outss[p + i.val]? with
  | none => simp [hs] at hm
  | some body =>
    rw [hs] at hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    exact check i j hi hj hne t (by simpa [hs] using ht) hc

/-- Only the single peeled head can escape the descent check. The domains
of leading binders and every spine argument remain in its scope. -/
theorem outside_of_ne {m : Option SessionHead} {hd : SessionHead} (hne : m ≠ some hd) :
    ∀ e : DExpr SessionHead, e.Mentions (fun h => h = hd) (fun _ _ => False) →
      Model.DExpr.MentionsOutsidePeeledHead m hd e
  | .pi d b, h => h.elim Or.inl (fun hb => Or.inr (outside_of_ne hne b hb))
  | .app _ _, h | .bound _, h | .sort _, h | .const _ _, h | .lam _ _, h | .letE _ _ _, h
  | .proj _ _ _, h | .natLit _, h | .strLit _, h | .byteArrayLit _, h => by
    unfold Model.DExpr.MentionsOutsidePeeledHead
    have hs := Model.DExpr.mentions_spine _ h
    generalize DExpr.spine _ = sp at hs ⊢
    obtain ⟨head, args⟩ := sp
    rcases hs with hh | hh
    · left
      split
      · change _ = hd at hh
        rw [hh, ite_eq_right hne]
      · exact hh
    · exact Or.inr hh

variable {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (p : Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c))

def sourceHead (b : BlockDecl) {n : Nat} : Fin b.types.length ⊕ Fin n → SessionHead
  | .inl s => .name (primNamesFn b s)
  | .inr τ => .priv τ.val

/-- Recover the installing target from the source head at the exact
constructor and written field. Only primary names need a uniqueness check. -/
theorem source_exit {rs : List Row} (lay : BlockLayoutPos P.rows b syn rs)
    {ct dom : DExpr SessionHead}
    (hc : syn.outss[b.types.length + a.val]?.bind (·[c.val]?) = some ct)
    (hd : Model.DExpr.piDomainAt ct (written bev a c p).val = some dom)
    {t : Fin b.types.length ⊕ Fin syn.registry.length}
    (hh : Model.DExpr.peeledHead dom = some (sourceHead b t)) :
    ∃ idx, syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
      (written bev a c p) = .recursive t idx := by
  obtain ⟨t', idx, he, ht⟩ := installed_field_exit_of_peeledHead lay bev a
    (c.cast (bev.dims_aux_ctors a)) (written bev a c p) hc hd hh (by
      cases t with
      | inl s => exact .inl ⟨s, rfl⟩
      | inr τ => exact .inr ⟨τ, rfl⟩)
  have eq : t = t' := by
    cases t <;> cases t' <;> simp only [sourceHead, reduceCtorEq, SessionHead.name.injEq,
      SessionHead.priv.injEq] at ht
    · exact congrArg Sum.inl (primNamesFn_inj bev.primNames_nodup ht)
    · exact congrArg Sum.inr (Fin.ext ht)
  exact ⟨idx, eq.symm ▸ he⟩

/-- Compare the two peeled heads at a written field. The recorded exit
chooses the template, and the specialized head supplies the candidate ordinal. -/
def checkedHead {n : Nat} (b : BlockDecl) (reg : Copies)
    (key : Fin b.types.length ⊕ Fin n → Option (Key SessionHead Name))
    (ex : FieldExitT b.types.length n) (source dom : DExpr SessionHead) : Option SessionHead :=
  match ex, Model.DExpr.peeledHead dom with
  | .recursive t _, some (.priv j) =>
    if h : j < reg.length then
      if Model.DExpr.peeledHead source = some (sourceHead b t) ∧ key t = some reg[j].key
      then some (.priv j) else none
    else none
  | _, _ => none

theorem checkedHead_spec {n : Nat} {reg : Copies}
    {key : Fin b.types.length ⊕ Fin n → Option (Key SessionHead Name)}
    {ex : FieldExitT b.types.length n} {source dom : DExpr SessionHead} {j : Fin reg.length}
    (h : checkedHead b reg key ex source dom = some (.priv j.val)) :
    Model.DExpr.peeledHead dom = some (.priv j.val) ∧
      ∃ t idx, ex = .recursive t idx ∧ Model.DExpr.peeledHead source = some (sourceHead b t) ∧
        key t = some reg[j].key := by
  unfold checkedHead at h
  split at h
  · rename_i t idx k hd
    split at h
    · split at h
      · rename_i hk
        have eq := SessionHead.priv.inj (Option.some.inj h)
        subst k
        exact ⟨hd, t, idx, rfl, hk.1, hk.2⟩
      · cases h
    · cases h
  · cases h

/-- A matching installed field and specialized head at the same written
position pass the comparison with the full target key. -/
theorem checkedHead_at {rs : List Row} (lay : BlockLayoutPos P.rows b syn rs)
    {reg ts : Copies} (he : ts.map Leap.SessionTheory.Nested.Entry.erase = syn.registry)
    {ls : List RawUniv} {ds : List (Tree SessionHead)}
    {fam : Fin b.types.length ⊕ Fin syn.registry.length → Fin reg.length}
    (hf : ∀ t, targetKey (primNamesFn b) (templateAt he) syn.universes ls ds t =
      some reg[fam t].key)
    {outss : List (List (DExpr SessionHead))} {np : Nat}
    {ct ct' source dom : DExpr SessionHead}
    (hc : syn.outss[b.types.length + a.val]?.bind (·[c.val]?) = some ct)
    (hc' : outss[np + (fam (.inr a)).val]?.bind (·[c.val]?) = some ct')
    (hd : Model.DExpr.piDomainAt ct (written bev a c p).val = some source)
    (hd' : Model.DExpr.piDomainAt ct' (written bev a c p).val = some dom)
    {t : Fin b.types.length ⊕ Fin syn.registry.length}
    (hs : Model.DExpr.peeledHead source = some (sourceHead b t))
    (hj : Model.DExpr.peeledHead dom = some (.priv (fam t).val)) :
    (outss[np + (fam (.inr a)).val]?.bind (·[c.val]?)).bind (fun body =>
      (Model.DExpr.piDomainAt body (written bev a c p).val).bind fun field =>
        checkedHead b reg (targetKey (primNamesFn b) (templateAt he) syn.universes ls ds)
          (syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
            (written bev a c p)) source field) = some (.priv (fam t).val) := by
  obtain ⟨idx, hex⟩ := source_exit bev a c p lay hc hd hs
  rw [hc', Option.bind_some, hd', Option.bind_some]
  unfold checkedHead
  rw [hex, hj]
  dsimp only
  rw [dite_eq_left (fam t).isLt]
  exact ite_eq_left (And.intro hs (hf t))

/-- The selected peeled head has an installing slot, or the edge has the
checked strict decrease from the family root. The specialized member
selects the domain and can belong to a different group from the root. -/
theorem decrease_or_slot
    {reg ts : Copies} {cat : Catalogue SessionHead Name} (v : Valid cat reg)
    (he : ts.map Leap.SessionTheory.Nested.Entry.erase = syn.registry)
    {ls : List RawUniv} {ds : List (Tree SessionHead)}
    {fam : Fin b.types.length ⊕ Fin syn.registry.length → Fin reg.length}
    (hf : ∀ t, targetKey (primNamesFn b) (templateAt he) syn.universes ls ds t =
      some reg[fam t].key)
    {rank : Fin reg.length → Nat} {rootRank : Nat} {source dom : DExpr SessionHead}
    (check : ∀ j : Fin reg.length, Model.DExpr.MentionsOutsidePeeledHead
      (checkedHead b reg (targetKey (primNamesFn b) (templateAt he) syn.universes ls ds)
        (syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
          (written bev a c p)) source dom) (.priv j.val) dom →
      rank j < rootRank)
    (j : Fin reg.length) (hm : dom.Mentions (fun hd => hd = .priv j.val) (fun _ _ => False)) :
    let cs := (blockSig P b syn bev).auxCtors a c
    let g := written bev a c p
    rank j < rootRank ∨
      (Model.DExpr.peeledHead dom = some (.priv j.val) ∧
        ∃ f : Fin cs.nIhs, f.val = ((installingCtor bev a c).recBefore g.val).length ∧
          cs.ihFieldPos f = p ∧ Model.DExpr.peeledHead source = some (sourceHead b (cs.ihTarget f)) ∧
          j = fam (cs.ihTarget f) ∧
          cs.ihArity f = (syn.args (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)) g).length) := by
  intro cs g
  let m := checkedHead b reg (targetKey (primNamesFn b) (templateAt he) syn.universes ls ds)
    (syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)) g) source dom
  by_cases h : m = some (.priv j.val)
  · obtain ⟨hh, t, idx, hex, hs, hk⟩ := checkedHead_spec (j := j) h
    have hj : j = fam t := Fin.ext (v.position (hi := j.isLt) (hj := (fam t).isLt)
      (Option.some.inj (hk.symm.trans (hf t))))
    obtain ⟨f, hf, hp, ht, ha⟩ := exit_slot bev a c p hex
    exact .inr ⟨hh, f, hf, hp, by rw [ht]; exact hs, hj.trans (congrArg fam ht.symm), ha⟩
  · exact .inl (check j (outside_of_ne h dom hm))

end Model.Nested
