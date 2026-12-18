module

public import KernelModel.Collections

/-!
# Sealed map layers

A `storage::Map` reads its private overlay, then a stack of sealed layers newest first, then its mapped
image. A layer maps a key to `some v` for a binding and to `none` for a removal, so as a lookup it has
type `K → Option (Option V)`. A read through the stack takes the newest layer that mentions the key
(`sealedLook`). Folding any adjacent run of layers into one table, newer bindings over older ones,
keeps every read (`sealedLook_congr_mid`), and so does sealing the private overlay as the newest layer
(`layeredLook_seal`). Neither depends on the number of layers or on when they are folded.

Listing the tables oldest first and keeping each binding that no newer table mentions lists every live
key once, with the value a read returns (`emit_mem`, `emit_nodup`).
-/

@[expose] public section

set_option autoImplicit false

open KernelModel

namespace Layered.Check

variable {K V : Type}

/-- The lookup of a sealed layer: `some none` records a removal. -/
abbrev LayerLook (K V : Type) := K → Option (Option V)

/-- A newer layer over an older one: the newer decides every key it mentions. -/
def over (newer older : LayerLook K V) : LayerLook K V := fun q => (newer q).or (older q)

/-- The empty layer. -/
def noLayer : LayerLook K V := fun _ => none

theorem over_noLayer (l : LayerLook K V) : over l noLayer = l := by
  funext q; simp [over, noLayer]

theorem noLayer_over (l : LayerLook K V) : over noLayer l = l := by
  funext q; simp [over, noLayer]

theorem over_assoc (a b c : LayerLook K V) : over a (over b c) = over (over a b) c := by
  funext q; simp [over, Option.or_assoc]

/-- The read through layers stored oldest first: the newest layer that mentions the key decides. -/
def sealedLook (ls : List (LayerLook K V)) : LayerLook K V :=
  ls.foldl (fun acc l => over l acc) noLayer

private theorem foldl_over (ls : List (LayerLook K V)) (init : LayerLook K V) :
    ls.foldl (fun acc l => over l acc) init = over (sealedLook ls) init := by
  induction ls generalizing init with
  | nil => simp [sealedLook, noLayer_over]
  | cons l ls ih =>
    simp only [List.foldl_cons, sealedLook] at ih ⊢
    rw [ih, ih (over l noLayer), over_noLayer, over_assoc]

@[simp] theorem sealedLook_nil : sealedLook ([] : List (LayerLook K V)) = noLayer := rfl

@[simp] theorem sealedLook_singleton (l : LayerLook K V) : sealedLook [l] = l := by
  simp [sealedLook, over_noLayer]

/-- The layers after a run are newer than it. -/
theorem sealedLook_append (ls ms : List (LayerLook K V)) :
    sealedLook (ls ++ ms) = over (sealedLook ms) (sealedLook ls) := by
  unfold sealedLook
  rw [List.foldl_append]
  exact foldl_over ms _

theorem sealedLook_cons (l : LayerLook K V) (ls : List (LayerLook K V)) :
    sealedLook (l :: ls) = over (sealedLook ls) l := by
  rw [← List.singleton_append, sealedLook_append, sealedLook_singleton]

theorem sealedLook_concat (ls : List (LayerLook K V)) (l : LayerLook K V) :
    sealedLook (ls ++ [l]) = over l (sealedLook ls) := by
  rw [sealedLook_append, sealedLook_singleton]

/-- Replacing a run of layers by any run that reads the same keeps the read of the whole stack. -/
theorem sealedLook_congr_mid (pre mid mid' post : List (LayerLook K V)) (h : sealedLook mid = sealedLook mid') :
    sealedLook (pre ++ mid ++ post) = sealedLook (pre ++ mid' ++ post) := by
  simp only [sealedLook_append, h]

/-- Merging two adjacent layers, the newer over the older, keeps the read of the stack. -/
theorem sealedLook_merge (pre post : List (LayerLook K V)) (older newer : LayerLook K V) :
    sealedLook (pre ++ [over newer older] ++ post) = sealedLook (pre ++ [older, newer] ++ post) :=
  sealedLook_congr_mid pre _ _ post (by simp [sealedLook_cons, noLayer_over])

/-- Folding a run of layers into one table keeps the read of the stack. -/
theorem sealedLook_fold (pre mid post : List (LayerLook K V)) :
    sealedLook (pre ++ [sealedLook mid] ++ post) = sealedLook (pre ++ mid ++ post) :=
  sealedLook_congr_mid pre _ _ post (sealedLook_singleton _)

/-- A map's read: the private overlay, then the sealed layers newest first, then the image. -/
def layeredLook (priv : LayerLook K V) (ls : List (LayerLook K V)) (img : K → Option V) (q : K) : Option V :=
  (over priv (sealedLook ls) q).getD (img q)

/-- Sealing the private overlay as the newest layer, with an empty overlay after it, keeps every read. -/
theorem layeredLook_seal (priv : LayerLook K V) (ls : List (LayerLook K V)) (img : K → Option V) :
    layeredLook noLayer (ls ++ [priv]) img = layeredLook priv ls img := by
  funext q
  simp only [layeredLook, sealedLook_concat, noLayer_over]

/-- Two stacks with the same read give the same map read. -/
theorem layeredLook_congr {priv : LayerLook K V} {ls ls' : List (LayerLook K V)} (h : sealedLook ls = sealedLook ls')
    (img : K → Option V) : layeredLook priv ls img = layeredLook priv ls' img := by
  funext q
  simp only [layeredLook, h]

/-! ### Private overlays -/

/-- The layer of local bindings. -/
def bindingLayer (loc : K → Option V) : LayerLook K V := fun q => (loc q).map some

/-- The layer of private removals. -/
def removalLayer (rem : K → Bool) : LayerLook K V := fun q => if rem q then some none else none

/-- The private overlay: local bindings over private removals. -/
def privLook (loc : K → Option V) (rem : K → Bool) : LayerLook K V := over (bindingLayer loc) (removalLayer rem)

/-- Applying the removals and then the local bindings to a table puts the private overlay over it. -/
theorem privLook_over (loc : K → Option V) (rem : K → Bool) (t : LayerLook K V) :
    over (bindingLayer loc) (over (removalLayer rem) t) = over (privLook loc rem) t :=
  over_assoc _ _ _

/-- The private overlay reads as `Map::get` does: a local binding, else a removal, else below. -/
theorem over_privLook (loc : K → Option V) (rem : K → Bool) (below : LayerLook K V) (q : K) :
    over (privLook loc rem) below q =
      match loc q with
      | some v => some (some v)
      | none => if rem q then some none else below q := by
  simp only [over, privLook, bindingLayer, removalLayer]
  cases loc q <;> cases rem q <;> rfl

/-! ### Tables as layers -/

variable [DecidableEq K]

/-- The value a finite map holds at a key. -/
def fmLook (m : FiniteMap K V) (k : K) : Option V :=
  (m.entries.find? (fun p => decide (p.1 = k))).map Prod.snd

theorem fmLook_erase (m : FiniteMap K V) (k : K) : fmLook (m.erase k) = Function.update (fmLook m) k none := by
  funext q
  by_cases hq : q = k
  · subst hq
    simp only [fmLook, FiniteMap.erase, Function.update_self]
    rw [List.find?_filter]
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro p _
      simp only [decide_eq_true_eq, ne_eq, not_and]
      intro h; exact h
  · rw [Function.update_of_ne hq]
    simp only [fmLook, FiniteMap.erase]
    rw [List.find?_filter]
    congr 2
    funext p
    by_cases hp : p.1 = q
    · simp [hp, hq]
    · simp [hp]

theorem fmLook_put (m : FiniteMap K V) (k : K) (v : V) :
    fmLook (m.put k v) = Function.update (fmLook m) k (some v) := by
  funext q
  simp only [fmLook, FiniteMap.put, List.find?_cons]
  by_cases hq : q = k
  · subst hq; simp
  · have hkq : ¬ k = q := fun e => hq e.symm
    simp only [hkq, decide_false, Function.update_of_ne hq]
    have := congrFun (fmLook_erase m k) q
    simp only [fmLook, Function.update_of_ne hq] at this
    exact this

theorem fmLook_eq_lookup (m : FiniteMap K V) : fmLook m = m.lookup := by
  funext k
  unfold fmLook FiniteMap.lookup
  congr 2
  funext p
  by_cases h : p.1 = k <;> simp [h]

/-- The read of an association list: its first binding of the key. -/
def listLook (es : List (K × V)) (q : K) : Option V :=
  (es.find? (fun p => decide (p.1 = q))).map Prod.snd

theorem fmLook_eq_listLook (m : KernelModel.FiniteMap K V) : fmLook m = listLook m.entries := rfl

theorem listLook_cons (e : K × V) (es : List (K × V)) (q : K) :
    listLook (e :: es) q = if e.1 = q then some e.2 else listLook es q := by
  unfold listLook
  by_cases h : e.1 = q <;> simp [h]

theorem listLook_eq_none {es : List (K × V)} {q : K} (h : q ∉ es.map Prod.fst) : listLook es q = none := by
  unfold listLook
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro p hp
    simp only [decide_eq_true_eq]
    intro e
    exact h (List.mem_map.mpr ⟨p, hp, e⟩)

theorem listLook_mem {es : List (K × V)} (hu : (es.map Prod.fst).Nodup) {q : K} {v : V} :
    listLook es q = some v ↔ (q, v) ∈ es := by
  induction es with
  | nil => simp [listLook]
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at hu
    rw [listLook_cons, List.mem_cons]
    by_cases h : e.1 = q
    · subst h
      have hn : (e.1, v) ∉ es := fun hm => hu.1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
      obtain ⟨k, w⟩ := e
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · exact fun e => .inl e.symm
      · rintro (e | hm)
        · exact e.symm
        · exact absurd hm hn
    · simp only [h, ↓reduceIte, ih hu.2]
      constructor
      · exact .inr
      · rintro (e | hm)
        · exact absurd (congrArg Prod.fst e).symm h
        · exact hm

/-- Reordering an association list with distinct keys keeps its read. -/
theorem listLook_perm {l l' : List (K × V)} (hp : l.Perm l') (hu : (l.map Prod.fst).Nodup) :
    listLook l = listLook l' := by
  funext q
  have hu' : (l'.map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.mp hu
  apply Option.ext
  intro v
  rw [listLook_mem hu, listLook_mem hu']
  exact hp.mem_iff

omit [DecidableEq K] in
theorem mapOrder_nodup {S A : Type} (m : std.collections.hash.map.HashMap K V S A) :
    ((KernelModel.mapOrder m).map Prod.fst).Nodup :=
  ((KernelModel.mapOrder_perm m).map Prod.fst).nodup_iff.mpr m.contents.unique

/-- A hash map's iteration order reads as the map. -/
theorem listLook_mapOrder {S A : Type} (m : std.collections.hash.map.HashMap K V S A) :
    listLook (KernelModel.mapOrder m) = fmLook m.contents :=
  listLook_perm (KernelModel.mapOrder_perm m) (mapOrder_nodup m)

/-- Writing every binding of a table with distinct keys into another, in any order, puts it over the
other. -/
theorem putAll_over (es : List (K × Option V)) (hu : (es.map Prod.fst).Nodup)
    (acc : KernelModel.FiniteMap K (Option V)) :
    fmLook (es.foldl (fun m p => m.put p.1 p.2) acc) = over (listLook es) (fmLook acc) := by
  induction es generalizing acc with
  | nil => funext q; simp [over, listLook]
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at hu
    simp only [List.foldl_cons]
    rw [ih hu.2, fmLook_put]
    funext q
    simp only [over, listLook_cons]
    by_cases h : e.1 = q
    · subst h
      rw [listLook_eq_none hu.1]
      simp
    · rw [Function.update_of_ne (Ne.symm h)]
      simp [h]

theorem listLook_map_value {W : Type} (f : W → V) (es : List (K × W)) (q : K) :
    listLook (es.map (fun p => (p.1, f p.2))) q = (listLook es q).map f := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    rw [List.map_cons, listLook_cons, listLook_cons, ih]
    by_cases h : p.1 = q <;> simp [h]

/-- Iterating a hash map into a layer transforms the values and leaves unmentioned keys alone. -/
theorem putAll_mapOrder {S A W : Type} (m : std.collections.hash.map.HashMap K W S A)
    (f : W → Option V) (acc : KernelModel.FiniteMap K (Option V)) :
    fmLook ((KernelModel.mapOrder m).foldl (fun t p => t.put p.1 (f p.2)) acc) =
      over (fun q => (fmLook m.contents q).map f) (fmLook acc) := by
  have hu : (((KernelModel.mapOrder m).map (fun p => (p.1, f p.2))).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact mapOrder_nodup m
  have h := putAll_over _ hu acc
  rw [List.foldl_map] at h
  rw [h]
  congr 1
  funext q
  rw [listLook_map_value, listLook_mapOrder]

/-- The two passes of the private delta, removals first, then bindings. -/
theorem putDelta_over {S A : Type} (loc : std.collections.hash.map.HashMap K V S A)
    (rem : std.collections.hash.map.HashMap K Unit S A) (acc : KernelModel.FiniteMap K (Option V)) :
    fmLook ((KernelModel.mapOrder loc).foldl (fun t p => t.put p.1 (some p.2))
      ((KernelModel.mapOrder rem).foldl (fun t p => t.put p.1 none) acc)) =
      over (privLook (fmLook loc.contents) (fun q => (fmLook rem.contents q).isSome)) (fmLook acc) := by
  rw [putAll_mapOrder loc some, putAll_mapOrder rem (fun _ => none), ← privLook_over]
  have hr : (fun q => (fmLook rem.contents q).map (fun _ => (none : Option V))) =
      removalLayer (fun q => (fmLook rem.contents q).isSome) := by
    funext q
    unfold removalLayer
    exact (show ∀ x : Option Unit, x.map (fun _ => (none : Option V)) =
      (if x.isSome then some none else none) from fun x => by cases x <;> rfl) _
  rw [hr]
  rfl

/-! ### Enumeration -/

/-- Whether a newer table among `ts` mentions the key. -/
def shadowed (ts : List (List (K × Option V))) (q : K) : Bool :=
  (sealedLook (ts.map listLook) q).isSome

/-- The bindings of tables stored oldest first that no newer table mentions, removals left out. -/
def emit : List (List (K × Option V)) → List (K × V)
  | [] => []
  | t :: ts => t.filterMap (fun p => if shadowed ts p.1 then none else p.2.map (p.1, ·)) ++ emit ts

private theorem emit_head_mem {t : List (K × Option V)} (hu : (t.map Prod.fst).Nodup)
    (ts : List (List (K × Option V))) (q : K) (v : V) :
    (q, v) ∈ t.filterMap (fun p => if shadowed ts p.1 then none else p.2.map (p.1, ·)) ↔
      shadowed ts q = false ∧ listLook t q = some (some v) := by
  rw [List.mem_filterMap, listLook_mem hu]
  constructor
  · rintro ⟨⟨k, o⟩, hm, he⟩
    by_cases hs : shadowed ts k
    · simp [hs] at he
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at he
      cases o with
      | none => simp at he
      | some w =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨by simpa using hs, hm⟩
  · rintro ⟨hs, hm⟩
    exact ⟨(q, some v), hm, by simp [hs]⟩

/-- The listing holds exactly the live bindings of the stack. -/
theorem emit_mem (ts : List (List (K × Option V))) (hu : ∀ t ∈ ts, (t.map Prod.fst).Nodup) (q : K) (v : V) :
    (q, v) ∈ emit ts ↔ sealedLook (ts.map listLook) q = some (some v) := by
  induction ts with
  | nil => simp [emit, noLayer]
  | cons t ts ih =>
    simp only [List.forall_mem_cons] at hu
    rw [emit, List.mem_append, emit_head_mem hu.1, ih hu.2, List.map_cons, sealedLook_cons]
    simp only [shadowed, over]
    cases hs : sealedLook (ts.map listLook) q with
    | none => simp
    | some o => simp

omit [DecidableEq K] in
private theorem filterMap_keys_sublist {α : Type} (g : K × α → Option (K × V))
    (hg : ∀ p r, g p = some r → r.1 = p.1) :
    ∀ t : List (K × α), ((t.filterMap g).map Prod.fst).Sublist (t.map Prod.fst)
  | [] => by simp
  | p :: t => by
    cases h : g p with
    | none =>
      simp only [List.filterMap_cons, h, List.map_cons]
      exact (filterMap_keys_sublist g hg t).cons _
    | some r =>
      simp only [List.filterMap_cons, h, List.map_cons, hg p r h]
      exact (filterMap_keys_sublist g hg t).cons_cons _

private theorem emit_keep_key (ts : List (List (K × Option V))) (p : K × Option V) (r : K × V)
    (hr : (if shadowed ts p.1 then none else p.2.map (p.1, ·)) = some r) : r.1 = p.1 := by
  split at hr
  · simp at hr
  · cases h : p.2 with
    | none => simp [h] at hr
    | some w =>
      simp only [h, Option.map_some, Option.some.injEq] at hr
      subst hr
      rfl

/-- The listing names each key once. -/
theorem emit_nodup (ts : List (List (K × Option V))) (hu : ∀ t ∈ ts, (t.map Prod.fst).Nodup) :
    ((emit ts).map Prod.fst).Nodup := by
  induction ts with
  | nil => simp [emit]
  | cons t ts ih =>
    simp only [List.forall_mem_cons] at hu
    rw [emit, List.map_append, List.nodup_append]
    refine ⟨?_, ih hu.2, ?_⟩
    · exact (filterMap_keys_sublist _ (emit_keep_key ts) t).nodup hu.1
    · intro a ha b hb hab
      obtain ⟨p, hm, hpa⟩ := List.mem_map.mp ha
      obtain ⟨p', hm', hpb⟩ := List.mem_map.mp hb
      have h1 := ((emit_head_mem hu.1 ts p.1 p.2).mp hm).1
      have h2 := (emit_mem ts hu.2 p'.1 p'.2).mp hm'
      have hk : p'.1 = p.1 := hpb.trans (hab.symm.trans hpa.symm)
      rw [hk] at h2
      simp [shadowed, h2] at h1

end Layered.Check
