module

public import LeapRefinement.Reader.CounterValid
public import LeapRefinement.Reader.IndexFresh

/-! # Frames for the fast index reader -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Fast

open Aeneas Aeneas.Std Kernel Counter Leap.Refinement.Fixpoint

abbrev Bytes := Slice Std.U8
abbrev Reply := Option (Bytes × Bool)

def Live (s : parse.Input) : Prop :=
  Bounded s.names ∧ Bounded s.levels ∧ Bounded s.exprs

/-- The dense dispatch flag and decimal register describe the expression map
at the start of each attempt, independently of the wrapping line count. -/
def Boundary (s : parse.Input) (dense : Bool) (dc : parse.DecimalCounter) : Prop :=
  Live s ∧ dense = s.exprs.sparse.contents.entries.isEmpty ∧ Counts s.exprs dc

def Stable (m r : parse.IndexMap) : Prop :=
  L m ≤ L r ∧ r.sparse = m.sparse ∧ r.undo = m.undo

def Frame (s t : parse.Input) : Prop :=
  Stable s.names t.names ∧ Stable s.levels t.levels ∧ Stable s.exprs t.exprs

def One (P : parse.IndexMap → parse.IndexMap → Prop) (s t : parse.Input) : Prop :=
  (P s.exprs t.exprs ∧ t.names = s.names ∧ t.levels = s.levels) ∨
  (P s.levels t.levels ∧ t.names = s.names ∧ t.exprs = s.exprs) ∨
  (P s.names t.names ∧ t.levels = s.levels ∧ t.exprs = s.exprs)

/-- The existential cursor read bounds the identifier checked by fresh.
Its position in the input block is outside this map-level projection. -/
def ViaFresh (m r : parse.IndexMap) : Prop :=
  ∃ (c c' : ingest.Exact) (n : Std.U64) (v : Std.U32),
    c.natural = .ok (some n, c') ∧ m.fresh n = .ok (some ()) ∧ m.push_fresh v = .ok r

/-- A push with strict room and an absent boundary key grows the map by one. -/
def Published (m r : parse.IndexMap) : Prop :=
  L m < Usize.max ∧ m.sparse.contents.entries = [] ∧
  (∀ n : Std.U64, n.val = L m → m.get (.Small n) = .ok none) ∧
  (∃ v, m.push_fresh v = .ok r) ∧ L r = L m + 1

/-- Reading a name component can set a view flag, leaving all index maps intact. -/
theorem read_part {s t : parse.Input} {part : Str}
    (hit : parse.views.Input.read_name_part s part = .ok t) :
    t.names = s.names ∧ t.levels = s.levels ∧ t.exprs = s.exprs := by
  rw [parse.views.Input.read_name_part] at hit
  obtain ⟨_, _, h⟩ := bind_eq_ok hit
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b <;> cases Result.ok_injective h <;> exact ⟨rfl, rfl, rfl⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl⟩

/-- A direct return from the constant's level loop is a miss on the same input.
The other exit carries temporary cursor, stack and heap data. -/
theorem spill :
  ∀ s hints buf c tag nm stack count heap a b d x y z u o t,
    parse.Input.fast_line_other_loop s hints buf c tag nm stack count heap a b d x y z u =
      .ok (.inl (o, t)) → o = none ∧ t = s := by
  partial_induct Kernel.parse.Input.fast_line_other_loop
  intro _ ih s hints buf c tag nm stack count heap a b d x y z u o t h
  obtain ⟨⟨num, c1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have miss (p : ingest.Exact) (e : r = .inl (none, p)) : o = none ∧ t = s := by
    subst r
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  rcases num with _ | n
  · exact miss _ (Result.ok_injective hr).symm
  obtain ⟨level, _, hr⟩ := bind_eq_ok hr
  rcases level with _ | l
  · exact miss _ (Result.ok_injective hr).symm
  obtain ⟨⟨c2, st, len, v⟩, _, hr⟩ := bind_eq_ok hr
  obtain ⟨_, _, hr⟩ := bind_eq_ok hr
  obtain ⟨⟨close, c3⟩, _, hr⟩ := bind_eq_ok hr
  rcases close with _ | ⟨⟩
  case some =>
    cases Result.ok_injective hr
    cases Result.ok_injective h
  obtain ⟨_, _, hr⟩ := bind_eq_ok hr
  obtain ⟨⟨comma, c4⟩, _, hr⟩ := bind_eq_ok hr
  cases comma with
  | none => exact miss _ (Result.ok_injective hr).symm
  | some =>
    cases Result.ok_injective hr
    exact ih s hints buf c4 tag nm st len v a b d x y z u o t h

end LeapRefinement.Reader.IndexBounds.Fast
