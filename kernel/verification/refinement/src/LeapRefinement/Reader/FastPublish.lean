module

public import LeapRefinement.Reader.FastFrame

/-! # Length and counter preservation at a fast publication -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Fast

open Aeneas Aeneas.Std Kernel Counter Leap.Refinement.Fixpoint

/-- The postcondition preserves the sparse and undo fields and records
whether the observed expression lengths require a counter increment. -/
def RecordPost (s : parse.Input) (dense : Bool) (dc : parse.DecimalCounter) (buf : String)
    (o : Reply) (t : parse.Input) (dc' : parse.DecimalCounter) (buf' : String) : Prop :=
  Boundary t dense dc' ∧ Frame s t ∧
    match o with
    | none => t = s ∧ dc' = dc ∧ buf' = buf
    | some _ => One Published s t ∧
        (if L t.exprs = L s.exprs then dc' = dc else dc.bump = .ok dc')

variable {m r : parse.IndexMap} {s t : parse.Input} {dc dc' : parse.DecimalCounter}
  {dense : Bool} {buf buf' : String} {p : Bytes × Bool}

theorem Stable.refl (m : parse.IndexMap) : Stable m m := ⟨le_rfl, rfl, rfl⟩

private theorem fixed (eq : r = m) : Stable m r := eq ▸ Stable.refl m

theorem Frame.refl (s : parse.Input) : Frame s s :=
  ⟨Stable.refl _, Stable.refl _, Stable.refl _⟩

theorem miss (b : Boundary s dense dc) : RecordPost s dense dc buf none s dc buf :=
  ⟨b, Frame.refl s, rfl, rfl, rfl⟩

private theorem publication (w : System.Platform.numBits = 64) (b : Bounded m)
    (room : L m < Usize.max) (nil : m.sparse.contents.entries = [])
    {v : Std.U32} (push : m.push_fresh v = .ok r) : Published m r := by
  have clear := clear_of_empty nil
  exact ⟨room, nil, fun _ => get_absent w b clear, ⟨v, push⟩, (push_value w b room clear push).2.1⟩

private theorem via_fresh (w : System.Platform.numBits = 64) (b : Bounded m)
    (h : ViaFresh m r) : Published m r := by
  obtain ⟨_, _, _, _, num, fresh, push⟩ := h
  exact publication w b (fresh_natural w b num fresh).1 (fresh_absent w b fresh).1 push

theorem via_other (w : System.Platform.numBits = 64) (live : Live s)
    (h : One ViaFresh s t) : One Published s t := by
  rcases h with ⟨ex, ns, lv⟩ | ⟨lv, ns, ex⟩ | ⟨ns, lv, ex⟩
  · exact .inl ⟨via_fresh w live.2.2 ex, ns, lv⟩
  · exact .inr (.inl ⟨via_fresh w live.2.1 lv, ns, ex⟩)
  · exact .inr (.inr ⟨via_fresh w live.1 ns, lv, ex⟩)

/-- The compound dispatch checks sparse emptiness. Its successful counter
match rules out saturation even though this push bypasses fresh. -/
theorem via_compound (w : System.Platform.numBits = 64) (b : Boundary s true dc)
    {more : Bool} (push : ∃ v, s.exprs.push_fresh v = .ok t.exprs)
    (hit : ∃ a c, dc.match_digits a = .ok (some (), c) ∨
      dc.match_with_brace_eol a = .ok (some more, c)) : Published s.exprs t.exprs := by
  obtain ⟨a, c, matchEq⟩ := hit
  have room := match_room w b.1.2.2 b.2.2.tracks (c := a) (c' := c)
    (matchEq.imp_right (fun h => ⟨more, h⟩))
  obtain ⟨_, pub⟩ := push
  exact publication w b.1.2.2 room (List.isEmpty_iff.mp b.2.1.symm) pub

private theorem after (w : System.Platform.numBits = 64) (b : Bounded m) (h : Published m r) :
    Bounded r ∧ Stable m r := by
  obtain ⟨room, nil, _, ⟨_, pub⟩, size⟩ := h
  obtain ⟨post, _, sp, undo⟩ := push_value w b room (clear_of_empty nil) pub
  exact ⟨post, by rw [size]; omega, sp, undo⟩

theorem after_one (w : System.Platform.numBits = 64) (live : Live s)
    (h : One Published s t) : Live t ∧ Frame s t := by
  obtain ⟨names, levels, exprs⟩ := live
  rcases h with ⟨pub, ns, lv⟩ | ⟨pub, ns, ex⟩ | ⟨pub, lv, ex⟩
  · obtain ⟨post, stable⟩ := after w exprs pub
    exact ⟨⟨ns.symm ▸ names, lv.symm ▸ levels, post⟩, fixed ns, fixed lv, stable⟩
  · obtain ⟨post, stable⟩ := after w levels pub
    exact ⟨⟨ns.symm ▸ names, post, ex.symm ▸ exprs⟩, fixed ns, stable, fixed ex⟩
  · obtain ⟨post, stable⟩ := after w names pub
    exact ⟨⟨post, lv.symm ▸ levels, ex.symm ▸ exprs⟩, stable, fixed lv, fixed ex⟩

theorem unchanged (w : System.Platform.numBits = 64) (b : Boundary s dense dc)
    (h : One Published s t) (same : L t.exprs = L s.exprs) :
    RecordPost s dense dc buf (some p) t dc buf' := by
  obtain ⟨live, frame⟩ := after_one w b.1 h
  exact ⟨⟨live, by rw [frame.2.2.2.1, b.2.1], b.2.2.1, b.2.2.2.trans same.symm⟩,
    frame, h, by rw [ite_eq_left same]⟩

theorem incremented (w : System.Platform.numBits = 64) (b : Boundary s dense dc)
    (h : One Published s t) (diff : L t.exprs ≠ L s.exprs) (run : dc.bump = .ok dc') :
    RecordPost s dense dc buf (some p) t dc' buf' := by
  obtain ⟨live, frame⟩ := after_one w b.1 h
  have ex : Published s.exprs t.exprs := by
    rcases h with ⟨pub, _⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq⟩
    · exact pub
    · exact (diff (congrArg L eq)).elim
    · exact (diff (congrArg L eq)).elim
  have counts := counts_succ b.2.2 ex.1 ex.2.2.2.2 run
  exact ⟨⟨live, by rw [frame.2.2.2.1, b.2.1], counts⟩, frame, h, by rwa [ite_eq_right diff]⟩

end LeapRefinement.Reader.IndexBounds.Fast
