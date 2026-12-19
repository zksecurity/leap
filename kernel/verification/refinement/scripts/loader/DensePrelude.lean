theorem mapped_bytes_of_observe {m : flat.mapped.Mapped} {s : Slice U8} {b : Bool}
    (h : Kernel.flat.observe m = ok (s, b)) : m.bytes = ok s := by
  unfold Kernel.flat.observe flat.mapped.Mapped.read at h
  obtain ⟨x, hx, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).1 ▸ hx

local macro "dense_range" : tactic => `(tactic|
  (have hmb := mapped_bytes_of_observe ‹_›
   simp only [Kernel.storage.packed.DenseIndex.as_slice, Kernel.flat.Data.bytes, Kernel.flat.mapped_bytes, flat.mapped.Mapped.read,
     hmb, bind_ok, core.ops.range.Range.Insts.CoreCloneClone.clone, lift]
   simp [core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.subslice, bytemuck.cast_slice, bytesToU32,
     decode, bounded, show 4 ≤ Usize.max by scalar_tac, show 2 ≤ Usize.max by scalar_tac,
     List.range_succ, List.mapM, List.mapM.loop]
   all_goals first | rfl | scalar_tac))
