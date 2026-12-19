import Kernel.FunsExternal

/-!
# Pinned library models in the generated code

The generated code calls `Vec::into_iter`'s `DoubleEndedIterator` dictionary from the pinned Aeneas library rather than
a linked model. Its method has the Rust signature after allocator erasure, and the dictionary projects to it. The Rust
comparisons for that method (`probe.rs`) go through the dictionary and stay outside linked-model coverage.
-/

open Aeneas Aeneas.Std

example : ∀ {T : Type _}, alloc.vec.into_iter.IntoIter T → Result ((Option T) × (alloc.vec.into_iter.IntoIter T)) :=
  @alloc.vec.into_iter.DoubleEndedIteratorIntoIter.next_back

example (T : Type _) : (core.iter.traits.double_ended.DoubleEndedIteratorVecIntoIter T).next_back =
    alloc.vec.into_iter.DoubleEndedIteratorIntoIter.next_back := rfl
