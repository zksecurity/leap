import Kernel.FunsExternal
import LeapRefinement.Models.Host

/-!
# Models that delegate to a boundary

The linked models below in the checked theorems' reach do nothing but hand their argument to an I/O or dispatch boundary
that the host rows interpret, so there is no value of theirs to compare by evaluation:

* `String`'s, `Vec`'s and arrays' `Hash::hash` call the primitive `str` and slice `Hash::hash` boundaries
  (`HashExternal.lean`): the typed writes those make are erased from the `Hasher` dictionary.
* `Arc<T>`'s and `&T`'s `Display::fmt`, and `Arc<T>`'s `Debug::fmt`, call `T`'s, with the formatter passed through.
* `BigUint`'s `Display::fmt` and `Debug::fmt` call the `Formatter::pad_integral` boundary `padUnsignedDecimal` on its
  canonical decimal digits; the probe compares those digits (`BigUint.decimal`) with Rust's `to_str_radix(10)`.
* `ParseBigIntError`'s `Debug::fmt` calls the derived-`Debug` boundary `debugParseError` on its kind's variant name.
* `&T`'s `Hash::hash` is `T`'s; `BuildHasher::hash_one` and Fx's builder hash through `build_hasher`, `hash` and
  `finish`. The probe asserts both on the Rust side under Fx and std's hasher.
* `Mapped::new` hands its backing to `flat.packBacking`, and `AsRef<Path>` for `Path` returns its argument.

Each statement below is the delegation, for all arguments. It relates the model to its boundary; the boundary
itself is the host row's.
-/

open Aeneas Aeneas.Std Result Kernel

namespace BoundaryDelegations

theorem string_hash {H : Type} (hasher : core.hash.Hasher H) (s : String) (state : H) :
    alloc.string.String.Insts.CoreHashHash.hash hasher s state =
      (do let bytes ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s
          Str.Insts.CoreHashHash.hash hasher bytes state) := rfl

theorem vec_hash {T A H : Type} (hash : core.hash.Hash T) (hasher : core.hash.Hasher H)
    (v : alloc.vec.Vec T) (state : H) :
    alloc.vec.Vec.Insts.CoreHashHash.hash A hash hasher v state =
      Slice.Insts.CoreHashHash.hash hash hasher v.slice state := rfl

theorem array_hash {T H : Type} {N : Std.Usize} (hash : core.hash.Hash T) (hasher : core.hash.Hasher H)
    (a : Array T N) (state : H) :
    Array.Insts.CoreHashHash.hash hash hasher a state =
      Slice.Insts.CoreHashHash.hash hash hasher (Array.to_slice a) state := rfl

theorem arc_display {T A : Type} (display : core.fmt.Display T) (x : alloc.sync.Arc T)
    (f : core.fmt.Formatter) :
    alloc.sync.Arc.Insts.CoreFmtDisplay.fmt A display x f = display.fmt x f := rfl

theorem ref_display {T : Type} (display : core.fmt.Display T) (x : T) (f : core.fmt.Formatter) :
    Shared0T.Insts.CoreFmtDisplay.fmt display x f = display.fmt x f := rfl

theorem arc_debug {T A : Type} (debug : core.fmt.Debug T) (x : alloc.sync.Arc T) (f : core.fmt.Formatter) :
    alloc.sync.Arc.Insts.CoreFmtDebug.fmt A debug x f = debug.fmt x f := rfl

theorem biguint_debug (a : num_bigint.biguint.BigUint) (f : core.fmt.Formatter) :
    num_bigint.biguint.BigUint.Insts.CoreFmtDebug.fmt a f =
      num_bigint.Model.padUnsignedDecimal a.decimal f := rfl

theorem parse_error_debug (e : num_bigint.ParseBigIntError) (f : core.fmt.Formatter) :
    num_bigint.ParseBigIntError.Insts.CoreFmtDebug.fmt e f =
      num_bigint.Model.debugParseError e.debugKind f := rfl

theorem biguint_display (a : num_bigint.biguint.BigUint) (f : core.fmt.Formatter) :
    num_bigint.biguint.BigUint.Insts.CoreFmtDisplay.fmt a f =
      num_bigint.Model.padUnsignedDecimal a.decimal f := rfl

theorem ref_hash {T H : Type} (hash : core.hash.Hash T) (hasher : core.hash.Hasher H) (x : T) (state : H) :
    Shared0T.Insts.CoreHashHash.hash hash hasher x state = hash.hash hasher x state := rfl

theorem hash_one_default {S T H : Type} (build : core.hash.BuildHasher S H) (hash : core.hash.Hash T)
    (hasher : core.hash.Hasher H) (b : S) (x : T) :
    core.hash.BuildHasher.hash_one.default build hash hasher b x =
      (do let h ← build.build_hasher b
          let h ← hash.hash hasher x h
          hasher.finish h) := rfl

theorem fx_hash_one {T : Type} (hash : core.hash.Hash T) (hasher : core.hash.Hasher rustc_hash.FxHasher)
    (b : rustc_hash.FxBuildHasher) (x : T) :
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.hash_one hash hasher b x =
      (do let h ← rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.build_hasher b
          let h ← hash.hash hasher x h
          hasher.finish h) := rfl

theorem mapped_new (backing : alloc.sync.Arc (Dyn (fun t => core.convert.AsRef t (Slice U8)))) :
    flat.mapped.Mapped.new backing = ok ⟨(alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value⟩ := rfl

theorem catch_worker {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O)) (s : S) (o : O) (f : F) :
    parse.catch_worker inst s o f =
      std.panic.catch_unwind ⟨fun (c : F × S) o => inst.call_once c.1 (c.2, o)⟩ (f, s) o := rfl

theorem path_as_ref (p : std.path.Path) : std.path.Path.Insts.CoreConvertAsRefPath.as_ref p = ok p := rfl


theorem cancel_token_poll (t : limits.CancelToken) :
    limits.CancelToken.poll t =
      (do let b ← core.sync.atomic.AtomicBoolAlign1U8.load t.flag core.sync.atomic.Ordering.Relaxed
          ok (b, t)) := rfl

theorem declaring_limits_copy :
    limits.DECLARING.limitsCopy = { cloneInst := { clone := fun l => ok l } } := rfl

theorem into_inner_error_into_error {W : Type} (e : alloc.io.buffered.IntoInnerError W) :
    alloc.io.buffered.IntoInnerError.into_error e = ok e.error := rfl

end BoundaryDelegations
