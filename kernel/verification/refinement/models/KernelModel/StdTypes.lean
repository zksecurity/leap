module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

/-- The unconsumed elements of an owning array iterator. -/
@[rust_type "core::array::iter::IntoIter"]
structure core.array.iter.IntoIter (T : Type _) (N : Std.Usize) where
  remaining : List T

/-- A `TakeWhile` iterator retaining its underlying iterator, termination flag, and predicate. -/
@[rust_type "core::iter::adapters::take_while::TakeWhile"]
structure core.iter.adapters.take_while.TakeWhile (I : Type _) (P : Type _) where
  source : I
  flag : Bool
  predicate : P

/-- An iterator and its stateful predicate. -/
@[rust_type "core::iter::adapters::filter::Filter"]
structure core.iter.adapters.filter.Filter (I : Type _) (P : Type _) where
  source : I
  predicate : P

/-- A chain remembers when its first iterator has returned `None`. -/
@[rust_type "core::iter::adapters::chain::Chain"]
structure core.iter.adapters.chain.Chain (A : Type _) (B : Type _) where
  first : Option A
  second : B

/-- The unconsumed elements removed by `Vec::drain`. -/
@[rust_type "alloc::vec::drain::Drain"]
structure alloc.vec.drain.Drain (T : Type _) (A : Type _) where
  remaining : List T

/-- The error kinds exposed by unsigned integer parsing. -/
@[rust_type "core::num::error::ParseIntError"]
inductive core.num.error.ParseIntError where
  | empty
  | invalidDigit
  | posOverflow
  | negOverflow
  | zero
  deriving DecidableEq

/-- A `usize` other than zero (`core::num::niche_types::NonZeroUsizeInner`). -/
@[rust_type "core::num::niche_types::NonZeroUsizeInner"]
structure core.num.niche_types.NonZeroUsizeInner : Type where
  val : Std.Usize
  ne_zero : val.val ≠ 0
  deriving DecidableEq

/-- Non-zero primitive wrapper (`core::num::nonzero::NonZero`). -/
@[rust_type "core::num::nonzero::NonZero"]
inductive core.num.nonzero.NonZero : Type → Type → Type where
  | mkUsize (inner : core.num.niche_types.NonZeroUsizeInner) :
      core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner
  deriving DecidableEq

/-- UTF-8 validation reports the valid prefix and the length of the invalid sequence.
A missing error length denotes an incomplete sequence at the end of the input. -/
@[rust_type "core::str::error::Utf8Error"]
structure core.str.error.Utf8Error where
  valid_up_to : Nat
  error_len : Option Nat
  deriving DecidableEq

/-- A byte iterator uses the library's slice iterator representation. -/
@[rust_type "core::str::iter::Bytes"]
structure core.str.iter.Bytes where
  source : core.slice.iter.Iter Std.U8

/-- The owned input and first decoding error retained by Rust's UTF-8 conversion. -/
@[rust_type "alloc::string::FromUtf8Error"]
structure alloc.string.FromUtf8Error where
  bytes : alloc.vec.Vec Std.U8
  error : core.str.error.Utf8Error
