module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace KernelModel

/-- A finite association map with unique stored keys. The list is a representation, not a Rust
iteration order. Equality and borrowing supplied by Rust select stored representatives;
hash-table operations require lawful, terminating, effect-free `Hash`/`Eq`/`Borrow`
implementations. -/
structure FiniteMap (K V : Type) where
  entries : List (K × V)
  unique : (entries.map Prod.fst).Nodup

end KernelModel

@[rust_type "std::collections::hash::map::HashMap"]
structure std.collections.hash.map.HashMap (K V S A : Type) where
  contents : KernelModel.FiniteMap K V
  /-- Length fits in `usize`; table capacity is intentionally outside the state so no false
  hashbrown capacity equation can be derived. -/
  sizeBound : contents.entries.length ≤ Usize.max

@[rust_type "std::collections::hash::set::HashSet"]
structure std.collections.hash.set.HashSet (T S A : Type) where
  map : std.collections.hash.map.HashMap T Unit S A

/-- The remaining sequence, whose initial order is an unspecified permutation of the map's entries. -/
@[rust_type "std::collections::hash::map::Iter"]
structure std.collections.hash.map.Iter (K V : Type) where
  remaining : List (K × V)

/-- The remaining sequence, whose initial order is an unspecified permutation of the set's members. -/
@[rust_type "std::collections::hash::set::IntoIter"]
structure std.collections.hash.set.IntoIter (K A : Type) where
  remaining : List K

/-- An occupied entry owns the stored representative and its mutable value. -/
@[rust_type "std::collections::hash::map::OccupiedEntry" (mutRegions := #[0])]
structure std.collections.hash.map.OccupiedEntry (K V A : Type) where
  keyValue : K
  value : V

/-- A vacant entry records a pending insertion; the backward map borrow commits its value. -/
@[rust_type "std::collections::hash::map::VacantEntry" (mutRegions := #[0])]
structure std.collections.hash.map.VacantEntry (K V A : Type) where
  keyValue : K
  value : Option V

/-- Storage and inline capacity do not affect the observable sequence of `SmallVec` 1.16.4. -/
@[rust_type "smallvec::SmallVec"]
structure smallvec.SmallVec (A T : Type) where
  data : alloc.vec.Vec T

@[rust_type "smallvec::IntoIter"]
structure smallvec.IntoIter (A T : Type) where
  remaining : List T

/-- An uninitialised cell has no value. No translated operation reads these cells. -/
@[rust_type "core::mem::maybe_uninit::MaybeUninit"]
inductive core.mem.maybe_uninit.MaybeUninit (T : Type)
  | uninit
  | initialized (value : T)

/-- A write-call transcript for `rustc-hash` 2.1.3. Write boundaries matter: the crate compresses
each call separately. -/
@[rust_type "rustc_hash::FxHasher"]
structure rustc_hash.FxHasher where
  writes : List (List Std.U8)

/-- Unix OS strings are byte sequences and need not be UTF-8. -/
@[rust_type "std::ffi::os_str::OsStr"]
structure std.ffi.os_str.OsStr where
  bytes : List Std.U8

@[rust_type "std::ffi::os_str::OsString"]
structure std.ffi.os_str.OsString where
  bytes : List Std.U8

/-- An I/O error carries an unspecified diagnostic. -/
@[rust_type "core::io::error::Error"]
structure core.io.error.Error where
  diagnostic : List Std.U8
