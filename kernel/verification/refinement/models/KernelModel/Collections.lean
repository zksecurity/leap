module
public import KernelModel.FxHash
public import KernelModel.Std
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open Kernel
open Aeneas.Std.WP
set_option autoImplicit true
noncomputable section

namespace KernelModel

namespace FiniteMap

def empty : FiniteMap K V := ⟨[], by simp⟩

def lookup (m : FiniteMap K V) (k : K) : Option V :=
  (m.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _))).map Prod.snd

def erase (m : FiniteMap K V) (k : K) : FiniteMap K V :=
  ⟨m.entries.filter (fun p => @decide (p.1 ≠ k) (@instDecidableNot _ (Classical.propDecidable _))), by
    exact m.unique.sublist ((show (m.entries.filter (fun p => @decide (p.1 ≠ k) (@instDecidableNot _ (Classical.propDecidable _)))).Sublist m.entries from List.filter_sublist).map Prod.fst)⟩

def put (m : FiniteMap K V) (k : K) (v : V) : FiniteMap K V :=
  ⟨(k, v) :: (m.erase k).entries, by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, (m.erase k).unique⟩
    simp [erase]⟩

theorem put_length_le (m : FiniteMap K V) (k : K) (v : V) :
    (m.put k v).entries.length ≤ m.entries.length + 1 := by
  simp only [put, erase, List.length_cons]
  exact Nat.add_le_add_right (List.length_filter_le _ _) 1

@[simp] theorem lookup_put_same (m : FiniteMap K V) (k : K) (v : V) :
    (m.put k v).lookup k = some v := by simp [lookup, put]

@[simp] theorem lookup_erase_same (m : FiniteMap K V) (k : K) :
    (m.erase k).lookup k = none := by
  simp [lookup, erase, List.find?_eq_none]

@[simp] theorem lookup_put_other (m : FiniteMap K V) (k q : K) (v : V) (h : q ≠ k) :
    (m.put k v).lookup q = m.lookup q := by
  simp only [lookup, put, erase, List.find?_cons]
  simp only [Ne.symm h, decide_false]
  congr 1
  rw [List.find?_filter]
  congr 1
  funext p
  by_cases hp : p.1 = q
  · simp [hp, h]
  · simp [hp]

/-- Search with Rust's equality and borrowing dictionaries. The specifications below expose their totality/lawfulness as hypotheses rather than equating a Rust dictionary with Lean equality. -/
def search {K V Q : Type} (borrow : core.borrow.Borrow K Q) (eq : core.cmp.Eq Q)
    (q : Q) : List (K × V) → Result (Option (K × V))
  | [] => ok none
  | p :: ps => do
    let k ← borrow.borrow p.1
    let yes ← eq.partialEqInst.eq k q
    if yes then ok (some p) else search borrow eq q ps

end FiniteMap

theorem map_size_bound (m : std.collections.hash.map.HashMap K V S A) :
    m.contents.entries.length ≤ Usize.max :=
  m.sizeBound

theorem usize_lt_pow_of_le_max {n : Nat} (h : n ≤ Usize.max) :
    n < 2 ^ System.Platform.numBits := by
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at h
  have hpos : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  omega

/-- An unconstrained Rust capacity choice `≥ len`, realised as an `opaque` subtype constant
so consistency is typechecked and no proof can depend on hashbrown's growth or tombstone policy. -/
opaque mapCapacityVal {K V S A : Type} (m : std.collections.hash.map.HashMap K V S A) :
    { c : Std.Usize // m.contents.entries.length ≤ c.val } :=
  ⟨Usize.ofNatCore m.contents.entries.length (usize_lt_pow_of_le_max m.sizeBound), le_rfl⟩

def mapCapacity (m : std.collections.hash.map.HashMap K V S A) : Std.Usize :=
  (mapCapacityVal m).1

theorem mapCapacity_bound (m : std.collections.hash.map.HashMap K V S A) :
    m.contents.entries.length ≤ (mapCapacity m).val :=
  (mapCapacityVal m).2

def updateValue (m : FiniteMap K V) (k : K) (v : V) : FiniteMap K V :=
  ⟨m.entries.map (fun p => (p.1, @ite _ (p.1 = k) (Classical.propDecidable _) v p.2)), by
    simpa only [List.map_map, Function.comp_def] using m.unique⟩

/-- The mathematical finite map made by cloning entries. A non-lawful Clone may identify distinct keys; such a dictionary is outside the HashMap contract. -/
def clonedContents (entries : List (K × V)) : Result (FiniteMap K V) :=
  letI : DecidableEq K := fun a b => Classical.propDecidable (a = b)
  if h : (entries.map Prod.fst).Nodup then ok ⟨entries, h⟩ else fail panic

def cloneEntries (ck : core.clone.Clone K) (cv : core.clone.Clone V) :
    List (K × V) → Result (List (K × V))
  | [] => ok []
  | (k, v) :: xs => do
    let k ← ck.clone k
    let v ← cv.clone v
    let xs ← cloneEntries ck cv xs
    ok ((k, v) :: xs)

def withContents (_ : std.collections.hash.map.HashMap K V S A) (c : FiniteMap K V) :
    Result (std.collections.hash.map.HashMap K V S A) :=
  if h : c.entries.length ≤ Usize.max then ok ⟨c, h⟩
  else fail maximumSizeExceeded

/-- Iteration order is deliberately opaque (an `opaque` subtype constant with a witness
permutation). Every successful iterator yields a permutation of the contents, including each
entry exactly once. -/
opaque mapOrderVal {K V S A : Type} (m : std.collections.hash.map.HashMap K V S A) :
    { xs : List (K × V) // xs.Perm m.contents.entries } :=
  ⟨m.contents.entries, List.Perm.refl _⟩

def mapOrder (m : std.collections.hash.map.HashMap K V S A) : List (K × V) :=
  (mapOrderVal m).1

/-- The only constraint on the unspecified order is permutation of the map entries. -/
theorem mapOrder_perm (m : std.collections.hash.map.HashMap K V S A) :
    (mapOrder m).Perm m.contents.entries :=
  (mapOrderVal m).2

/-- Set traversal has the same unspecified-order contract as map traversal. -/
opaque setOrderVal {T S A : Type} (m : std.collections.hash.set.HashSet T S A) :
    { xs : List T // xs.Perm (m.map.contents.entries.map Prod.fst) } :=
  ⟨m.map.contents.entries.map Prod.fst, List.Perm.refl _⟩

def setOrder (m : std.collections.hash.set.HashSet T S A) : List T :=
  (setOrderVal m).1

/-- Every Rust set traversal yields each member exactly once, in an unspecified order. -/
theorem setOrder_perm (m : std.collections.hash.set.HashSet T S A) :
    (setOrder m).Perm (m.map.contents.entries.map Prod.fst) :=
  (setOrderVal m).2

/-- Short-circuiting traversal consumes the failing/succeeding element before returning the remaining iterator. Closure state is threaded through every call. -/
def iterAll (f : core.ops.function.FnMut F T Bool) : F → List T → Result (Bool × List T)
  | _, [] => ok (true, [])
  | c, x :: xs => do
    let (b, c) ← f.call_mut c x
    if b then iterAll f c xs else ok (false, xs)

def iterAny (f : core.ops.function.FnMut F T Bool) : F → List T → Result (Bool × List T)
  | _, [] => ok (false, [])
  | c, x :: xs => do
    let (b, c) ← f.call_mut c x
    if b then ok (true, xs) else iterAny f c xs

def iterFind (f : core.ops.function.FnMut F T Bool) : F → List T → Result (Option T × List T)
  | _, [] => ok (none, [])
  | c, x :: xs => do
    let (b, c) ← f.call_mut c x
    if b then ok (some x, xs) else iterFind f c xs

def iterPosition (f : core.ops.function.FnMut F T Bool) : F → List T → Result (Option Std.Usize × List T)
  | _, [] => ok (none, [])
  | c, x :: xs => do
    let (b, c) ← f.call_mut c x
    if b then ok (some 0#usize, xs)
    else
      let (p, rest) ← iterPosition f c xs
      match p with
      | none => ok (none, rest)
      | some n => ok (some (Usize.wrapping_add n 1#usize), rest)

end KernelModel

/-- The value of the sealed stand-in `std.collections.hash.map.HashMap.capacity`. -/
def std.collections.hash.map.HashMap.capacity.source {K : Type _} {V : Type _} {S : Type _} {A : Type _} (m : std.collections.hash.map.HashMap K V S A) : Result Std.Usize :=
  ok (KernelModel.mapCapacity m)

/-- The opaque carrier of `std.collections.hash.map.HashMap.capacity`'s value: the kernel cannot unfold `std.collections.hash.map.HashMap.capacity` past it. -/
opaque std.collections.hash.map.HashMap.capacity.sealed {K : Type _} {V : Type _} {S : Type _} {A : Type _} (m : std.collections.hash.map.HashMap K V S A) : {r : Result Std.Usize // r = @std.collections.hash.map.HashMap.capacity.source K V S A m} := ⟨_, rfl⟩

-- External collection entry points.
/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::capacity]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 483:4-483:35
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::capacity]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::capacity"]
def std.collections.hash.map.HashMap.capacity {K : Type _} {V : Type _} {S : Type _} {A : Type _} (m : std.collections.hash.map.HashMap K V S A) : Result Std.Usize :=
  (@std.collections.hash.map.HashMap.capacity.sealed K V S A m).1

/-- `std.collections.hash.map.HashMap.capacity` is its value, as functions. -/
theorem std.collections.hash.map.HashMap.capacity.eq_source : @std.collections.hash.map.HashMap.capacity = @std.collections.hash.map.HashMap.capacity.source := by
  funext K V S A m
  exact (@std.collections.hash.map.HashMap.capacity.sealed K V S A m).2

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::iter]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 675:4-675:40
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::iter]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::iter"]
def std.collections.hash.map.HashMap.iter
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.map.HashMap K V S A → Result
    (std.collections.hash.map.Iter K V) :=
  fun m => ok ⟨KernelModel.mapOrder m⟩

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::len]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 727:4-727:30
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::len]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::len"]
def std.collections.hash.map.HashMap.len
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.map.HashMap K V S A → Result Std.Usize :=
  fun m => ok (Usize.ofNatCore m.contents.entries.length (KernelModel.usize_lt_pow_of_le_max m.sizeBound))

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::is_empty]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 745:4-745:34
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::is_empty]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::is_empty"]
def std.collections.hash.map.HashMap.is_empty
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.map.HashMap K V S A → Result Bool :=
  fun m => ok m.contents.entries.isEmpty

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::clear]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 866:4-866:27
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::clear]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::clear"]
def std.collections.hash.map.HashMap.clear
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.map.HashMap K V S A → Result
    (std.collections.hash.map.HashMap K V S A) :=
  fun _ => ok ⟨KernelModel.FiniteMap.empty, by simp [KernelModel.FiniteMap.empty]⟩

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::entry]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1012:4-1012:57
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::entry]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::entry"]
def std.collections.hash.map.HashMap.entry
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq K) (_ : core.hash.Hash K)
  (_ : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.map.HashMap K V S A → K → Result
    ((std.collections.hash.map.Entry K V A) × (std.collections.hash.map.Entry K
    V A → std.collections.hash.map.HashMap K V S A)) :=
  fun m k => do
    let found ← KernelModel.FiniteMap.search ⟨fun k => ok k⟩ corecmpEqInst k m.contents.entries
    match found with
    | some (stored, v) =>
      ok (.Occupied ⟨stored, v⟩, fun e => match e with
        | .Occupied e => ⟨KernelModel.updateValue m.contents stored e.value,
            by simpa [KernelModel.updateValue] using m.sizeBound⟩
        | .Vacant _ => m)
    | none =>
      if h : m.contents.entries.length + 1 ≤ Usize.max then
        ok (.Vacant ⟨k, none⟩, fun e => match e with
          | .Vacant e => match e.value with
            | none => m
            | some v => ⟨m.contents.put k v,
                Nat.le_trans (KernelModel.FiniteMap.put_length_le _ _ _) h⟩
          | .Occupied _ => m)
      else fail maximumSizeExceeded

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1034:4-1037:21
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::get]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::get"]
def std.collections.hash.map.HashMap.get
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Q : Type _}
  {Clause2_Hasher : Type _} (_ : core.cmp.Eq K) (_ :
  core.hash.Hash K) (_ : core.hash.BuildHasher S
  Clause2_Hasher) (coreborrowBorrowInst : core.borrow.Borrow K Q)
  (_ : core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q) :
  std.collections.hash.map.HashMap K V S A → Q → Result (Option V) :=
  fun m q => do
    let found ← KernelModel.FiniteMap.search coreborrowBorrowInst corecmpEqInst1 q m.contents.entries
    ok (found.map Prod.snd)

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::contains_key]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1268:4-1271:21
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::contains_key]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::contains_key"]
def std.collections.hash.map.HashMap.contains_key
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Q : Type _}
  {Clause2_Hasher : Type _} (_ : core.cmp.Eq K) (_ :
  core.hash.Hash K) (_ : core.hash.BuildHasher S
  Clause2_Hasher) (coreborrowBorrowInst : core.borrow.Borrow K Q)
  (_ : core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q) :
  std.collections.hash.map.HashMap K V S A → Q → Result Bool :=
  fun m q => do
    let found ← KernelModel.FiniteMap.search coreborrowBorrowInst corecmpEqInst1 q m.contents.entries
    ok found.isSome

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1332:4-1332:53
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::insert]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::insert"]
def std.collections.hash.map.HashMap.insert
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq K) (_ : core.hash.Hash K)
  (_ : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.map.HashMap K V S A → K → V → Result ((Option V) ×
    (std.collections.hash.map.HashMap K V S A)) :=
  fun m k v => do
    let found ← KernelModel.FiniteMap.search ⟨fun k => ok k⟩ corecmpEqInst k m.contents.entries
    let key := match found with | none => k | some p => p.1
    let m' ← KernelModel.withContents m (m.contents.put key v)
    ok (found.map Prod.snd, m')

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::remove]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1390:4-1393:21
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::remove]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::remove"]
def std.collections.hash.map.HashMap.remove
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Q : Type _}
  {Clause2_Hasher : Type _} (_ : core.cmp.Eq K) (_ :
  core.hash.Hash K) (_ : core.hash.BuildHasher S
  Clause2_Hasher) (coreborrowBorrowInst : core.borrow.Borrow K Q)
  (_ : core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q) :
  std.collections.hash.map.HashMap K V S A → Q → Result ((Option V) ×
    (std.collections.hash.map.HashMap K V S A)) :=
  fun m q => do
    let found ← KernelModel.FiniteMap.search coreborrowBorrowInst corecmpEqInst1 q m.contents.entries
    match found with
    | none => ok (none, m)
    | some (k, v) =>
      ok (some v, ⟨m.contents.erase k,
        Nat.le_trans (List.length_filter_le _ _) m.sizeBound⟩)

/-- [std::collections::hash::map::{impl core::clone::Clone for std::collections::hash::map::HashMap<K, V, S, A>}::clone]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1437:4-1437:27
    Name pattern: [std::collections::hash::map::{core::clone::Clone<std::collections::hash::map::HashMap<@K, @V, @S, @A>>}::clone]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{core::clone::Clone<std::collections::hash::map::HashMap<@K, @V, @S, @A>>}::clone"]
def std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} (corecloneCloneInst :
  core.clone.Clone K) (corecloneCloneInst1 : core.clone.Clone V)
  (_ : core.clone.Clone S) (_ :
  core.clone.Clone A) :
  std.collections.hash.map.HashMap K V S A → Result
    (std.collections.hash.map.HashMap K V S A) :=
  fun m => do
    let entries ← KernelModel.cloneEntries corecloneCloneInst corecloneCloneInst1 m.contents.entries
    let contents ← KernelModel.clonedContents entries
    if h : contents.entries.length ≤ Usize.max then
      ok ⟨contents, h⟩
    else fail maximumSizeExceeded

/-- [std::collections::hash::map::{impl core::default::Default for std::collections::hash::map::HashMap<K, V, S, alloc::alloc::Global>}::default]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1494:4-1494:36
    Name pattern: [std::collections::hash::map::{core::default::Default<std::collections::hash::map::HashMap<@K, @V, @S, alloc::alloc::Global>>}::default]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{core::default::Default<std::collections::hash::map::HashMap<@K, @V, @S, alloc::alloc::Global>>}::default"]
def std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
  (K : Type _) (V : Type _) {S : Type _} (coredefaultDefaultInst :
  core.default.Default S) :
  Result (std.collections.hash.map.HashMap K V S alloc.alloc.Global) :=
  do
    let _ ← coredefaultDefaultInst.default
    ok ⟨KernelModel.FiniteMap.empty, by simp [KernelModel.FiniteMap.empty]⟩

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::next]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2105:4-2105:48
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::next]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::next"]
def std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
  {K : Type _} {V : Type _} :
  std.collections.hash.map.Iter K V → Result ((Option (K × V)) ×
    (std.collections.hash.map.Iter K V)) :=
  fun it => match it.remaining with
    | [] => ok (none, it)
    | x :: xs => ok (some x, ⟨xs⟩)

/-- [std::collections::hash::map::{std::collections::hash::map::Entry<'a, K, V, A>}::or_insert]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2515:4-2515:51
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::Entry<'a, @K, @V, @A>}::or_insert]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::Entry<'a, @K, @V, @A>}::or_insert"]
def std.collections.hash.map.Entry.or_insert
  {K : Type _} {V : Type _} {A : Type _} :
  std.collections.hash.map.Entry K V A → V → Result (V × (V →
    std.collections.hash.map.Entry K V A)) :=
  fun e default => match e with
    | .Occupied o => ok (o.value, fun v => .Occupied {o with value := v})
    | .Vacant o => ok (default, fun v => .Vacant {o with value := some v})

/-- [std::collections::hash::map::{std::collections::hash::map::OccupiedEntry<'a, K, V, A>}::get]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2806:4-2806:27
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::OccupiedEntry<'a, @K, @V, @A>}::get]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::OccupiedEntry<'a, @K, @V, @A>}::get"]
def std.collections.hash.map.OccupiedEntry.get
  {K : Type _} {V : Type _} {A : Type _} :
  std.collections.hash.map.OccupiedEntry K V A → Result V :=
  fun e => ok e.value

/-- [std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, K, V, A>}::key]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2933:4-2933:27
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, @K, @V, @A>}::key]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, @K, @V, @A>}::key"]
def std.collections.hash.map.VacantEntry.key
  {K : Type _} {V : Type _} {A : Type _} :
  std.collections.hash.map.VacantEntry K V A → Result K :=
  fun e => ok e.keyValue

/-- [std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, K, V, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2975:4-2975:46
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, @K, @V, @A>}::insert]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, @K, @V, @A>}::insert"]
def std.collections.hash.map.VacantEntry.insert
  {K : Type _} {V : Type _} {A : Type _} :
  std.collections.hash.map.VacantEntry K V A → V → Result (V × (V →
    std.collections.hash.map.VacantEntry K V A)) :=
  fun e v => ok (v, fun v => {e with value := some v})

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::contains]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 806:4-809:21
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::contains]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::contains"]
def std.collections.hash.set.HashSet.contains
  {T : Type _} {S : Type _} {A : Type _} {Q : Type _} {Clause2_Hasher : Type _}
  (_ : core.cmp.Eq T) (_ : core.hash.Hash T)
  (_ : core.hash.BuildHasher S Clause2_Hasher)
  (coreborrowBorrowInst : core.borrow.Borrow T Q) (_ :
  core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q) :
  std.collections.hash.set.HashSet T S A → Q → Result Bool :=
  fun m q => do
    let found ← KernelModel.FiniteMap.search coreborrowBorrowInst corecmpEqInst1 q m.map.contents.entries
    ok found.isSome

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1034:4-1034:46
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::insert]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::insert"]
def std.collections.hash.set.HashSet.insert
  {T : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq T) (corehashHashInst : core.hash.Hash T)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.set.HashSet T S A → T → Result (Bool ×
    (std.collections.hash.set.HashSet T S A)) :=
  fun m k => do
    let (old, m') ← std.collections.hash.map.HashMap.insert corecmpEqInst corehashHashInst corehashBuildHasherInst m.map k ()
    ok (old.isNone, ⟨m'⟩)

/-- [std::collections::hash::set::{impl core::default::Default for std::collections::hash::set::HashSet<T, S, alloc::alloc::Global>}::default]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1285:4-1285:33
    Name pattern: [std::collections::hash::set::{core::default::Default<std::collections::hash::set::HashSet<@T, @S, alloc::alloc::Global>>}::default]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{core::default::Default<std::collections::hash::set::HashSet<@T, @S, alloc::alloc::Global>>}::default"]
def std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
  (T : Type _) {S : Type _} (coredefaultDefaultInst : core.default.Default S) :
  Result (std.collections.hash.set.HashSet T S alloc.alloc.Global) :=
  do
    let m ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default T Unit coredefaultDefaultInst
    ok ⟨m⟩

/-- [std::collections::hash::set::{impl core::iter::traits::collect::IntoIterator<T, std::collections::hash::set::IntoIter<T, A>> for std::collections::hash::set::HashSet<T, S, A>}::into_iter]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1698:4-1698:40
    Name pattern: [std::collections::hash::set::{core::iter::traits::collect::IntoIterator<std::collections::hash::set::HashSet<@T, @S, @A>, @T, std::collections::hash::set::IntoIter<@T, @A>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{core::iter::traits::collect::IntoIterator<std::collections::hash::set::HashSet<@T, @S, @A>, @T, std::collections::hash::set::IntoIter<@T, @A>>}::into_iter"]
def std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  {T : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.set.HashSet T S A → Result
    (std.collections.hash.set.IntoIter T A) :=
  fun m => ok ⟨KernelModel.setOrder m⟩

/-- [std::collections::hash::set::{impl core::iter::traits::iterator::Iterator<K> for std::collections::hash::set::IntoIter<K, A>}::next]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1757:4-1757:35
    Name pattern: [std::collections::hash::set::{core::iter::traits::iterator::Iterator<std::collections::hash::set::IntoIter<@K, @A>, @K>}::next]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{core::iter::traits::iterator::Iterator<std::collections::hash::set::IntoIter<@K, @A>, @K>}::next"]
def std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {K : Type _} {A : Type _} :
  std.collections.hash.set.IntoIter K A → Result ((Option K) ×
    (std.collections.hash.set.IntoIter K A)) :=
  fun it => match it.remaining with
    | [] => ok (none, it)
    | x :: xs => ok (some x, ⟨xs⟩)

/-- [std::ffi::os_str::{impl core::convert::AsRef<std::ffi::os_str::OsStr> for str}::as_ref]:
    Source: '/rustc/library/std/src/ffi/os_str.rs', lines 1771:4-1771:30
    Name pattern: [std::ffi::os_str::{core::convert::AsRef<str, std::ffi::os_str::OsStr>}::as_ref]
    Visibility: public -/
@[rust_fun
  "std::ffi::os_str::{core::convert::AsRef<str, std::ffi::os_str::OsStr>}::as_ref"]
def Str.Insts.CoreConvertAsRefOsStr.as_ref
  : Str → Result std.ffi.os_str.OsStr :=
  fun s => ok ⟨s.val⟩

/-- [rustc_hash::{impl core::hash::Hasher for rustc_hash::FxHasher}::finish]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.3/src/lib.rs', lines 166:4-166:27
    Name pattern: [rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::finish]
    Visibility: public -/
@[rust_fun "rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::finish"]
def rustc_hash.FxHasher.Insts.CoreHashHasher.finish
  : rustc_hash.FxHasher → Result Std.U64 :=
  fun h => ok (KernelModel.fxFinish h.writes)

/-- [rustc_hash::{impl core::hash::Hasher for rustc_hash::FxHasher}::write]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.3/src/lib.rs', lines 104:4-104:37
    Name pattern: [rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::write]
    Visibility: public -/
@[rust_fun "rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::write"]
def rustc_hash.FxHasher.Insts.CoreHashHasher.write
  : rustc_hash.FxHasher → Slice Std.U8 → Result rustc_hash.FxHasher :=
  fun h s => ok ⟨h.writes ++ [s.val]⟩

/-- [rustc_hash::{impl core::clone::Clone for rustc_hash::FxBuildHasher}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.3/src/lib.rs', lines 317:15-317:20
    Name pattern: [rustc_hash::{core::clone::Clone<rustc_hash::FxBuildHasher>}::clone]
    Visibility: public -/
@[rust_fun
  "rustc_hash::{core::clone::Clone<rustc_hash::FxBuildHasher>}::clone"]
def rustc_hash.FxBuildHasher.Insts.CoreCloneClone.clone
  : rustc_hash.FxBuildHasher → Result rustc_hash.FxBuildHasher :=
  fun x => ok x

/-- [rustc_hash::{impl core::default::Default for rustc_hash::FxBuildHasher}::default]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.3/src/lib.rs', lines 318:44-318:51
    Name pattern: [rustc_hash::{core::default::Default<rustc_hash::FxBuildHasher>}::default]
    Visibility: public -/
@[rust_fun
  "rustc_hash::{core::default::Default<rustc_hash::FxBuildHasher>}::default"]
def rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default
  : Result rustc_hash.FxBuildHasher :=
  ok ()

/-- [rustc_hash::{impl core::hash::BuildHasher<rustc_hash::FxHasher> for rustc_hash::FxBuildHasher}::build_hasher]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.3/src/lib.rs', lines 324:4-324:38
    Name pattern: [rustc_hash::{core::hash::BuildHasher<rustc_hash::FxBuildHasher, rustc_hash::FxHasher>}::build_hasher]
    Visibility: public -/
@[rust_fun
  "rustc_hash::{core::hash::BuildHasher<rustc_hash::FxBuildHasher, rustc_hash::FxHasher>}::build_hasher"]
def rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.build_hasher
  : rustc_hash.FxBuildHasher → Result rustc_hash.FxHasher :=
  fun _ => ok ⟨[]⟩

@[rust_fun "rustc_hash::{core::hash::BuildHasher<rustc_hash::FxBuildHasher, rustc_hash::FxHasher>}::hash_one"]
def rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.hash_one
  {T : Type _} (corehashHashInst : core.hash.Hash T)
  (corehashHasherFxHasherInst : core.hash.Hasher rustc_hash.FxHasher) :
  rustc_hash.FxBuildHasher → T → Result Std.U64 :=
  fun bh value => do
    let h ← rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.build_hasher bh
    let h ← corehashHashInst.hash corehashHasherFxHasherInst value h
    corehashHasherFxHasherInst.finish h


/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::new]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 849:4-849:31
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::new]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::new"]
def smallvec.SmallVec.new
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) :
  Result (smallvec.SmallVec A Clause0_Item) :=
  ok ⟨alloc.vec.Vec.new _⟩

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::with_capacity]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 878:4-878:42
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::with_capacity]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::with_capacity"]
def smallvec.SmallVec.with_capacity
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) :
  Std.Usize → Result (smallvec.SmallVec A Clause0_Item) :=
  fun n => do
    let sz ← core.mem.size_of Clause0_Item
    let isizeMax := Usize.max / 2
    if sz.val = 0 ∨ n.val * sz.val ≤ isizeMax then
      ok ⟨alloc.vec.Vec.new _⟩
    else
      fail maximumSizeExceeded

@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::is_empty"]
def smallvec.SmallVec.is_empty
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result Bool :=
  fun v => ok v.data.val.isEmpty

@[rust_fun "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::reserve"]
def std.collections.hash.map.HashMap.reserve
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (_ : core.cmp.Eq K) (_ : core.hash.Hash K)
  (_ : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.map.HashMap K V S A → Std.Usize → Result
    (std.collections.hash.map.HashMap K V S A) :=
  fun m additional => do
    let sz ← core.mem.size_of (K × V)
    let needed := m.contents.entries.length + additional.val
    let isizeMax := Usize.max / 2
    -- hashbrown 0.17.1 panics with capacity overflow if `len + additional` overflows `usize`,
    -- or if the backing table layout (`buckets * (size_of::<(K, V)>() + 1) + 16`) exceeds `isize::MAX`.
    if needed ≤ isizeMax ∧ needed * (sz.val + 1) ≤ isizeMax then
      ok m
    else
      fail maximumSizeExceeded

@[rust_fun
  "std::collections::hash::map::{core::ops::index::Index<std::collections::hash::map::HashMap<@K, @V, @S, @A>, &'0 @Q, @V>}::index"]
def std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
  {K : Type _} {Q : Type _} {V : Type _} {S : Type _} {A : Type _}
  {Clause5_Hasher : Type _} (corecmpEqInst : core.cmp.Eq K) (corehashHashInst :
  core.hash.Hash K) (coreborrowBorrowInst : core.borrow.Borrow K Q)
  (corecmpEqInst1 : core.cmp.Eq Q) (corehashHashInst1 : core.hash.Hash Q)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause5_Hasher) :
  std.collections.hash.map.HashMap K V S A → Q → Result V :=
  fun m key => do
    let found ← std.collections.hash.map.HashMap.get corecmpEqInst corehashHashInst
      corehashBuildHasherInst coreborrowBorrowInst corehashHashInst1 corecmpEqInst1 m key
    match found with
    | some v => ok v
    | none => fail panic

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::len]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 1030:4-1030:30
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::len]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::len"]
def smallvec.SmallVec.len
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result Std.Usize :=
  fun v => ok (alloc.vec.Vec.len v.data)

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::push]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 1215:4-1215:42
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::push]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::push"]
def smallvec.SmallVec.push
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Clause0_Item → Result (smallvec.SmallVec A
    Clause0_Item) :=
  fun v x => do let data ← v.data.push x; ok ⟨data⟩

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::clear]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 1463:4-1463:27
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::clear]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::clear"]
def smallvec.SmallVec.clear
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result (smallvec.SmallVec A Clause0_Item) :=
  fun _ => ok ⟨alloc.vec.Vec.new _⟩

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::from_slice]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 1968:4-1968:48
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::from_slice]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::from_slice"]
def smallvec.SmallVec.from_slice
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) (_ : core.marker.Copy Clause0_Item) :
  Slice Clause0_Item → Result (smallvec.SmallVec A Clause0_Item) :=
  fun s => ok ⟨⟨s⟩⟩

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::extend_from_slice]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2021:4-2021:58
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::extend_from_slice]
    Visibility: public -/
@[rust_fun
  "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::extend_from_slice"]
def smallvec.SmallVec.extend_from_slice
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) (_ : core.marker.Copy Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Slice Clause0_Item → Result
    (smallvec.SmallVec A Clause0_Item) :=
  fun v s =>
    if h : v.data.val.length + s.val.length ≤ Usize.max then
      ok ⟨alloc.vec.Vec.from (v.data.val ++ s.val) (by simpa using h)⟩
    else fail maximumSizeExceeded

/-- [smallvec::{impl core::ops::deref::Deref<[Clause0_Item]> for smallvec::SmallVec<A, Clause0_Item>}::deref]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2077:4-2077:33
    Name pattern: [smallvec::{core::ops::deref::Deref<smallvec::SmallVec<@A, @Clause0_Item>, [@Clause0_Item]>}::deref]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::ops::deref::Deref<smallvec::SmallVec<@A, @Clause0_Item>, [@Clause0_Item]>}::deref"]
def smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result (Slice Clause0_Item) :=
  fun v => ok v.data.slice

/-- [smallvec::{impl core::ops::deref::DerefMut<[Clause0_Item]> for smallvec::SmallVec<A, Clause0_Item>}::deref_mut]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2087:4-2087:45
    Name pattern: [smallvec::{core::ops::deref::DerefMut<smallvec::SmallVec<@A, @Clause0_Item>, [@Clause0_Item]>}::deref_mut]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::ops::deref::DerefMut<smallvec::SmallVec<@A, @Clause0_Item>, [@Clause0_Item]>}::deref_mut"]
def smallvec.SmallVec.Insts.CoreOpsDerefDerefMutSlice.deref_mut
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result ((Slice Clause0_Item) × (Slice
    Clause0_Item → smallvec.SmallVec A Clause0_Item)) :=
  fun v => ok (v.data.slice, fun s => ⟨⟨s⟩⟩)

/-- [smallvec::{impl core::ops::index::Index<I, Clause1_Output> for smallvec::SmallVec<A, Clause0_Item>}::index]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2287:4-2287:43
    Name pattern: [smallvec::{core::ops::index::Index<smallvec::SmallVec<@A, @Clause0_Item>, @I, @Clause1_Output>}::index]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::ops::index::Index<smallvec::SmallVec<@A, @Clause0_Item>, @I, @Clause1_Output>}::index"]
def smallvec.SmallVec.Insts.CoreOpsIndexIndex.index
  {A : Type _} {I : Type _} {Clause0_Item : Type _} {Clause1_Output : Type _}
  (_ : smallvec.Array A Clause0_Item)
  (coresliceindexSliceIndexISliceClause1_OutputInst :
  core.slice.index.SliceIndex I (Slice Clause0_Item) Clause1_Output) :
  smallvec.SmallVec A Clause0_Item → I → Result Clause1_Output :=
  fun v i => coresliceindexSliceIndexISliceClause1_OutputInst.index i v.data.slice

/-- [smallvec::{impl core::iter::traits::collect::FromIterator<Clause0_Item> for smallvec::SmallVec<A, Clause0_Item>}::from_iter]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2310:4-2310:77
    Name pattern: [smallvec::{core::iter::traits::collect::FromIterator<smallvec::SmallVec<@A, @Clause0_Item>, @Clause0_Item>}::from_iter]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::iter::traits::collect::FromIterator<smallvec::SmallVec<@A, @Clause0_Item>, @Clause0_Item>}::from_iter"]
def smallvec.SmallVec.Insts.CoreIterTraitsCollectFromIterator.from_iter
  {A : Type _} {I : Type _} {Clause0_Item : Type _} {Clause1_IntoIter : Type _}
  (_ : smallvec.Array A Clause0_Item)
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator I Clause0_Item Clause1_IntoIter) :
  I → Result (smallvec.SmallVec A Clause0_Item) :=
  fun i => do let data ← alloc.vec.FromIteratorVec.from_iter coreitertraitscollectIntoIteratorInst i; ok ⟨data⟩

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::next]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2494:4-2494:41
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::next]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::next"]
def smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) :
  smallvec.IntoIter A Clause0_Item → Result ((Option Clause0_Item) ×
    (smallvec.IntoIter A Clause0_Item)) :=
  fun it => match it.remaining with
    | [] => ok (none, it)
    | x :: xs => ok (some x, ⟨xs⟩)

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::map]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::map] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::map"]
def smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.map
  {A : Type _} {Clause0_Item : Type _} {B : Type _} {F : Type _} (_ :
  smallvec.Array A Clause0_Item) (_ :
  core.ops.function.FnMut F Clause0_Item B) :
  smallvec.IntoIter A Clause0_Item → F → Result (core.iter.adapters.map.Map
    (smallvec.IntoIter A Clause0_Item) F) :=
  fun it f => ok ⟨it, f⟩

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::all]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::all] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::all"]
def smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.all
  {A : Type _} {Clause0_Item : Type _} {F : Type _} (_ : smallvec.Array
  A Clause0_Item) (coreopsfunctionFnMutFTupleClause0_ItemBoolInst :
  core.ops.function.FnMut F Clause0_Item Bool) :
  smallvec.IntoIter A Clause0_Item → F → Result (Bool × (smallvec.IntoIter A
    Clause0_Item)) :=
  fun it f => do let (r, xs) ← KernelModel.iterAll coreopsfunctionFnMutFTupleClause0_ItemBoolInst f it.remaining; ok (r, ⟨xs⟩)

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::any]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::any] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::any"]
def smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.any
  {A : Type _} {Clause0_Item : Type _} {F : Type _} (_ : smallvec.Array
  A Clause0_Item) (coreopsfunctionFnMutFTupleClause0_ItemBoolInst :
  core.ops.function.FnMut F Clause0_Item Bool) :
  smallvec.IntoIter A Clause0_Item → F → Result (Bool × (smallvec.IntoIter A
    Clause0_Item)) :=
  fun it f => do let (r, xs) ← KernelModel.iterAny coreopsfunctionFnMutFTupleClause0_ItemBoolInst f it.remaining; ok (r, ⟨xs⟩)

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::find]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::find] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::find"]
def smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.find
  {A : Type _} {Clause0_Item : Type _} {P : Type _} (_ : smallvec.Array
  A Clause0_Item) (coreopsfunctionFnMutPTupleShared0Clause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) :
  smallvec.IntoIter A Clause0_Item → P → Result ((Option Clause0_Item) ×
    (smallvec.IntoIter A Clause0_Item)) :=
  fun it f => do let (r, xs) ← KernelModel.iterFind coreopsfunctionFnMutPTupleShared0Clause0_ItemBoolInst f it.remaining; ok (r, ⟨xs⟩)

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::position]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::position] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::position"]
def smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.position
  {A : Type _} {Clause0_Item : Type _} {P : Type _} (_ : smallvec.Array
  A Clause0_Item) (coreopsfunctionFnMutPTupleClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) :
  smallvec.IntoIter A Clause0_Item → P → Result ((Option Std.Usize) ×
    (smallvec.IntoIter A Clause0_Item)) :=
  fun it f => do let (r, xs) ← KernelModel.iterPosition coreopsfunctionFnMutPTupleClause0_ItemBoolInst f it.remaining; ok (r, ⟨xs⟩)

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::sum]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::sum] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::sum"]
def smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.sum
  {A : Type _} {Clause0_Item : Type _} {S : Type _} (ArrayInst : smallvec.Array
  A Clause0_Item) (coreitertraitsaccumSumInst : core.iter.traits.accum.Sum S
  Clause0_Item) :
  smallvec.IntoIter A Clause0_Item → Result S :=
  fun it => coreitertraitsaccumSumInst.sum { next := smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next ArrayInst } it

/-- [smallvec::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, smallvec::IntoIter<A, Clause0_Item>> for smallvec::SmallVec<A, Clause0_Item>}::into_iter]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2547:4-2547:44
    Name pattern: [smallvec::{core::iter::traits::collect::IntoIterator<smallvec::SmallVec<@A, @Clause0_Item>, @Clause0_Item, smallvec::IntoIter<@A, @Clause0_Item>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::iter::traits::collect::IntoIterator<smallvec::SmallVec<@A, @Clause0_Item>, @Clause0_Item, smallvec::IntoIter<@A, @Clause0_Item>>}::into_iter"]
def smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result (smallvec.IntoIter A Clause0_Item) :=
  fun v => ok ⟨v.data.val⟩

/-- [smallvec::{impl core::iter::traits::collect::IntoIterator<&'a Clause0_Item, core::slice::iter::Iter<'a, Clause0_Item>> for &'a smallvec::SmallVec<A, Clause0_Item>}::into_iter]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2565:4-2565:40
    Name pattern: [smallvec::{core::iter::traits::collect::IntoIterator<&'a smallvec::SmallVec<@A, @Clause0_Item>, &'a @Clause0_Item, core::slice::iter::Iter<'a, @Clause0_Item>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::iter::traits::collect::IntoIterator<&'a smallvec::SmallVec<@A, @Clause0_Item>, &'a @Clause0_Item, core::slice::iter::Iter<'a, @Clause0_Item>>}::into_iter"]
def SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
  {A : Type _} {Clause0_Item : Type _} (_ : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result (core.slice.iter.Iter Clause0_Item) :=
  fun v => core.slice.Slice.iter v.data.slice

/-- [smallvec::{impl smallvec::Array<T> for [T; 8usize]}::size]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2688:16-2688:34; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2695:0-2699:1
    Name pattern: [smallvec::{smallvec::Array<[@T; 8], @T>}::size]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::Array<[@T; 8], @T>}::size"]
def ArrayT8.Insts.SmallvecArray.size (_ : Type _) : Result Std.Usize :=
  ok 8#usize

/-- [smallvec::{impl smallvec::Array<T> for [T; 4usize]}::size]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2688:16-2688:34; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2695:0-2699:1
    Name pattern: [smallvec::{smallvec::Array<[@T; 4], @T>}::size]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::Array<[@T; 4], @T>}::size"]
def ArrayT4.Insts.SmallvecArray.size (_ : Type _) : Result Std.Usize :=
  ok 4#usize

/-- [smallvec::{impl smallvec::Array<T> for [T; 16usize]}::size]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2688:16-2688:34; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2695:0-2699:1
    Name pattern: [smallvec::{smallvec::Array<[@T; 16], @T>}::size]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::Array<[@T; 16], @T>}::size"]
def ArrayT16.Insts.SmallvecArray.size (_ : Type _) : Result Std.Usize :=
  ok 16#usize

namespace KernelModel

/-- Lawfulness required for the identity-key specifications. It is a hypothesis about the translated Rust comparison, not an axiom about arbitrary Eq dictionaries. -/
def EqSpec (eq : core.cmp.Eq K) : Prop :=
  ∀ k q, eq.partialEqInst.eq k q = ok (@decide (k = q) (Classical.propDecidable _))

/-- Lawfulness of a borrowed-key view, including termination of Borrow and Eq. -/
def BorrowSpec (borrow : core.borrow.Borrow K Q) (eq : core.cmp.Eq Q) (view : K → Q) : Prop :=
  (∀ k, borrow.borrow k = ok (view k)) ∧ EqSpec eq

theorem search_spec (borrow : core.borrow.Borrow K Q) (eq : core.cmp.Eq Q) (view : K → Q)
    (h : BorrowSpec borrow eq view) (q : Q) (entries : List (K × V)) :
    FiniteMap.search borrow eq q entries = ok (entries.find? (fun p => @decide (view p.1 = q) (Classical.propDecidable _))) := by
  have heq : ∀ k q, eq.partialEqInst.eq k q = ok (@decide (k = q) (Classical.propDecidable _)) := h.2
  induction entries with
  | nil => rfl
  | cons p ps ih =>
    simp only [FiniteMap.search, h.1, bind_ok, heq, List.find?_cons]
    by_cases hp : view p.1 = q <;> simp [hp, ih]

theorem withContents_spec (m : std.collections.hash.map.HashMap K V S A) (c : FiniteMap K V)
    (h : c.entries.length ≤ Usize.max) :
    ∃ m', withContents m c = ok m' ∧ m'.contents = c := by
  exact ⟨⟨c, h⟩, by simp [withContents, h], rfl⟩

/-- Borrowed lookup uses the actual Rust borrowing dictionary and mathematical equality only under its explicit lawfulness hypothesis. -/
@[step] theorem map_get_spec (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K)
    (build : core.hash.BuildHasher S H) (borrow : core.borrow.Borrow K Q)
    (hashQ : core.hash.Hash Q) (eqQ : core.cmp.Eq Q) (view : K → Q)
    (h : BorrowSpec borrow eqQ view) (m : std.collections.hash.map.HashMap K V S A) (q : Q) :
    std.collections.hash.map.HashMap.get eqK hashK build borrow hashQ eqQ m q
      ⦃ r => r = (m.contents.entries.find? (fun p => @decide (view p.1 = q) (Classical.propDecidable _))).map Prod.snd ⦄ := by
  simp [std.collections.hash.map.HashMap.get, search_spec borrow eqQ view h]

@[step] theorem map_contains_spec (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K)
    (build : core.hash.BuildHasher S H) (borrow : core.borrow.Borrow K Q)
    (hashQ : core.hash.Hash Q) (eqQ : core.cmp.Eq Q) (view : K → Q)
    (h : BorrowSpec borrow eqQ view) (m : std.collections.hash.map.HashMap K V S A) (q : Q) :
    std.collections.hash.map.HashMap.contains_key eqK hashK build borrow hashQ eqQ m q
      ⦃ r => r = (m.contents.entries.find? (fun p => @decide (view p.1 = q) (Classical.propDecidable _))).isSome ⦄ := by
  simp [std.collections.hash.map.HashMap.contains_key, search_spec borrow eqQ view h]

theorem search_identity (eqK : core.cmp.Eq K) (h : EqSpec eqK) (m : FiniteMap K V) (k : K) :
    FiniteMap.search ⟨fun k => ok k⟩ eqK k m.entries =
      ok (m.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _))) :=
  search_spec _ _ id ⟨fun _ => rfl, h⟩ k m.entries

theorem find_key (entries : List (K × V)) (k : K) (p : K × V)
    (h : entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _)) = some p) : p.1 = k := by
  have := List.find?_some h
  simpa using this

/-- Insert returns the old binding and replaces exactly the queried value, keeping every other binding. -/
@[step] theorem map_insert_spec (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K)
    (build : core.hash.BuildHasher S H) (hEq : EqSpec eqK)
    (m : std.collections.hash.map.HashMap K V S A) (k : K) (v : V)
    (hSize : m.contents.entries.length + 1 ≤ Usize.max) :
    std.collections.hash.map.HashMap.insert eqK hashK build m k v
      ⦃ old m' => old = m.contents.lookup k ∧ m'.contents.lookup k = some v ∧
        ∀ q, q ≠ k → m'.contents.lookup q = m.contents.lookup q ⦄ := by
  have hp := withContents_spec m (m.contents.put k v)
    (Nat.le_trans (FiniteMap.put_length_le _ _ _) hSize)
  obtain ⟨m', hret, hc⟩ := hp
  simp only [std.collections.hash.map.HashMap.insert, search_identity eqK hEq, bind_ok]
  generalize hf : m.contents.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _)) = found
  cases found with
  | none =>
    simp only [hret, bind_ok, spec_ok]
    refine ⟨?_, ?_, ?_⟩
    · simp [FiniteMap.lookup, hf]
    · simp [hc]
    · intro q hq; simp [hc, hq]
  | some p =>
    have hk := find_key _ _ _ hf
    simp only [hk, hret, bind_ok, spec_ok]
    refine ⟨?_, ?_, ?_⟩
    · simp [FiniteMap.lookup, hf]
    · simp [hc]
    · intro q hq; simp [hc, hq]

/-- Removing a key makes its binding absent; removing an absent key leaves the map unchanged. -/
@[step] theorem map_remove_spec (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K)
    (build : core.hash.BuildHasher S H) (hEq : EqSpec eqK)
    (m : std.collections.hash.map.HashMap K V S A) (k : K) :
    std.collections.hash.map.HashMap.remove eqK hashK build ⟨fun k => ok k⟩ hashK eqK m k
      ⦃ old m' => old = m.contents.lookup k ∧ m'.contents.lookup k = none ⦄ := by
  simp only [std.collections.hash.map.HashMap.remove, search_identity eqK hEq, bind_ok]
  generalize hf : m.contents.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _)) = found
  cases found with
  | none =>
    simp only [spec_ok]
    exact ⟨by simp only [FiniteMap.lookup, hf, Option.map_none],
      by simp only [FiniteMap.lookup, hf, Option.map_none]⟩
  | some p =>
    have hk := find_key _ _ _ hf
    rcases p with ⟨key, value⟩
    change key = k at hk
    subst key
    simp [spec_ok, FiniteMap.lookup, hf, FiniteMap.erase, List.find?_eq_none]

@[step] theorem set_contains_spec (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K)
    (build : core.hash.BuildHasher S H) (hEq : EqSpec eqK)
    (m : std.collections.hash.set.HashSet K S A) (k : K) :
    std.collections.hash.set.HashSet.contains eqK hashK build ⟨fun k => ok k⟩ hashK eqK m k
      ⦃ r => r = (m.map.contents.lookup k).isSome ⦄ := by
  simp only [std.collections.hash.set.HashSet.contains, search_identity eqK hEq, bind_ok,
    spec_ok, FiniteMap.lookup, Option.isSome_map]

@[step] theorem set_insert_spec (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K)
    (build : core.hash.BuildHasher S H) (hEq : EqSpec eqK)
    (m : std.collections.hash.set.HashSet K S A) (k : K)
    (hSize : m.map.contents.entries.length + 1 ≤ Usize.max) :
    std.collections.hash.set.HashSet.insert eqK hashK build m k
      ⦃ fresh m' => fresh = (m.map.contents.lookup k).isNone ∧
        m'.map.contents.lookup k = some () ⦄ := by
  unfold std.collections.hash.set.HashSet.insert
  apply Aeneas.Std.WP.spec_bind (map_insert_spec eqK hashK build hEq m.map k () hSize)
  intro r hr
  rcases r with ⟨old, m'⟩
  have hp : old.isNone = (m.map.contents.lookup k).isNone ∧ m'.contents.lookup k = some () :=
    ⟨congrArg Option.isNone hr.1, hr.2.1⟩
  simpa using hp

@[step] theorem smallvec_len_spec (arr : smallvec.Array A T) (v : smallvec.SmallVec A T) :
    smallvec.SmallVec.len arr v ⦃ n => n.val = v.data.val.length ⦄ := by
  simp [smallvec.SmallVec.len]

@[step] theorem smallvec_push_spec (arr : smallvec.Array A T) (v : smallvec.SmallVec A T)
    (x : T) (h : v.data.val.length < Usize.max) :
    smallvec.SmallVec.push arr v x ⦃ v' => v'.data.val = v.data.val ++ [x] ⦄ := by
  unfold smallvec.SmallVec.push
  apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec v.data x h)
  intro data hd
  simpa only [spec_ok] using hd

@[step] theorem smallvec_index_spec (arr : smallvec.Array A T) (v : smallvec.SmallVec A T)
    (idx : core.slice.index.SliceIndex I (Slice T) O) (i : I) (out : O)
    (h : idx.index i v.data.slice = ok out) :
    smallvec.SmallVec.Insts.CoreOpsIndexIndex.index arr idx v i ⦃ r => r = out ⦄ := by
  simp [smallvec.SmallVec.Insts.CoreOpsIndexIndex.index, h]

@[step] theorem smallvec_next_spec (arr : smallvec.Array A T) (it : smallvec.IntoIter A T) :
    smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next arr it
      ⦃ r it' => r = it.remaining.head? ∧ it'.remaining = it.remaining.tail ⦄ := by
  cases it with
  | mk xs => cases xs <;> simp [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]

@[step] theorem smallvec_into_iter_spec (arr : smallvec.Array A T) (v : smallvec.SmallVec A T) :
    smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter arr v
      ⦃ it => it.remaining = v.data.val ⦄ := by
  simp [smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter]

/-- Hash determinism concerns identical write transcripts, not a numeric hash value or concatenation across write boundaries. -/
theorem fx_finish_deterministic (a b : rustc_hash.FxHasher) (h : a.writes = b.writes) :
    rustc_hash.FxHasher.Insts.CoreHashHasher.finish a =
      rustc_hash.FxHasher.Insts.CoreHashHasher.finish b := by
  simp [rustc_hash.FxHasher.Insts.CoreHashHasher.finish, h]

end KernelModel

namespace KernelModel

theorem lookup_updateValue (m : FiniteMap K V) (k q : K) (v : V) :
    (updateValue m k v).lookup q =
      (m.entries.find? (fun p => @decide (p.1 = q) (Classical.propDecidable _))).map
        (fun p => @ite _ (p.1 = k) (Classical.propDecidable _) v p.2) := by
  simp [FiniteMap.lookup, updateValue, List.find?_map, Function.comp_def]

theorem lookup_updateValue_same (m : FiniteMap K V) (k : K) (old v : V)
    (h : m.lookup k = some old) : (updateValue m k v).lookup k = some v := by
  rw [lookup_updateValue]
  generalize hf : m.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _)) = found
  cases found with
  | none => simp only [FiniteMap.lookup, hf, Option.map_none] at h; contradiction
  | some p => simp [find_key _ _ _ hf]

/-- An entry exposes the old binding, and its backward borrow commits a replacement or insertion at exactly that key. -/
@[step] theorem map_entry_spec (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K)
    (build : core.hash.BuildHasher S H) (hEq : EqSpec eqK)
    (m : std.collections.hash.map.HashMap K V S A) (k : K)
    (hSize : m.contents.entries.length + 1 ≤ Usize.max) :
    std.collections.hash.map.HashMap.entry eqK hashK build m k
      ⦃ e back =>
        (match e with | .Occupied o => some o.value | .Vacant _ => none) = m.contents.lookup k ∧
        ∀ v, (back (match e with
          | .Occupied o => .Occupied {o with value := v}
          | .Vacant o => .Vacant {o with value := some v})).contents.lookup k = some v ⦄ := by
  simp only [std.collections.hash.map.HashMap.entry, search_identity eqK hEq, bind_ok]
  generalize hf : m.contents.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _)) = found
  cases found with
  | none =>
    simp only [hSize, ↓reduceDIte, spec_ok]
    refine ⟨?_, ?_⟩
    · simp only [FiniteMap.lookup, hf, Option.map_none]
    · intro v; exact FiniteMap.lookup_put_same _ _ _
  | some p =>
    simp only [spec_ok]
    have hk := find_key _ _ _ hf
    refine ⟨?_, ?_⟩
    · simp only [FiniteMap.lookup, hf, Option.map_some]
    · intro v
      exact hk ▸ lookup_updateValue_same m.contents k p.2 v
        (by simp only [FiniteMap.lookup, hf, Option.map_some])

@[step] theorem entry_or_insert_spec (e : std.collections.hash.map.Entry K V A) (default : V) :
    std.collections.hash.map.Entry.or_insert e default
      ⦃ value back =>
        value = (match e with | .Occupied o => o.value | .Vacant _ => default) ∧
        ∀ replacement, (match back replacement with
          | .Occupied o => some o.value | .Vacant o => o.value) = some replacement ⦄ := by
  cases e <;> simp [std.collections.hash.map.Entry.or_insert]

@[step] theorem occupied_get_spec (e : std.collections.hash.map.OccupiedEntry K V A) :
    std.collections.hash.map.OccupiedEntry.get e ⦃ v => v = e.value ⦄ := by
  simp [std.collections.hash.map.OccupiedEntry.get]

@[step] theorem vacant_key_spec (e : std.collections.hash.map.VacantEntry K V A) :
    std.collections.hash.map.VacantEntry.key e ⦃ k => k = e.keyValue ⦄ := by
  simp [std.collections.hash.map.VacantEntry.key]

@[step] theorem vacant_insert_spec (e : std.collections.hash.map.VacantEntry K V A) (v : V) :
    std.collections.hash.map.VacantEntry.insert e v
      ⦃ value back => value = v ∧ ∀ x, (back x).keyValue = e.keyValue ∧ (back x).value = some x ⦄ := by
  simp [std.collections.hash.map.VacantEntry.insert]

/-- Each map iterator is an unspecified permutation with no repeated keys. -/
@[step] theorem map_iter_spec (m : std.collections.hash.map.HashMap K V S A) :
    std.collections.hash.map.HashMap.iter m
      ⦃ it => it.remaining.Perm m.contents.entries ∧ (it.remaining.map Prod.fst).Nodup ⦄ := by
  simp only [std.collections.hash.map.HashMap.iter, spec_ok]
  exact ⟨mapOrder_perm m, ((mapOrder_perm m).map Prod.fst).nodup_iff.mpr m.contents.unique⟩

@[step] theorem map_next_spec (it : std.collections.hash.map.Iter K V) :
    std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next it
      ⦃ value it' => value = it.remaining.head? ∧ it'.remaining = it.remaining.tail ⦄ := by
  cases it with
  | mk xs => cases xs <;> simp [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]

/-- IntoIter yields every set member once; its ordering is opaque. -/
@[step] theorem set_into_iter_spec (m : std.collections.hash.set.HashSet T S A) :
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter m
      ⦃ it => it.remaining.Perm (m.map.contents.entries.map Prod.fst) ∧ it.remaining.Nodup ⦄ := by
  simp only [std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, spec_ok]
  exact ⟨setOrder_perm m, (setOrder_perm m).nodup_iff.mpr m.map.contents.unique⟩

@[step] theorem set_next_spec (it : std.collections.hash.set.IntoIter K A) :
    std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it
      ⦃ value it' => value = it.remaining.head? ∧ it'.remaining = it.remaining.tail ⦄ := by
  cases it with
  | mk xs => cases xs <;> simp [std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]

end KernelModel

namespace KernelModel

@[step] theorem smallvec_index_usize_spec (arr : smallvec.Array A T) (v : smallvec.SmallVec A T)
    (i : Std.Usize) (h : i.val < v.data.val.length) :
    smallvec.SmallVec.Insts.CoreOpsIndexIndex.index arr (core.slice.index.SliceIndexUsizeSlice T) v i
      ⦃ x => x = v.data.val[i.val] ⦄ := by
  exact Slice.index_usize_spec v.data.slice i h

@[step] theorem map_len_spec (m : std.collections.hash.map.HashMap K V S A) :
    std.collections.hash.map.HashMap.len m ⦃ n => n.val = m.contents.entries.length ⦄ := by
  simp [std.collections.hash.map.HashMap.len]

@[step] theorem map_capacity_spec (m : std.collections.hash.map.HashMap K V S A) :
    std.collections.hash.map.HashMap.capacity m ⦃ n => m.contents.entries.length ≤ n.val ⦄ := by
  simpa [std.collections.hash.map.HashMap.capacity.eq_source, std.collections.hash.map.HashMap.capacity.source] using mapCapacity_bound m

@[step] theorem map_clear_spec (m : std.collections.hash.map.HashMap K V S A) :
    std.collections.hash.map.HashMap.clear m
      ⦃ m' => m'.contents.entries = [] ⦄ := by
  simp [std.collections.hash.map.HashMap.clear, FiniteMap.empty]

@[step] theorem fx_write_spec (h : rustc_hash.FxHasher) (s : Slice Std.U8) :
    rustc_hash.FxHasher.Insts.CoreHashHasher.write h s
      ⦃ h' => h'.writes = h.writes ++ [s.val] ⦄ := by
  simp [rustc_hash.FxHasher.Insts.CoreHashHasher.write]

end KernelModel

namespace KernelModel

theorem FiniteMap.lookup_erase_other (m : FiniteMap K V) (k q : K) (h : q ≠ k) :
    (m.erase k).lookup q = m.lookup q := by
  simp only [lookup, erase, List.find?_filter]
  congr 2
  funext p
  by_cases hp : p.1 = q
  · simp [hp, h]
  · simp [hp]

/-- Removal preserves every other binding. -/
@[step] theorem map_remove_other_spec (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K)
    (build : core.hash.BuildHasher S H) (hEq : EqSpec eqK)
    (m : std.collections.hash.map.HashMap K V S A) (k q : K) (h : q ≠ k) :
    std.collections.hash.map.HashMap.remove eqK hashK build ⟨fun k => ok k⟩ hashK eqK m k
      ⦃ _ m' => m'.contents.lookup q = m.contents.lookup q ⦄ := by
  simp only [std.collections.hash.map.HashMap.remove, search_identity eqK hEq, bind_ok]
  generalize hf : m.contents.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _)) = found
  cases found with
  | none => simp
  | some p =>
    have hk := find_key _ _ _ hf
    rcases p with ⟨key, value⟩
    change key = k at hk
    subst key
    simpa using FiniteMap.lookup_erase_other m.contents k q h

@[step] theorem smallvec_from_slice_spec (arr : smallvec.Array A T) (copy : core.marker.Copy T)
    (s : Slice T) :
    smallvec.SmallVec.from_slice arr copy s ⦃ v => v.data.val = s.val ⦄ := by
  simp [smallvec.SmallVec.from_slice, alloc.vec.Vec.val]

end KernelModel

/-- Set removal uses the supplied Rust borrowing and equality dictionaries and
preserves the original capacity, as map removal does. -/
@[rust_fun "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::remove"]
def std.collections.hash.set.HashSet.remove
    {T S A Q H : Type} (eqT : core.cmp.Eq T) (hashT : core.hash.Hash T)
    (build : core.hash.BuildHasher S H) (borrow : core.borrow.Borrow T Q)
    (hashQ : core.hash.Hash Q) (eqQ : core.cmp.Eq Q)
    (set : std.collections.hash.set.HashSet T S A) (key : Q) :
    Result (Bool × std.collections.hash.set.HashSet T S A) := do
  let (old, map) ← std.collections.hash.map.HashMap.remove eqT hashT build borrow hashQ eqQ set.map key
  ok (old.isSome, ⟨map⟩)

/-- Cloning a set clones its keys through the Rust dictionary. The unit map
payload is unchanged; allocation capacity follows the map clone model. -/
@[rust_fun "std::collections::hash::set::{core::clone::Clone<std::collections::hash::set::HashSet<@T, @S, @A>>}::clone"]
def std.collections.hash.set.HashSet.Insts.CoreCloneClone.clone
    {T S A : Type} (cloneT : core.clone.Clone T) (cloneS : core.clone.Clone S)
    (cloneA : core.clone.Clone A) (set : std.collections.hash.set.HashSet T S A) :
    Result (std.collections.hash.set.HashSet T S A) := do
  let map ← std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone
    cloneT { clone := fun x => ok x, clone_from := fun _ source => ok source } cloneS cloneA set.map
  ok ⟨map⟩

@[rust_fun "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::len"]
def std.collections.hash.set.HashSet.len {T S A : Type _} (set : std.collections.hash.set.HashSet T S A) :
    Result Usize := std.collections.hash.map.HashMap.len set.map

@[rust_fun "std::collections::hash::map::{core::iter::traits::collect::IntoIterator<&'a std::collections::hash::map::HashMap<@K, @V, @S, @A>, (&'a @K, &'a @V), std::collections::hash::map::Iter<'a, @K, @V>>}::into_iter"]
def SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
    {K V S A : Type _} (map : std.collections.hash.map.HashMap K V S A) :
    Result (std.collections.hash.map.Iter K V) := std.collections.hash.map.HashMap.iter map

@[rust_fun "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::keys"]
def std.collections.hash.map.HashMap.keys
    {K V S A : Type _} (map : std.collections.hash.map.HashMap K V S A) :
    Result (std.collections.hash.map.Keys K V) :=
  ok ⟨(KernelModel.mapOrder map).map Prod.fst⟩

@[rust_fun "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Keys<'a, @K, @V>, &'a @K>}::next"]
def std.collections.hash.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next
    {K V : Type _} (it : std.collections.hash.map.Keys K V) :
    Result ((Option K) × (std.collections.hash.map.Keys K V)) :=
  match it.remaining with
  | [] => ok (none, it)
  | x :: xs => ok (some x, ⟨xs⟩)

@[rust_fun "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::clear"]
def std.collections.hash.set.HashSet.clear
    {T S A : Type _} (set : std.collections.hash.set.HashSet T S A) :
    Result (std.collections.hash.set.HashSet T S A) := do
  let m ← std.collections.hash.map.HashMap.clear set.map
  ok ⟨m⟩

@[rust_fun "std::collections::hash::set::{core::iter::traits::collect::IntoIterator<&'a std::collections::hash::set::HashSet<@T, @S, @A>, &'a @T, std::collections::hash::set::Iter<'a, @T>>}::into_iter"]
def SharedAHashSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
    {T S A : Type _} (set : std.collections.hash.set.HashSet T S A) :
    Result (std.collections.hash.set.Iter T) :=
  ok ⟨KernelModel.setOrder set⟩

@[rust_fun "std::collections::hash::set::{core::iter::traits::iterator::Iterator<std::collections::hash::set::Iter<'a, @K>, &'a @K>}::next"]
def std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK.next
    {K : Type _} (it : std.collections.hash.set.Iter K) :
    Result ((Option K) × (std.collections.hash.set.Iter K)) :=
  match it.remaining with
  | [] => ok (none, it)
  | x :: xs => ok (some x, ⟨xs⟩)

@[rust_fun "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, alloc::alloc::Global>}::new"]
def alloc.collections.vec_deque.VecDequeTGlobal.new (T : Type _) :
    Result (alloc.collections.vec_deque.VecDeque T alloc.alloc.Global) :=
  ok ⟨[]⟩

@[rust_fun "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::push_back"]
def alloc.collections.vec_deque.VecDeque.push_back
    {T A : Type _} (q : alloc.collections.vec_deque.VecDeque T A) (x : T) :
    Result (alloc.collections.vec_deque.VecDeque T A) :=
  ok ⟨q.items ++ [x]⟩

@[rust_fun "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::pop_front"]
def alloc.collections.vec_deque.VecDeque.pop_front
    {T A : Type _} (q : alloc.collections.vec_deque.VecDeque T A) :
    Result ((Option T) × (alloc.collections.vec_deque.VecDeque T A)) :=
  match q.items with
  | [] => ok (none, q)
  | x :: xs => ok (some x, ⟨xs⟩)

@[rust_fun "smallvec::{smallvec::SmallVec<@A>}::as_slice"]
def smallvec.SmallVec.as_slice
    {A Clause0_Item : Type _} (_ : smallvec.Array A Clause0_Item)
    (v : smallvec.SmallVec A Clause0_Item) : Result (Slice Clause0_Item) :=
  ok v.data.slice

@[rust_fun "smallvec::{smallvec::SmallVec<@A>}::into_vec"]
def smallvec.SmallVec.into_vec
    {A Clause0_Item : Type _} (_ : smallvec.Array A Clause0_Item)
    (v : smallvec.SmallVec A Clause0_Item) : Result (alloc.vec.Vec Clause0_Item) :=
  ok v.data

@[rust_fun "alloc::string::{core::convert::AsRef<alloc::string::String, std::ffi::os_str::OsStr>}::as_ref"]
def alloc.string.String.Insts.CoreConvertAsRefOsStr.as_ref (s : String) :
    Result std.ffi.os_str.OsStr := do
  let bytes ← alloc.string.String.as_bytes s
  ok ⟨bytes.val⟩

@[rust_fun "std::ffi::os_str::{std::ffi::os_str::OsStr}::to_os_string"]
def std.ffi.os_str.OsStr.to_os_string (s : std.ffi.os_str.OsStr) :
    Result std.ffi.os_str.OsString :=
  ok ⟨s.bytes⟩

@[rust_fun "std::ffi::os_str::{std::ffi::os_str::OsString}::push"]
def std.ffi.os_str.OsString.push
    {T : Type _} (asRef : core.convert.AsRef T std.ffi.os_str.OsStr)
    (dst : std.ffi.os_str.OsString) (s : T) : Result std.ffi.os_str.OsString := do
  let src ← asRef.as_ref s
  ok ⟨dst.bytes ++ src.bytes⟩
