module
public import KernelModel.Std
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open Kernel

/-!
## Primitive `Hash::hash` dispatch boundaries and composite `Hash::hash` delegations

The imported `Hasher` dictionary exposes only `write` and `finish`, and `Hash` exposes only
`hash`; typed primitive writes (`write_u32`, `write_str`, `write_length_prefix`, etc.) are
erased from the trait dictionary. The 9 primitive `Hash::hash` declarations remain explicit
boundaries; composite delegations (`Pair`, `TupleTBC`, `TupleTBCD`, `Box`, `String`, `Vec`)
are pure Lean definitions calling their component dictionaries.
-/

@[rust_fun "core::hash::impls::{core::hash::Hash<u8>}::hash"]
axiom U8.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U8 → H → Result H

@[rust_fun "core::hash::impls::{core::hash::Hash<u32>}::hash"]
axiom U32.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U32 → H → Result H

@[rust_fun "core::hash::impls::{core::hash::Hash<usize>}::hash"]
axiom Usize.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.Usize → H → Result H

@[rust_fun "core::hash::impls::{core::hash::Hash<u64>}::hash"]
axiom U64.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U64 → H → Result H

@[rust_fun "core::hash::impls::{core::hash::Hash<u128>}::hash"]
axiom U128.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U128 → H → Result H

@[rust_fun "core::hash::impls::{core::hash::Hash<isize>}::hash"]
axiom Isize.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.Isize → H → Result H

@[rust_fun "core::hash::impls::{core::hash::Hash<bool>}::hash"]
axiom Bool.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Bool → H → Result H

@[rust_fun "core::hash::impls::{core::hash::Hash<str>}::hash"]
axiom Str.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Str → H → Result H

@[rust_fun "core::hash::impls::{core::hash::Hash<[@T]>}::hash"]
axiom Slice.Insts.CoreHashHash.hash
  {T : Type _} {H : Type _} (HashInst : core.hash.Hash T) (HasherInst :
  core.hash.Hasher H) :
  Slice T → H → Result H

@[rust_fun "core::option::{core::hash::Hash<core::option::Option<@T>>}::hash"]
axiom core.option.Option.Insts.CoreHashHash.hash
  {T : Type _} {H : Type _} (corehashHashInst : core.hash.Hash T)
  (corehashHasherInst : core.hash.Hasher H) :
  Option T → H → Result H

@[rust_fun "num_bigint::biguint::{core::hash::Hash<num_bigint::biguint::BigUint>}::hash"]
axiom num_bigint.biguint.BigUint.Insts.CoreHashHash.hash
  {H : Type _} (corehashHasherInst : core.hash.Hasher H) :
  num_bigint.biguint.BigUint → H → Result H

/-! ### Pure composite `Hash::hash` delegations -/

@[rust_fun "core::hash::impls::{core::hash::Hash<(@T, @B)>}::hash"]
def Pair.Insts.CoreHashHash.hash
  {T : Type _} {B : Type _} {S : Type _}
  (HashInst : core.hash.Hash T) (HashInst1 : core.hash.Hash B)
  (HasherInst : core.hash.Hasher S) :
  (T × B) → S → Result S :=
  fun (a, b) state => do
    let state ← HashInst.hash HasherInst a state
    HashInst1.hash HasherInst b state

@[rust_fun "core::hash::impls::{core::hash::Hash<(@T, @B, @C)>}::hash"]
def TupleTBC.Insts.CoreHashHash.hash
  {T : Type _} {B : Type _} {C : Type _} {S : Type _}
  (HashInst : core.hash.Hash T) (HashInst1 : core.hash.Hash B)
  (HashInst2 : core.hash.Hash C) (HasherInst : core.hash.Hasher S) :
  (T × B × C) → S → Result S :=
  fun (a, b, c) state => do
    let state ← HashInst.hash HasherInst a state
    let state ← HashInst1.hash HasherInst b state
    HashInst2.hash HasherInst c state

@[rust_fun "core::hash::impls::{core::hash::Hash<(@T, @B, @C, @D)>}::hash"]
def TupleTBCD.Insts.CoreHashHash.hash
  {T : Type _} {B : Type _} {C : Type _} {D : Type _} {S : Type _}
  (HashInst : core.hash.Hash T) (HashInst1 : core.hash.Hash B)
  (HashInst2 : core.hash.Hash C) (HashInst3 : core.hash.Hash D)
  (HasherInst : core.hash.Hasher S) :
  (T × B × C × D) → S → Result S :=
  fun (a, b, c, d) state => do
    let state ← HashInst.hash HasherInst a state
    let state ← HashInst1.hash HasherInst b state
    let state ← HashInst2.hash HasherInst c state
    HashInst3.hash HasherInst d state

@[rust_fun "alloc::boxed::{core::hash::Hash<alloc::boxed::Box<@T, @A>>}::hash"]
def Box.Insts.CoreHashHash.hash
  {T : Type _} (_ : Type _) {H : Type _}
  (corehashHashInst : core.hash.Hash T) (corehashHasherInst : core.hash.Hasher H) :
  T → H → Result H :=
  fun value state => corehashHashInst.hash corehashHasherInst value state

@[rust_fun "alloc::string::{core::hash::Hash<alloc::string::String>}::hash"]
noncomputable def alloc.string.String.Insts.CoreHashHash.hash
  {H : Type _} (corehashHasherInst : core.hash.Hasher H) :
  String → H → Result H :=
  fun value state => do
    let bytes ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref value
    Str.Insts.CoreHashHash.hash corehashHasherInst bytes state

@[rust_fun "core::array::{core::hash::Hash<[@T; @N]>}::hash"]
noncomputable def Array.Insts.CoreHashHash.hash
    {T H : Type _} {N : Std.Usize} (hash : core.hash.Hash T) (hasher : core.hash.Hasher H) :
    Array T N → H → Result H :=
  fun a => Slice.Insts.CoreHashHash.hash hash hasher (Array.to_slice a)

@[rust_fun "alloc::vec::{core::hash::Hash<alloc::vec::Vec<@T, @A>>}::hash"]
noncomputable def alloc.vec.Vec.Insts.CoreHashHash.hash
  {T : Type _} (_ : Type _) {H : Type _}
  (corehashHashInst : core.hash.Hash T) (corehashHasherInst : core.hash.Hasher H) :
  alloc.vec.Vec T → H → Result H :=
  fun value state =>
    Slice.Insts.CoreHashHash.hash corehashHashInst corehashHasherInst value.slice state

@[rust_fun "core::hash::impls::{core::hash::Hash<&'0 @T>}::hash"]
def Shared0T.Insts.CoreHashHash.hash
  {T : Type _} {H : Type _}
  (HashInst : core.hash.Hash T) (HasherInst : core.hash.Hasher H) :
  T → H → Result H :=
  fun value state => HashInst.hash HasherInst value state

@[trait_default, rust_fun "core::hash::BuildHasher::hash_one"]
def core.hash.BuildHasher.hash_one.default
  {Self : Type _} {T : Type _} {Clause0_Hasher : Type _}
  (BuildHasherInst : core.hash.BuildHasher Self Clause0_Hasher)
  (HashInst : core.hash.Hash T)
  (HasherInst : core.hash.Hasher Clause0_Hasher) :
  Self → T → Result Std.U64 :=
  fun bh value => do
    let h ← BuildHasherInst.build_hasher bh
    let h ← HashInst.hash HasherInst value h
    HasherInst.finish h
