module
public import Kernel.Types
@[expose] public section
open Aeneas Aeneas.Std Result Error
open Kernel

namespace num_bigint.biguint.BigUint

/-- Interpret little-endian base-2^32 words, including redundant high zeros. -/
def digitsValue (digits : List Std.U32) : Nat :=
  digits.foldr (fun digit rest => digit.val + 4294967296 * rest) 0

/-- Canonical little-endian base-2^32 words. Zero has no words. -/
def digits (n : Nat) : List Std.U32 :=
  if h : n = 0 then []
  else Std.U32.ofNatCore (n % 4294967296) (by simpa [UScalarTy.numBits] using Nat.mod_lt n (by decide : 0 < 4294967296)) ::
    digits (n / 4294967296)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Accumulate ASCII decimal digits, ignoring underscores after the first digit. -/
def decimalTail : List Std.U8 → Nat → core.result.Result BigUint num_bigint.ParseBigIntError
  | [], n => .Ok ⟨n⟩
  | c :: cs, n =>
    if c.val = 95 then decimalTail cs n
    else if 48 ≤ c.val ∧ c.val ≤ 57 then decimalTail cs (10 * n + (c.val - 48))
    else .Err ⟨.InvalidDigit⟩

/-- Remove the optional leading ASCII plus sign. A second plus is an invalid digit. -/
def decimalBody (bytes : List Std.U8) : List Std.U8 :=
  match bytes with
  | c :: cs => if c.val = 43 then cs else bytes
  | [] => []

/-- Decimal `FromStr` grammar: one optional plus, a required first digit, then digits or underscores. Only ASCII digits are accepted. -/
def parseDecimal (bytes : List Std.U8) : core.result.Result BigUint num_bigint.ParseBigIntError :=
  match decimalBody bytes with
  | [] => .Err ⟨.Empty⟩
  | c :: cs => if c.val = 95 then .Err ⟨.InvalidDigit⟩ else decimalTail (c :: cs) 0

/-- Canonical decimal text passed to Rust's integral formatter. -/
def decimal (a : BigUint) : String := toString a.val

end num_bigint.biguint.BigUint

namespace num_bigint.Model

/-- The Rust `Formatter::pad_integral(true, "", digits)` I/O boundary. The formatter retains its flags and arbitrary user-supplied sink; this uninterpreted operation permits every sink outcome, including errors, and asserts neither successful output nor an unchanged formatter. The digits supplied by the BigUint model are exact canonical decimals. -/
axiom padUnsignedDecimal (digits : String) (formatter : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- The derived Debug struct builder's I/O boundary for `ParseBigIntError { kind: … }`. The field is the exact variant name; the opaque formatter controls pretty printing and the user-supplied sink. Every sink outcome is permitted, with no success or state-preservation assertion. -/
axiom debugParseError (kind : String) (formatter : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end num_bigint.Model

/-- The exact enum variant printed in the `kind` field of a parse error. -/
def num_bigint.ParseBigIntError.debugKind (e : num_bigint.ParseBigIntError) : String :=
  match e.kind with
  | .Empty => "Empty"
  | .InvalidDigit => "InvalidDigit"

@[rust_fun
  "num_bigint::biguint::addition::{core::ops::arith::Add<&'0 num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::add"]
def Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add (a b : num_bigint.biguint.BigUint) :
  Result
    num_bigint.biguint.BigUint :=
  .ok ⟨a.val + b.val⟩

@[simp] theorem Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec (a b : num_bigint.biguint.BigUint) :
    Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add a b =
      (.ok ⟨a.val + b.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::addition::{core::ops::arith::Add<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::add"]
def num_bigint.biguint.BigUint.Insts.CoreOpsArithAddBigUintBigUint.add (a b : num_bigint.biguint.BigUint) :
  Result
    num_bigint.biguint.BigUint :=
  .ok ⟨a.val + b.val⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsArithAddBigUintBigUint.add a b =
      (.ok ⟨a.val + b.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::addition::{core::ops::arith::AddAssign<num_bigint::biguint::BigUint, u32>}::add_assign"]
def num_bigint.biguint.BigUint.Insts.CoreOpsArithAddAssignU32.add_assign
    (a : num_bigint.biguint.BigUint) (b : Std.U32) : Result num_bigint.biguint.BigUint :=
  .ok ⟨a.val + b.val⟩

@[rust_fun
  "num_bigint::biguint::addition::{core::ops::arith::Add<&'0 num_bigint::biguint::BigUint, u64, num_bigint::biguint::BigUint>}::add"]
def Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add (a : num_bigint.biguint.BigUint) (b : Std.U64) :
  Result num_bigint.biguint.BigUint :=
  .ok ⟨a.val + b.val⟩

@[simp] theorem Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add_spec (a : num_bigint.biguint.BigUint) (b : Std.U64) :
    Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add a b =
      (.ok ⟨a.val + b.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::bits::{core::ops::bit::BitAnd<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::bitand"]
def num_bigint.biguint.BigUint.Insts.CoreOpsBitBitAndBigUintBigUint.bitand (a b : num_bigint.biguint.BigUint) :
  Result
    num_bigint.biguint.BigUint :=
  .ok ⟨Nat.land a.val b.val⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreOpsBitBitAndBigUintBigUint.bitand_spec (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsBitBitAndBigUintBigUint.bitand a b =
      (.ok ⟨Nat.land a.val b.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::bits::{core::ops::bit::BitOr<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::bitor"]
def num_bigint.biguint.BigUint.Insts.CoreOpsBitBitOrBigUintBigUint.bitor (a b : num_bigint.biguint.BigUint) :
  Result
    num_bigint.biguint.BigUint :=
  .ok ⟨Nat.lor a.val b.val⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreOpsBitBitOrBigUintBigUint.bitor_spec (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsBitBitOrBigUintBigUint.bitor a b =
      (.ok ⟨Nat.lor a.val b.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::bits::{core::ops::bit::BitXor<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::bitxor"]
def num_bigint.biguint.BigUint.Insts.CoreOpsBitBitXorBigUintBigUint.bitxor (a b : num_bigint.biguint.BigUint) :
  Result
    num_bigint.biguint.BigUint :=
  .ok ⟨Nat.xor a.val b.val⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreOpsBitBitXorBigUintBigUint.bitxor_spec (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsBitBitXorBigUintBigUint.bitxor a b =
      (.ok ⟨Nat.xor a.val b.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::convert::{core::str::traits::FromStr<num_bigint::biguint::BigUint, num_bigint::ParseBigIntError>}::from_str"]
def num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError.from_str (s : Str) :
  Result (core.result.Result num_bigint.biguint.BigUint
    num_bigint.ParseBigIntError) :=
  .ok (num_bigint.biguint.BigUint.parseDecimal s.val)

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError.from_str_spec (s : Str) :
    num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError.from_str s =
      (.ok (num_bigint.biguint.BigUint.parseDecimal s.val)) := rfl

@[rust_fun
  "num_bigint::biguint::convert::{num_traits::cast::ToPrimitive<num_bigint::biguint::BigUint>}::to_u64"]
def num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64 (a : num_bigint.biguint.BigUint) :
  Result (Option Std.U64) :=
  .ok (UScalar.tryMkOpt .U64 a.val)

@[simp] theorem num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64_spec (a : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64 a =
      (.ok (UScalar.tryMkOpt .U64 a.val)) := rfl

@[rust_fun
  "num_bigint::biguint::convert::{num_traits::cast::ToPrimitive<num_bigint::biguint::BigUint>}::to_i64"]
def num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_i64 (a : num_bigint.biguint.BigUint) :
  Result (Option Std.I64) :=
  .ok (IScalar.tryMkOpt .I64 a.val)

@[simp] theorem num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_i64_spec (a : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_i64 a =
      (.ok (IScalar.tryMkOpt .I64 a.val)) := rfl

@[rust_fun
  "num_bigint::biguint::convert::{num_traits::cast::ToPrimitive<num_bigint::biguint::BigUint>}::to_u32"]
def num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u32 (a : num_bigint.biguint.BigUint) :
  Result (Option Std.U32) :=
  .ok (UScalar.tryMkOpt .U32 a.val)

@[simp] theorem num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u32_spec (a : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u32 a =
      (.ok (UScalar.tryMkOpt .U32 a.val)) := rfl

@[rust_fun
  "num_bigint::biguint::convert::{core::convert::From<num_bigint::biguint::BigUint, u32>}::from"]
def num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from (a : Std.U32) :
  Result num_bigint.biguint.BigUint :=
  .ok ⟨a.val⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from_spec (a : Std.U32) :
    num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from a =
      (.ok ⟨a.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::convert::{core::convert::From<num_bigint::biguint::BigUint, u64>}::from"]
def num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from (a : Std.U64) :
  Result num_bigint.biguint.BigUint :=
  .ok ⟨a.val⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from_spec (a : Std.U64) :
    num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from a =
      (.ok ⟨a.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::division::{core::ops::arith::Div<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::div"]
def num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div (a b : num_bigint.biguint.BigUint) :
  Result
    num_bigint.biguint.BigUint :=
  if b.val = 0 then .fail .panic else .ok ⟨a.val / b.val⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div_spec (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div a b =
      (if b.val = 0 then .fail .panic else .ok ⟨a.val / b.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::division::{core::ops::arith::Rem<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::rem"]
def num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem (a b : num_bigint.biguint.BigUint) :
  Result
    num_bigint.biguint.BigUint :=
  if b.val = 0 then .fail .panic else .ok ⟨a.val % b.val⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem_spec (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem a b =
      (if b.val = 0 then .fail .panic else .ok ⟨a.val % b.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::multiplication::{core::ops::arith::Mul<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::mul"]
def num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul (a b : num_bigint.biguint.BigUint) :
  Result
    num_bigint.biguint.BigUint :=
  .ok ⟨a.val * b.val⟩

@[rust_fun
  "num_bigint::biguint::multiplication::{core::ops::arith::Mul<num_bigint::biguint::BigUint, &'0 num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::mul"]
def num_bigint.biguint.BigUint.Insts.CoreOpsArithMulShared0BigUintBigUint.mul :
    num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result num_bigint.biguint.BigUint :=
  num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul_spec (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul a b =
      (.ok ⟨a.val * b.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::shift::{core::ops::bit::Shl<num_bigint::biguint::BigUint, u32, num_bigint::biguint::BigUint>}::shl"]
def num_bigint.biguint.BigUint.Insts.CoreOpsBitShlU32BigUint.shl (a : num_bigint.biguint.BigUint) (b : Std.U32) :
  Result num_bigint.biguint.BigUint :=
  .ok ⟨a.val * 2 ^ b.val⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreOpsBitShlU32BigUint.shl_spec (a : num_bigint.biguint.BigUint) (b : Std.U32) :
    num_bigint.biguint.BigUint.Insts.CoreOpsBitShlU32BigUint.shl a b =
      (.ok ⟨a.val * 2 ^ b.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::subtraction::{core::ops::arith::Sub<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::sub"]
def num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub (a b : num_bigint.biguint.BigUint) :
  Result
    num_bigint.biguint.BigUint :=
  if b.val ≤ a.val then .ok ⟨a.val - b.val⟩ else .fail .panic

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub_spec (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub a b =
      (if b.val ≤ a.val then .ok ⟨a.val - b.val⟩ else .fail .panic) := rfl

@[rust_fun
  "num_bigint::biguint::subtraction::{core::ops::arith::Sub<&'0 num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::sub"]
def Shared0BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub (a b : num_bigint.biguint.BigUint) :
  Result
    num_bigint.biguint.BigUint :=
  if b.val ≤ a.val then .ok ⟨a.val - b.val⟩ else .fail .panic

@[simp] theorem Shared0BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub_spec (a b : num_bigint.biguint.BigUint) :
    Shared0BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub a b =
      (if b.val ≤ a.val then .ok ⟨a.val - b.val⟩ else .fail .panic) := rfl

@[rust_fun
  "num_bigint::biguint::{core::clone::Clone<num_bigint::biguint::BigUint>}::clone"]
def num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone (a : num_bigint.biguint.BigUint) :
  Result num_bigint.biguint.BigUint :=
  .ok a

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone_spec (a : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone a =
      (.ok a) := rfl

@[rust_fun
  "num_bigint::biguint::{core::cmp::PartialEq<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::eq"]
def num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq (a b : num_bigint.biguint.BigUint) :
  Result Bool :=
  .ok (decide (a.val = b.val))

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq_spec (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq a b =
      (.ok (decide (a.val = b.val))) := rfl

@[rust_fun
  "num_bigint::biguint::{core::cmp::PartialOrd<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::partial_cmp"]
def num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint.partial_cmp (a b : num_bigint.biguint.BigUint) :
  Result (Option
    Ordering) :=
  .ok (some (compare a.val b.val))

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint.partial_cmp_spec (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint.partial_cmp a b =
      (.ok (some (compare a.val b.val))) := rfl

@[rust_fun
  "num_bigint::biguint::{core::fmt::Debug<num_bigint::biguint::BigUint>}::fmt"]
noncomputable def num_bigint.biguint.BigUint.Insts.CoreFmtDebug.fmt (a : num_bigint.biguint.BigUint) (f : core.fmt.Formatter) :
  Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter) :=
  num_bigint.Model.padUnsignedDecimal a.decimal f

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreFmtDebug.fmt_spec (a : num_bigint.biguint.BigUint) (f : core.fmt.Formatter) :
    num_bigint.biguint.BigUint.Insts.CoreFmtDebug.fmt a f =
      (num_bigint.Model.padUnsignedDecimal a.decimal f) := rfl

@[rust_fun
  "num_bigint::biguint::{core::fmt::Display<num_bigint::biguint::BigUint>}::fmt"]
noncomputable def num_bigint.biguint.BigUint.Insts.CoreFmtDisplay.fmt (a : num_bigint.biguint.BigUint) (f : core.fmt.Formatter) :
  Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter) :=
  num_bigint.Model.padUnsignedDecimal a.decimal f

@[simp] theorem num_bigint.biguint.BigUint.Insts.CoreFmtDisplay.fmt_spec (a : num_bigint.biguint.BigUint) (f : core.fmt.Formatter) :
    num_bigint.biguint.BigUint.Insts.CoreFmtDisplay.fmt a f =
      (num_bigint.Model.padUnsignedDecimal a.decimal f) := rfl

@[rust_fun
  "num_bigint::biguint::{num_traits::identities::Zero<num_bigint::biguint::BigUint>}::zero"]
def num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero  :
  Result num_bigint.biguint.BigUint :=
  .ok ⟨0⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero_spec  :
    num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero  =
      (.ok ⟨0⟩) := rfl

@[rust_fun
  "num_bigint::biguint::{num_traits::identities::Zero<num_bigint::biguint::BigUint>}::is_zero"]
def num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero (a : num_bigint.biguint.BigUint) :
  Result Bool :=
  .ok (decide (a.val = 0))

@[simp] theorem num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero_spec (a : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero a =
      (.ok (decide (a.val = 0))) := rfl

@[rust_fun
  "num_bigint::biguint::{num_traits::identities::One<num_bigint::biguint::BigUint>}::one"]
def num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one  :
  Result num_bigint.biguint.BigUint :=
  .ok ⟨1⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one_spec  :
    num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one  =
      (.ok ⟨1⟩) := rfl

@[rust_fun
  "num_bigint::biguint::{num_traits::identities::One<num_bigint::biguint::BigUint>}::is_one"]
def num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.is_one (a : num_bigint.biguint.BigUint) :
    Result Bool := .ok (decide (a.val = 1))

@[rust_fun
  "num_bigint::biguint::{num_integer::Integer<num_bigint::biguint::BigUint, num_bigint::ParseBigIntError>}::gcd"]
def num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.gcd (a b : num_bigint.biguint.BigUint) :
  Result
    num_bigint.biguint.BigUint :=
  .ok ⟨Nat.gcd a.val b.val⟩

@[simp] theorem num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.gcd_spec (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.gcd a b =
      (.ok ⟨Nat.gcd a.val b.val⟩) := rfl

@[rust_fun "num_bigint::biguint::{num_bigint::biguint::BigUint}::new"]
def num_bigint.biguint.BigUint.new (v : alloc.vec.Vec Std.U32) :
  Result num_bigint.biguint.BigUint :=
  .ok ⟨num_bigint.biguint.BigUint.digitsValue v.val⟩

@[simp] theorem num_bigint.biguint.BigUint.new_spec (v : alloc.vec.Vec Std.U32) :
    num_bigint.biguint.BigUint.new v =
      (.ok ⟨num_bigint.biguint.BigUint.digitsValue v.val⟩) := rfl

@[rust_fun
  "num_bigint::biguint::{num_bigint::biguint::BigUint}::to_u32_digits"]
def num_bigint.biguint.BigUint.to_u32_digits (a : num_bigint.biguint.BigUint) :
  Result (alloc.vec.Vec Std.U32) :=
  if h : (num_bigint.biguint.BigUint.digits a.val).length ≤ Std.Usize.max then
    .ok (alloc.vec.Vec.from (num_bigint.biguint.BigUint.digits a.val) h)
  else .fail .panic

@[simp] theorem num_bigint.biguint.BigUint.to_u32_digits_spec (a : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.to_u32_digits a =
      (if h : (num_bigint.biguint.BigUint.digits a.val).length ≤ Std.Usize.max then
    .ok (alloc.vec.Vec.from (num_bigint.biguint.BigUint.digits a.val) h)
  else .fail .panic) := rfl

/-- Bit length on the 64-bit extraction target. The digit-width product
is checked before the high digit's leading zeros are subtracted. -/
@[rust_fun "num_bigint::biguint::{num_bigint::biguint::BigUint}::bits"]
def num_bigint.biguint.BigUint.bits (a : num_bigint.biguint.BigUint) : Result Std.U64 :=
  let length := if a.val = 0 then 0 else a.val.log2 + 1
  let digitWidth := ((length + 63) / 64) * 64
  if h : digitWidth ≤ U64.max then
    have bound : length ≤ U64.max := by
      have fits : length ≤ digitWidth := by dsimp [digitWidth]; omega
      exact fits.trans h
    .ok (U64.ofNatCore length (by scalar_tac))
  else .fail .integerOverflow

@[rust_fun "num_bigint::biguint::{num_bigint::biguint::BigUint}::pow"]
def num_bigint.biguint.BigUint.pow (a : num_bigint.biguint.BigUint) (b : Std.U32) :
  Result num_bigint.biguint.BigUint :=
  .ok ⟨a.val ^ b.val⟩

@[simp] theorem num_bigint.biguint.BigUint.pow_spec (a : num_bigint.biguint.BigUint) (b : Std.U32) :
    num_bigint.biguint.BigUint.pow a b =
      (.ok ⟨a.val ^ b.val⟩) := rfl

@[rust_fun "num_bigint::{core::fmt::Debug<num_bigint::ParseBigIntError>}::fmt"]
noncomputable def num_bigint.ParseBigIntError.Insts.CoreFmtDebug.fmt (e : num_bigint.ParseBigIntError) (f : core.fmt.Formatter) :
  Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  num_bigint.Model.debugParseError e.debugKind f

@[simp] theorem num_bigint.ParseBigIntError.Insts.CoreFmtDebug.fmt_spec (e : num_bigint.ParseBigIntError) (f : core.fmt.Formatter) :
    num_bigint.ParseBigIntError.Insts.CoreFmtDebug.fmt e f =
      (num_bigint.Model.debugParseError e.debugKind f) := rfl

namespace num_bigint.biguint.BigUint

@[simp] theorem digits_zero : digits 0 = [] := by simp [digits]

/-- Reading the canonical base-2^32 expansion recovers its mathematical value. -/
@[simp] theorem digitsValue_digits (n : Nat) : digitsValue (digits n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [digits]
    split
    · rename_i h
      subst n
      rfl
    · rename_i h
      change n % 4294967296 + 4294967296 * digitsValue (digits (n / 4294967296)) = n
      rw [ih (n / 4294967296) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide))]
      exact Nat.mod_add_div n 4294967296

@[simp] theorem digitsValue_nil : digitsValue [] = 0 := rfl

@[simp] theorem digitsValue_cons (d : Std.U32) (ds : List Std.U32) :
    digitsValue (d :: ds) = d.val + 4294967296 * digitsValue ds := rfl

/-- Returning digits supplies their exact little-endian sequence and its value. -/
theorem to_u32_digits_value (a : BigUint) (v : alloc.vec.Vec Std.U32)
    (h : to_u32_digits a = .ok v) : v.val = digits a.val ∧ digitsValue v.val = a.val := by
  unfold to_u32_digits at h
  split at h
  · simp only [Result.ok.injEq] at h
    subst v
    simp
  · simp at h

/-- A successful digit extraction followed by construction recovers the input. -/
theorem new_to_u32_digits (a : BigUint) (v : alloc.vec.Vec Std.U32)
    (h : to_u32_digits a = .ok v) : new v = .ok a := by
  have hv := (to_u32_digits_value a v h).2
  cases a
  simp_all

/-- The decimal accumulator's value, with underscores contributing no digit. -/
def decimalValue (bytes : List Std.U8) (initial : Nat) : Nat :=
  bytes.foldl (fun n c => if c.val = 95 then n else 10 * n + (c.val - 48)) initial

/-- The characters num-bigint permits after the leading decimal digit. -/
def decimalChars (bytes : List Std.U8) : Prop :=
  ∀ c ∈ bytes, c.val = 95 ∨ (48 ≤ c.val ∧ c.val ≤ 57)

/-- A successful parse has exactly the positional decimal value and contains only permitted bytes. -/
theorem decimalTail_ok_iff (bytes : List Std.U8) (initial n : Nat) :
    decimalTail bytes initial = .Ok ⟨n⟩ ↔ decimalChars bytes ∧ n = decimalValue bytes initial := by
  induction bytes generalizing initial with
  | nil =>
    simp [decimalTail, decimalChars, decimalValue]
    exact eq_comm
  | cons c cs ih =>
    by_cases hu : c.val = 95
    · simp [decimalTail, hu, ih, decimalChars, decimalValue]
    · by_cases hd : 48 ≤ c.val ∧ c.val ≤ 57
      · simp [decimalTail, hu, hd, ih, decimalChars, decimalValue]
      · simp [decimalTail, hu, hd, decimalChars, decimalValue]

namespace Insts.Num_traitsCastToPrimitive

@[simp] theorem to_u32_none_iff (a : BigUint) :
    to_u32 a = .ok none ↔ 4294967296 ≤ a.val := by
  simp [UScalar.tryMkOpt, UScalarTy.numBits]

@[simp] theorem to_u64_none_iff (a : BigUint) :
    to_u64 a = .ok none ↔ 18446744073709551616 ≤ a.val := by
  simp [UScalar.tryMkOpt, UScalarTy.numBits]

@[simp] theorem to_i64_none_iff (a : BigUint) :
    to_i64 a = .ok none ↔ 9223372036854775808 ≤ a.val := by
  simp [IScalar.tryMkOpt, IScalarTy.numBits]

/-- Successful unsigned conversions preserve the exact natural value. -/
theorem to_u32_value (a : BigUint) (u : Std.U32) (h : to_u32 a = .ok (some u)) :
    u.val = a.val := by
  have hs := UScalar.tryMkOpt_eq .U32 a.val
  simp only [to_u32_spec, Result.ok.injEq] at h
  rw [h] at hs
  exact hs.1

/-- Successful unsigned conversions preserve the exact natural value. -/
theorem to_u64_value (a : BigUint) (u : Std.U64) (h : to_u64 a = .ok (some u)) :
    u.val = a.val := by
  have hs := UScalar.tryMkOpt_eq .U64 a.val
  simp only [to_u64_spec, Result.ok.injEq] at h
  rw [h] at hs
  exact hs.1

/-- Successful signed conversions preserve the exact nonnegative value. -/
theorem to_i64_value (a : BigUint) (u : Std.I64) (h : to_i64 a = .ok (some u)) :
    u.val = (a.val : Int) := by
  simp only [to_i64_spec, Result.ok.injEq] at h
  unfold IScalar.tryMkOpt at h
  split at h
  · have hu := Option.some.inj h
    subst u
    exact IScalar.ofInt_val_eq _
  · cases h

end Insts.Num_traitsCastToPrimitive

/-- Exact decimal grammar and mathematical value of a successful parse. -/
theorem parseDecimal_ok_iff (bytes : List Std.U8) (n : Nat) :
    parseDecimal bytes = .Ok ⟨n⟩ ↔
      match decimalBody bytes with
      | [] => False
      | c :: cs => c.val ≠ 95 ∧ decimalChars (c :: cs) ∧ n = decimalValue (c :: cs) 0 := by
  cases hb : decimalBody bytes with
  | nil => simp [parseDecimal, hb]
  | cons c cs =>
    by_cases hu : c.val = 95
    · simp [parseDecimal, hb, hu]
    · simp [parseDecimal, hb, hu, decimalTail_ok_iff]

/-- Only an empty decimal body produces the Empty error kind. -/
theorem decimalTail_ne_empty (bytes : List Std.U8) (initial : Nat) :
    decimalTail bytes initial ≠ .Err ⟨.Empty⟩ := by
  induction bytes generalizing initial with
  | nil => simp [decimalTail]
  | cons c cs ih =>
    simp only [decimalTail]
    split
    · exact ih initial
    · split
      · apply ih
      · simp

@[simp] theorem parseDecimal_empty_iff (bytes : List Std.U8) :
    parseDecimal bytes = .Err ⟨.Empty⟩ ↔ decimalBody bytes = [] := by
  cases hb : decimalBody bytes with
  | nil => simp [parseDecimal, hb]
  | cons c cs =>
    by_cases hu : c.val = 95
    · simp [parseDecimal, hb, hu]
    · simp [parseDecimal, hb, hu, decimalTail_ne_empty]

end num_bigint.biguint.BigUint

/-- Copying the source limbs preserves their natural-number value. -/
@[rust_fun "num_bigint::biguint::{core::clone::Clone<num_bigint::biguint::BigUint>}::clone_from"]
def num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone_from (_ src : num_bigint.biguint.BigUint) :
    Result num_bigint.biguint.BigUint := .ok src

def num_bigint.biguint.BigUint.from_bytes_le (bytes : Slice U8) : Result num_bigint.biguint.BigUint :=
  ok ⟨bytes.val.foldr (fun b n => b.val + 256 * n) 0⟩

namespace num_bigint.biguint.BigUint

/-- Least-significant byte first. The byte representation of zero has one byte. -/
def littleEndianBytes (n : Nat) : List Std.U8 :=
  let byte := Std.U8.ofNatCore (n % 256) (by simpa [UScalarTy.numBits] using Nat.mod_lt n (by decide : 0 < 256))
  if n < 256 then [byte] else byte :: littleEndianBytes (n / 256)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def to_bytes_le (n : BigUint) : Result (alloc.vec.Vec Std.U8) :=
  let bytes := littleEndianBytes n.val
  if h : bytes.length ≤ Std.Usize.max then .ok (alloc.vec.Vec.from bytes h) else .fail .panic

end num_bigint.biguint.BigUint
