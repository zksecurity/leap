//! `Nat`, `Int`, fixed-width integers, `Float` and `Bool`: `lean.h`'s inline functions and the big-number
//! parts of `runtime/object.cpp`.
#![forbid(unsafe_code)]
use crate::containers::{Float, Float32, Int};
use crate::interp::R;
use crate::obj::*;
use crate::typed::Erased;
use crate::view::{Nat, Prod, Str};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

pub const MAX_SMALL_NAT: u64 = (usize::MAX >> 1) as u64;

/// A `Nat`'s value.
pub fn big(o: Ref<'_>) -> BigInt {
    if o.is_scalar() { BigInt::from(o.unbox() as u64) } else { o.big_number().expect("a Nat") }
}
/// An `Int`'s value.
pub fn int_big(o: Ref<'_>) -> BigInt {
    if o.is_scalar() { BigInt::from(o.unbox() as u32 as i32) } else { o.big_number().expect("an Int") }
}
pub fn mk_nat(v: BigInt) -> O {
    Obj::<Nat>::of_big(v).into_raw()
}
pub fn mk_nat_u64(x: u64) -> O {
    Obj::<Nat>::of_u64(x).into_raw()
}
pub fn mk_int(v: BigInt) -> O {
    Obj::<Int>::of_int(v).into_raw()
}
pub fn mk_int_i64(x: i64) -> O {
    Obj::<Int>::of_i64(x).into_raw()
}
/// The low 64 bits of a `Nat` (`lean_uint64_of_nat`).
pub fn nat_u64(o: Ref<'_>) -> u64 {
    if o.is_scalar() { o.unbox() as u64 } else { big(o).to_u64_digits().1.first().copied().unwrap_or(0) }
}

/// Low 64 two's-complement bits of an `Int` (`lean_int*_of_big_int`).
pub(crate) fn int_u64_wrapping(n: Ref<Int>) -> u64 {
    if let Some(a) = n.small() {
        return a as u64;
    }
    let v = n.big();
    let m: BigInt = BigInt::one() << 64;
    let r: BigInt = ((v % &m) + &m) % &m;
    r.to_u64().unwrap()
}

/// Binary `Nat` op returning `Obj<Nat>` directly (shared by `prim!` and C ABI).
#[inline(always)]
fn nat_op_val(x: Ref<Nat>, y: Ref<Nat>, fast: fn(u64, u64) -> Option<u64>, slow: fn(BigInt, BigInt) -> BigInt) -> Obj<Nat> {
    if let (Some(a), Some(b)) = (x.small(), y.small())
        && let Some(r) = fast(a as u64, b as u64)
    {
        return Obj::of_u64(r);
    }
    Obj::<Nat>::of_big(slow(x.big(), y.big()))
}
/// `(x y : @& Nat)`: defines both the shared `$val` helper and the interpreter primitive `$name`.
macro_rules! nat2 {
    ($name:ident, $val:ident, $fast:expr, $slow:expr) => {
        #[inline(always)]
        pub(crate) fn $val(x: Ref<Nat>, y: Ref<Nat>) -> Obj<Nat> {
            nat_op_val(x, y, $fast, $slow)
        }
        crate::prim! {
            pub(crate) fn $name(rt, x: Ref<Nat>, y: Ref<Nat>) -> Obj<Nat> {
                Ok($val(x, y))
            }
        }
    };
}
fn nat_div_fast(x: u64, y: u64) -> Option<u64> {
    Some(if y == 0 { 0 } else { x / y })
}
fn nat_div_slow(x: BigInt, y: BigInt) -> BigInt {
    if y.is_zero() { y } else { x / y }
}
nat2!(nat_add, nat_add_val, |x, y| x.checked_add(y), |x, y| x + y);
nat2!(nat_sub, nat_sub_val, |x, y| Some(x.saturating_sub(y)), |x, y| if x > y { x - y } else { BigInt::zero() });
nat2!(nat_mul, nat_mul_val, |x, y| x.checked_mul(y), |x, y| x * y);
nat2!(nat_div, nat_div_val, nat_div_fast, nat_div_slow);
nat2!(nat_mod, nat_mod_val, |x, y| Some(if y == 0 { x } else { x % y }), |x, y| if y.is_zero() { x } else { x % y });
nat2!(nat_gcd, nat_gcd_val, |x, y| Some(x.gcd(&y)), |x, y| x.gcd(&y));
nat2!(nat_land, nat_land_val, |x, y| Some(x & y), |x, y| x & y);
nat2!(nat_lor, nat_lor_val, |x, y| Some(x | y), |x, y| x | y);
nat2!(nat_xor, nat_xor_val, |x, y| Some(x ^ y), |x, y| x ^ y);
nat2!(nat_shiftr, nat_shiftr_val, |x, y| Some(if y >= 64 { 0 } else { x >> y }), |x, y| x >> y.to_usize().unwrap_or(usize::MAX));
fn nat_shiftl_fast(x: u64, y: u64) -> Option<u64> {
    if x == 0 { Some(0) } else if y < 64 && (x << y) >> y == x { Some(x << y) } else { None }
}
fn nat_shiftl_slow(x: BigInt, y: BigInt) -> BigInt {
    if x.is_zero() { BigInt::zero() } else { x << y.to_usize().expect("shift too large") }
}
fn nat_pow_fast(x: u64, y: u64) -> Option<u64> {
    if x == 1 || y == 0 { Some(1) } else if x == 0 { Some(0) } else if y <= u32::MAX as u64 { x.checked_pow(y as u32) } else { None }
}
fn nat_pow_slow(x: BigInt, y: BigInt) -> BigInt {
    if x.is_one() || y.is_zero() { BigInt::one() } else if x.is_zero() { BigInt::zero() } else { num_traits::pow(x, y.to_usize().expect("exponent too large")) }
}
nat2!(nat_shiftl, nat_shiftl_val, nat_shiftl_fast, nat_shiftl_slow);
nat2!(nat_pow, nat_pow_val, nat_pow_fast, nat_pow_slow);
pub(crate) fn nat_powmod_val(b: Ref<Nat>, e: Ref<Nat>, m: Ref<Nat>) -> R<Obj<Nat>> {
    let (b, m) = (b.big(), m.big());
    if m.is_zero() {
        let Some(e) = e.small() else {
            return crate::interp::trap("Nat.pow exponent is too big");
        };
        return Ok(Obj::<Nat>::of_big(num_traits::pow(b, e)));
    }
    Ok(Obj::<Nat>::of_big(b.modpow(&e.big(), &m)))
}
crate::prim! {
    /// `Nat.powMod (b e m : @& Nat)`: `b ^ e % m`, which is `b ^ e` when `m = 0`.
    pub(crate) fn nat_powmod(rt, b: Ref<Nat>, e: Ref<Nat>, m: Ref<Nat>) -> Obj<Nat> {
        nat_powmod_val(b, e, m)
    }
}
crate::prim! {
    /// `strictAnd`: both arguments evaluated.
    pub(crate) fn strict_and(rt, x: u8, y: u8) -> bool {
        Ok(x != 0 && y != 0)
    }
}
crate::prim! {
    /// `strictOr`: both arguments evaluated.
    pub(crate) fn strict_or(rt, x: u8, y: u8) -> bool {
        Ok(x != 0 || y != 0)
    }
}
crate::prim! {
    /// `Nat.divExact (x y : @& Nat) (h)`.
    pub(crate) fn nat_div_exact(rt, x: Ref<Nat>, y: Ref<Nat>, _h: Erased) -> Obj<Nat> {
        Ok(nat_div_val(x, y))
    }
}

#[inline(always)]
pub(crate) fn nat_eq_val(x: Ref<Nat>, y: Ref<Nat>) -> bool {
    if x.is_scalar() || y.is_scalar() { x.same(y) } else { x.big() == y.big() }
}
#[inline(always)]
pub(crate) fn nat_lt_val(x: Ref<Nat>, y: Ref<Nat>) -> bool {
    match (x.small(), y.small()) {
        (Some(a), Some(b)) => a < b,
        (Some(_), None) => true,
        (None, Some(_)) => false,
        (None, None) => x.big() < y.big(),
    }
}
#[inline(always)]
pub(crate) fn nat_le_val(x: Ref<Nat>, y: Ref<Nat>) -> bool {
    match (x.small(), y.small()) {
        (Some(a), Some(b)) => a <= b,
        (Some(_), None) => true,
        (None, Some(_)) => false,
        (None, None) => x.big() <= y.big(),
    }
}
#[inline(always)]
pub(crate) fn nat_log2_val(x: Ref<Nat>) -> Obj<Nat> {
    Obj::small(match x.small() {
        Some(0) => 0,
        Some(a) => (usize::BITS - 1 - a.leading_zeros()) as usize,
        None => {
            let v = x.big();
            if v.is_zero() { 0 } else { v.bits() as usize - 1 }
        }
    })
}
crate::prim! { pub(crate) fn nat_eq(rt, x: Ref<Nat>, y: Ref<Nat>) -> bool { Ok(nat_eq_val(x, y)) } }
crate::prim! { pub(crate) fn nat_lt(rt, x: Ref<Nat>, y: Ref<Nat>) -> bool { Ok(nat_lt_val(x, y)) } }
crate::prim! { pub(crate) fn nat_le(rt, x: Ref<Nat>, y: Ref<Nat>) -> bool { Ok(nat_le_val(x, y)) } }
crate::prim! {
    pub(crate) fn nat_pred(rt, x: Ref<Nat>) -> Obj<Nat> {
        Ok(match x.small() {
            Some(a) => Obj::small(a.saturating_sub(1)),
            None => Obj::<Nat>::of_big(x.big() - 1),
        })
    }
}
crate::prim! { pub(crate) fn nat_log2(rt, x: Ref<Nat>) -> Obj<Nat> { Ok(nat_log2_val(x)) } }
/// `lean_nat_hash`: hash of `x` depending on all its bits (`x` itself when `< 2^64`).
#[inline(always)]
pub fn nat_hash_val(x: Ref<Nat>) -> u64 {
    if let Some(s) = x.small() {
        return s as u64;
    }
    let digits = x.big().magnitude().to_u64_digits();
    let mut h = 0u64;
    for (i, &w) in digits.iter().enumerate() {
        h = if i == 0 { w } else { crate::name::mix_hash(h, w) };
    }
    h
}
crate::prim! { pub(crate) fn nat_hash(rt, x: Ref<Nat>) -> u64 { Ok(nat_hash_val(x)) } }
pub(crate) fn nat_trailing_zeros_val(x: Ref<Nat>) -> Obj<Nat> {
    if let Some(s) = x.small() {
        return Obj::small(if s == 0 { 0 } else { s.trailing_zeros() as usize });
    }
    Obj::<Nat>::of_u64(x.big().trailing_zeros().unwrap_or(0))
}
pub(crate) fn int_trailing_zeros_val(x: Ref<Int>) -> Obj<Nat> {
    if let Some(s) = x.small() {
        return Obj::small(if s == 0 { 0 } else { s.trailing_zeros() as usize });
    }
    Obj::<Nat>::of_u64(x.big().trailing_zeros().unwrap_or(0))
}
crate::prim! { pub(crate) fn nat_trailing_zeros(rt, x: Ref<Nat>) -> Obj<Nat> { Ok(nat_trailing_zeros_val(x)) } }
crate::prim! { pub(crate) fn int_trailing_zeros(rt, x: Ref<Int>) -> Obj<Nat> { Ok(int_trailing_zeros_val(x)) } }

/// A binary `Int` operation: `fast` on two small values when it does not overflow, else `slow` on big ones.
#[inline(always)]
fn int_op_val(x: Ref<Int>, y: Ref<Int>, fast: fn(i64, i64) -> Option<i64>, slow: fn(BigInt, BigInt) -> BigInt) -> Obj<Int> {
    if let (Some(a), Some(b)) = (x.small(), y.small())
        && let Some(r) = fast(a, b)
    {
        return Obj::of_i64(r);
    }
    Obj::<Int>::of_int(slow(x.big(), y.big()))
}
/// `(x y : @& Int)`: defines both the shared `$val` helper and the interpreter primitive `$name`.
macro_rules! int2 {
    ($name:ident, $val:ident, $fast:expr, $slow:expr) => {
        #[inline(always)]
        pub(crate) fn $val(x: Ref<Int>, y: Ref<Int>) -> Obj<Int> {
            int_op_val(x, y, $fast, $slow)
        }
        crate::prim! {
            pub(crate) fn $name(rt, x: Ref<Int>, y: Ref<Int>) -> Obj<Int> {
                Ok($val(x, y))
            }
        }
    };
}
fn ediv(x: BigInt, y: BigInt) -> BigInt {
    if y.is_zero() {
        return y;
    }
    let (q, r) = (&x / &y, &x % &y);
    if r.is_negative() { if y.is_positive() { q - 1 } else { q + 1 } } else { q }
}
fn emod(x: BigInt, y: BigInt) -> BigInt {
    if y.is_zero() {
        return x;
    }
    let r = &x % &y;
    if r.is_negative() { r + y.abs() } else { r }
}
fn int_tdiv_fast(x: i64, y: i64) -> Option<i64> {
    Some(if y == 0 { 0 } else { x / y })
}
fn int_tdiv_slow(x: BigInt, y: BigInt) -> BigInt {
    if y.is_zero() { y } else { x / y }
}
int2!(int_add, int_add_val, |x, y| Some(x + y), |x, y| x + y);
int2!(int_sub, int_sub_val, |x, y| Some(x - y), |x, y| x - y);
int2!(int_mul, int_mul_val, |x, y| Some(x * y), |x, y| x * y);
int2!(int_tdiv, int_div_val, int_tdiv_fast, int_tdiv_slow);
int2!(int_tmod, int_mod_val, |x, y| Some(if y == 0 { x } else { x % y }), |x, y| if y.is_zero() { x } else { x % y });
int2!(int_ediv, int_ediv_val, |x, y| Some(if y == 0 { 0 } else { x.div_euclid(y) }), ediv);
int2!(int_emod, int_emod_val, |x, y| Some(if y == 0 { x } else { x.rem_euclid(y) }), emod);
crate::prim! {
    /// `Int.divExact (x y : @& Int) (h)`.
    pub(crate) fn int_div_exact(rt, x: Ref<Int>, y: Ref<Int>, _h: Erased) -> Obj<Int> {
        Ok(int_div_val(x, y))
    }
}

#[inline(always)]
pub(crate) fn int_neg_val(x: Ref<Int>) -> Obj<Int> {
    match x.small() {
        Some(a) => Obj::of_i64(-a),
        None => Obj::<Int>::of_int(-x.big()),
    }
}
#[inline(always)]
pub(crate) fn int_eq_val(x: Ref<Int>, y: Ref<Int>) -> bool {
    if x.is_scalar() || y.is_scalar() { x.same(y) } else { x.big() == y.big() }
}
#[inline(always)]
pub(crate) fn int_lt_val(x: Ref<Int>, y: Ref<Int>) -> bool {
    match (x.small(), y.small()) {
        (Some(a), Some(b)) => a < b,
        _ => x.big() < y.big(),
    }
}
#[inline(always)]
pub(crate) fn int_le_val(x: Ref<Int>, y: Ref<Int>) -> bool {
    match (x.small(), y.small()) {
        (Some(a), Some(b)) => a <= b,
        _ => x.big() <= y.big(),
    }
}
crate::prim! { pub(crate) fn int_neg(rt, x: Ref<Int>) -> Obj<Int> { Ok(int_neg_val(x)) } }
crate::prim! { pub(crate) fn int_eq(rt, x: Ref<Int>, y: Ref<Int>) -> bool { Ok(int_eq_val(x, y)) } }
crate::prim! { pub(crate) fn int_lt(rt, x: Ref<Int>, y: Ref<Int>) -> bool { Ok(int_lt_val(x, y)) } }
crate::prim! { pub(crate) fn int_le(rt, x: Ref<Int>, y: Ref<Int>) -> bool { Ok(int_le_val(x, y)) } }
crate::prim! {
    /// `Int.ofNat` consumes its argument.
    pub(crate) fn nat_to_int(rt, x: Obj<Nat>) -> Obj<Int> {
        Ok(match x.borrow().small() {
            Some(a) => Obj::of_i64(a as i64),
            None => x.erase().downcast().expect("a big Int"),
        })
    }
}
crate::prim! {
    /// `Int.negSucc` consumes its argument.
    pub(crate) fn int_neg_succ(rt, x: Obj<Nat>) -> Obj<Int> {
        let x = x.borrow();
        Ok(match x.small() {
            Some(a) if a <= i32::MAX as usize => Obj::of_i64(-(a as i64) - 1),
            _ => Obj::<Int>::of_int(-(x.big() + BigInt::one())),
        })
    }
}
crate::prim! {
    pub(crate) fn nat_abs(rt, x: Ref<Int>) -> Obj<Nat> {
        Ok(match x.small() {
            Some(a) => Obj::of_u64(a.unsigned_abs()),
            None => Obj::<Nat>::of_big(x.big().abs()),
        })
    }
}
#[inline(always)]
pub(crate) fn int_nonneg_val(x: Ref<Int>) -> bool {
    match x.small() { Some(a) => a >= 0, None => !x.big().is_negative() }
}
crate::prim! { pub(crate) fn int_dec_nonneg(rt, x: Ref<Int>) -> bool { Ok(int_nonneg_val(x)) } }

/// Fixed-width integers: the IR keeps an `N`-bit value zero-extended in its slot (of type `$t`), signed or not.
macro_rules! fixed {
    ($m:ident, $T:literal, $t:ty, $u:ty, $i:ty, $bits:expr, $signed:expr) => {
        // Each width has the operations Lean declares `@[extern]` for it (`externs.rs`), a subset of these.
        #[allow(dead_code)]
        pub(crate) mod $m {
            use super::*;
            const BITS: u32 = $bits;
            fn mask(x: u64) -> u64 {
                if BITS == 64 { x } else { x & ((1u64 << BITS) - 1) }
            }
            fn s(x: u64) -> i64 {
                (x as $u as $i) as i64
            }
            fn w(x: u64) -> R<$t> {
                Ok(mask(x) as $t)
            }
            crate::prim! { pub fn add(rt, x: $t, y: $t) -> $t { w((x as u64).wrapping_add(y as u64)) } }
            crate::prim! { pub fn sub(rt, x: $t, y: $t) -> $t { w((x as u64).wrapping_sub(y as u64)) } }
            crate::prim! { pub fn mul(rt, x: $t, y: $t) -> $t { w((x as u64).wrapping_mul(y as u64)) } }
            crate::prim! {
                pub fn div(rt, x: $t, y: $t) -> $t {
                    let (x, y) = (x as u64, y as u64);
                    if $signed {
                        let (x, y) = (x as $u as $i, y as $u as $i);
                        w(if y == 0 { 0 } else { x.wrapping_div(y) as $u as u64 })
                    } else {
                        w(if y == 0 { 0 } else { x / y })
                    }
                }
            }
            crate::prim! {
                pub fn modu(rt, x: $t, y: $t) -> $t {
                    let (x, y) = (x as u64, y as u64);
                    if $signed {
                        let (x, y) = (x as $u as $i, y as $u as $i);
                        w(if y == 0 { x as $u as u64 } else { x.wrapping_rem(y) as $u as u64 })
                    } else {
                        w(if y == 0 { x } else { x % y })
                    }
                }
            }
            crate::prim! { pub fn land(rt, x: $t, y: $t) -> $t { w(x as u64 & y as u64) } }
            crate::prim! { pub fn lor(rt, x: $t, y: $t) -> $t { w(x as u64 | y as u64) } }
            crate::prim! { pub fn xor(rt, x: $t, y: $t) -> $t { w(x as u64 ^ y as u64) } }
            crate::prim! {
                pub fn shl(rt, x: $t, y: $t) -> $t {
                    let (x, y) = (x as u64, y as u64);
                    let k = if $signed { (s(y).rem_euclid(BITS as i64)) as u32 } else { (y % BITS as u64) as u32 };
                    w(x << k)
                }
            }
            crate::prim! {
                pub fn shr(rt, x: $t, y: $t) -> $t {
                    let (x, y) = (x as u64, y as u64);
                    if $signed {
                        let k = (s(y).rem_euclid(BITS as i64)) as u32;
                        w(((x as $u as $i) >> k) as $u as u64)
                    } else {
                        w(x >> (y % BITS as u64))
                    }
                }
            }
            crate::prim! { pub fn complement(rt, x: $t) -> $t { w(!(x as u64)) } }
            crate::prim! { pub fn neg(rt, x: $t) -> $t { w((x as u64).wrapping_neg()) } }
            crate::prim! { pub fn abs(rt, x: $t) -> $t { w((x as $u as $i).wrapping_abs() as $u as u64) } }
            crate::prim! { pub fn dec_eq(rt, x: $t, y: $t) -> bool { Ok(x == y) } }
            crate::prim! {
                pub fn dec_lt(rt, x: $t, y: $t) -> bool {
                    let (x, y) = (x as u64, y as u64);
                    Ok(if $signed { s(x) < s(y) } else { x < y })
                }
            }
            crate::prim! {
                pub fn dec_le(rt, x: $t, y: $t) -> bool {
                    let (x, y) = (x as u64, y as u64);
                    Ok(if $signed { s(x) <= s(y) } else { x <= y })
                }
            }
            crate::prim! {
                /// `ofNat (n : @& Nat)`; signed types wrap like `ofInt`.
                pub fn of_nat(rt, n: Ref<Nat>) -> $t { w(n.to_u64_wrapping()) }
            }
            crate::prim! {
                /// `ofNatLT (n : @& Nat) (h)`.
                pub fn of_nat_lt(rt, n: Ref<Nat>, _h: Erased) -> $t { w(n.to_u64_wrapping()) }
            }
            crate::prim! {
                pub fn of_int(rt, n: Ref<Int>) -> $t {
                    if let Some(a) = n.small() {
                        return w(a as u64);
                    }
                    let v = n.big();
                    let m: BigInt = BigInt::one() << 64;
                    let r: BigInt = ((v % &m) + &m) % &m;
                    w(r.to_u64().unwrap())
                }
            }
            crate::prim! {
                /// `ofBitVec`/`ofNatMk` consume their argument.
                pub fn of_nat_own(rt, n: Obj<Nat>) -> $t { w(n.borrow().to_u64_wrapping()) }
            }
            crate::prim! {
                pub fn to_nat(rt, x: $t) -> Obj<Nat> {
                    let x = x as u64;
                    Ok(Obj::of_u64(if $signed { s(x).max(0) as u64 } else { x }))
                }
            }
            crate::prim! {
                pub fn to_int(rt, x: $t) -> Obj<Int> {
                    let x = x as u64;
                    Ok(if $signed {
                        Obj::of_i64(s(x))
                    } else if x <= i32::MAX as u64 {
                        Obj::of_i64(x as i64)
                    } else {
                        Obj::<Int>::of_int(BigInt::from(x))
                    })
                }
            }
            crate::prim! { pub fn to_u8(rt, x: $t) -> u8 { Ok(x as u8) } }
            crate::prim! { pub fn to_u16(rt, x: $t) -> u16 { Ok(x as u16) } }
            crate::prim! { pub fn to_u32(rt, x: $t) -> u32 { Ok(x as u32) } }
            crate::prim! {
                /// `toUInt64` (`toInt64` of signed types, which sign-extends).
                pub fn to_u64(rt, x: $t) -> u64 { let x = x as u64; Ok(if $signed { s(x) as u64 } else { x }) }
            }
            crate::prim! {
                /// `toUSize` (`toISize` of signed types, which sign-extends).
                pub fn to_usize(rt, x: $t) -> usize { let x = x as u64; Ok((if $signed { s(x) as u64 } else { x }) as usize) }
            }
            crate::prim! { pub fn to_i8(rt, x: $t) -> u8 { let x = x as u64; Ok((if $signed { s(x) as u64 } else { x }) as u8) } }
            crate::prim! { pub fn to_i16(rt, x: $t) -> u16 { let x = x as u64; Ok((if $signed { s(x) as u64 } else { x }) as u16) } }
            crate::prim! { pub fn to_i32(rt, x: $t) -> u32 { let x = x as u64; Ok((if $signed { s(x) as u64 } else { x }) as u32) } }
            crate::prim! { pub fn to_float(rt, x: $t) -> f64 { let x = x as u64; Ok(if $signed { s(x) as f64 } else { x as f64 }) } }
            crate::prim! { pub fn to_float32(rt, x: $t) -> f32 { let x = x as u64; Ok(if $signed { s(x) as f32 } else { x as f32 }) } }
            crate::prim! {
                pub fn log2(rt, x: $t) -> $t {
                    let x = x as u64;
                    Ok((if x == 0 { 0 } else { 63 - x.leading_zeros() as u64 }) as $t)
                }
            }
        }
    };
}
fixed!(u8_, "UInt8", u8, u8, i8, 8, false);
fixed!(u16_, "UInt16", u16, u16, i16, 16, false);
fixed!(u32_, "UInt32", u32, u32, i32, 32, false);
fixed!(u64_, "UInt64", u64, u64, i64, 64, false);
fixed!(usize_, "USize", usize, u64, i64, 64, false);
fixed!(i8_, "Int8", u8, u8, i8, 8, true);
fixed!(i16_, "Int16", u16, u16, i16, 16, true);
fixed!(i32_, "Int32", u32, u32, i32, 32, true);
fixed!(i64_, "Int64", u64, u64, i64, 64, true);
fixed!(isize_, "ISize", usize, u64, i64, 64, true);

macro_rules! float1 {
    ($name:ident, $e:expr) => {
        crate::prim! {
            pub(crate) fn $name(rt, x: f64) -> f64 {
                let g: fn(f64) -> f64 = $e;
                Ok(g(x))
            }
        }
    };
}
macro_rules! float2 {
    ($name:ident, $e:expr) => {
        crate::prim! {
            pub(crate) fn $name(rt, x: f64, y: f64) -> f64 {
                let g: fn(f64, f64) -> f64 = $e;
                Ok(g(x, y))
            }
        }
    };
}
float2!(fadd, |x, y| x + y);
float2!(fsub, |x, y| x - y);
float2!(fmul, |x, y| x * y);
float2!(fdiv, |x, y| x / y);
float2!(fpow, f64::powf);
float1!(fneg, |x| -x);
float1!(fsqrt, f64::sqrt);
float1!(ffloor, f64::floor);
float1!(fceil, f64::ceil);
float1!(fround, f64::round);
float1!(fabs, f64::abs);
float1!(fexp, f64::exp);
float1!(flog, f64::ln);
float1!(flog2, f64::log2);
float1!(flog10, f64::log10);
crate::prim! {
    pub(crate) fn fbeq(rt, x: f64, y: f64) -> bool {
        Ok(x == y)
    }
}
crate::prim! {
    pub(crate) fn flt(rt, x: f64, y: f64) -> bool {
        Ok(x < y)
    }
}
crate::prim! {
    pub(crate) fn fle(rt, x: f64, y: f64) -> bool {
        Ok(x <= y)
    }
}
pub(crate) fn float_to_string_val(x: f64) -> Obj<Str> {
    // `std::to_string` of a double prints six decimals.
    let s = if x.is_nan() { "NaN".to_string() } else if x.is_infinite() { if x > 0.0 { "inf".into() } else { "-inf".into() } } else { format!("{x:.6}") };
    Obj::string_of(&s)
}
crate::prim! { pub(crate) fn fto_string(rt, x: f64) -> Obj<Str> { Ok(float_to_string_val(x)) } }
/// `Float.toUInt64`'s saturating conversion.
fn fto_u64_of(x: f64) -> R<u64> {
    Ok(if x.is_nan() || x <= 0.0 { 0 } else if x >= u64::MAX as f64 { u64::MAX } else { x as u64 })
}
crate::prim! { pub(crate) fn fto_u64(rt, x: f64) -> u64 { fto_u64_of(x) } }
crate::prim! { pub(crate) fn fto_usize(rt, x: f64) -> usize { fto_u64_of(x).map(|v| v as usize) } }
crate::prim! {
    pub(crate) fn fto_u8(rt, x: f64) -> u8 {
        Ok(if x.is_nan() || x <= 0.0 { 0 } else if x >= 255.0 { 255 } else { x as u8 })
    }
}
/// The bits of `x`, a NaN as the canonical quiet NaN (`Float.toBits`, `Float.ofBits`).
fn canonical_bits(x: u64) -> u64 {
    if f64::from_bits(x).is_nan() { 0x7ff8_0000_0000_0000 } else { x }
}
pub(crate) fn float_to_bits_val(x: f64) -> u64 { canonical_bits(x.to_bits()) }
pub(crate) fn float_of_bits_val(x: u64) -> f64 { f64::from_bits(canonical_bits(x)) }
crate::prim! { pub(crate) fn f_to_bits(rt, x: f64) -> u64 { Ok(float_to_bits_val(x)) } }
crate::prim! { pub(crate) fn f_of_bits(rt, x: u64) -> f64 { Ok(float_of_bits_val(x)) } }
// `Bool`'s conversions: `0` or `1` at every width.
crate::prim! { pub(crate) fn bool_to_u8(rt, x: u8) -> u8 { Ok(x & 1) } }
crate::prim! { pub(crate) fn bool_to_u16(rt, x: u8) -> u16 { Ok(x as u16 & 1) } }
crate::prim! { pub(crate) fn bool_to_u32(rt, x: u8) -> u32 { Ok(x as u32 & 1) } }
crate::prim! { pub(crate) fn bool_to_u64(rt, x: u8) -> u64 { Ok(x as u64 & 1) } }
crate::prim! { pub(crate) fn bool_to_usize(rt, x: u8) -> usize { Ok(x as usize & 1) } }
crate::prim! {
    /// `Char.ofNatAux (n : @& Nat) (h)`.
    pub(crate) fn char_of_nat(rt, n: Ref<Nat>, _h: Erased) -> u32 {
        let v = n.to_u64_wrapping();
        Ok(if v < 0xd800 || (0xdfff < v && v < 0x110000) { v as u32 } else { 0 })
    }
}
crate::prim! {
    pub(crate) fn mix_hash(rt, x: u64, y: u64) -> u64 {
        Ok(crate::name::mix_hash(x, y))
    }
}
crate::prim! {
    pub(crate) fn mix_hash32(rt, x: u32, y: u32) -> u32 {
        Ok(crate::name::mix_hash32(x, y))
    }
}
crate::prim! {
    /// `UInt64.mulMod (a b modulus : UInt64) : UInt64`.
    pub(crate) fn u64_mul_mod(rt, a: u64, b: u64, modulus: u64) -> u64 {
        Ok(if modulus == 0 {
            a.wrapping_mul(b)
        } else if modulus == 1 {
            0
        } else {
            (((a as u128) * (b as u128)) % (modulus as u128)) as u64
        })
    }
}
crate::prim! {
    /// `UInt64.mulHi (a b : UInt64) : UInt64`.
    pub(crate) fn u64_mul_hi(rt, a: u64, b: u64) -> u64 {
        Ok((((a as u128) * (b as u128)) >> 64) as u64)
    }
}
crate::prim! {
    /// `UInt64.divWide (hi lo d : UInt64) : UInt64`.
    pub(crate) fn u64_div_wide(rt, hi: u64, lo: u64, d: u64) -> u64 {
        Ok(if d == 0 { 0 } else { ((((hi as u128) << 64) | (lo as u128)) / (d as u128)) as u64 })
    }
}
/// Scan decimal digits in `bytes`, matching `Init.Data.Nat.BigRuntime.digitsToNat`.
fn parse_decimal_digits(bytes: &[u8], strict: bool) -> Option<Obj<Nat>> {
    let mut prev = false;
    let mut cnt = 0usize;
    let mut v = 0u64;
    for &c in bytes {
        if c.is_ascii_digit() {
            prev = true;
            cnt += 1;
            v = v.wrapping_mul(10).wrapping_add((c - b'0') as u64);
        } else if c == b'_' && (prev || !strict) {
            prev = false;
        } else {
            return None;
        }
    }
    if !prev && strict {
        return None;
    }
    if cnt <= 19 {
        return Some(Obj::<Nat>::of_u64(v));
    }
    let digits: Vec<u8> = bytes.iter().copied().filter(|&c| c != b'_').collect();
    let n = BigInt::parse_bytes(&digits, 10)?;
    Some(Obj::<Nat>::of_big(n))
}
crate::prim! {
    /// `_private.Init.Meta.Defs.0.Lean.Syntax.decodeDecimalLit (s : String) : Option Nat`.
    pub(crate) fn decode_decimal_lit(rt, s: Obj<Str>) -> Obj<crate::view::Opt<Nat>> {
        rt.observe_str(s.borrow().addr());
        Ok(match parse_decimal_digits(s.borrow().bytes(), false) {
            Some(n) => Obj::some(n),
            None => Obj::none(),
        })
    }
}
crate::prim! {
    /// `String.Slice.toNat? (s : String.Slice) : Option Nat`.
    pub(crate) fn string_slice_to_nat(rt, slice: Obj) -> Obj<crate::view::Opt<Nat>> {
        let s = slice.borrow().field(0);
        rt.observe_str(s.addr());
        let start = slice.borrow().field(1).index();
        let stop = slice.borrow().field(2).index();
        let bytes = s.bytes();
        let slice_bytes = bytes.get(start..stop.min(bytes.len())).unwrap_or(&[]);
        Ok(match parse_decimal_digits(slice_bytes, true) {
            Some(n) => Obj::some(n),
            None => Obj::none(),
        })
    }
}
#[inline(always)]
pub(crate) fn nat_big_to_decimal_val(n: Ref<Nat>) -> Obj<Str> {
    Obj::string_of(&n.big().to_string())
}
crate::prim! {
    /// `_private.Init.Data.Repr.0.Nat.bigToDecimal (n : @& Nat) : String`.
    pub(crate) fn nat_big_to_decimal(rt, n: Ref<Nat>) -> Obj<Str> {
        Ok(nat_big_to_decimal_val(n))
    }
}
crate::prim! {
    /// `Lean.Runtime.isScalar` / `Lean.Runtime.isScalarInt` (`(n : @& Nat/Int) -> Bool`).
    pub(crate) fn rt_is_scalar(rt, n: Ref) -> bool {
        Ok(n.is_scalar())
    }
}
crate::prim! {
    /// `Lean.Runtime.unbox` / `Lean.Runtime.unboxInt` (`(n : @& Nat/Int) -> USize`).
    pub(crate) fn rt_unbox(rt, n: Ref) -> usize {
        Ok(n.unbox())
    }
}
crate::prim! {
    /// `Lean.Runtime.box (n : USize) : Nat`.
    pub(crate) fn rt_box(rt, n: usize) -> Obj<Nat> {
        Ok(Obj::small(n))
    }
}
crate::prim! {
    /// `Lean.Runtime.Big.BigNat.outOfMemory (_ : Unit) : BigNat`.
    pub(crate) fn bignum_panic_oom(rt, _u: Obj) -> Obj {
        crate::interp::trap("out of memory")
    }
}
crate::prim! {
    /// `Lean.Runtime.exponentTooBig (op : UInt8) : Nat`.
    pub(crate) fn bignum_panic_exponent(rt, op: u8) -> Obj<Nat> {
        let msg = if op == 0 { "Nat.shiftLeft exponent is too big" } else { "Nat.pow exponent is too big" };
        crate::interp::trap(msg)
    }
}
crate::prim! {
    /// `Lean.Runtime.invalidNumeral (_ : Unit) : Nat`.
    pub(crate) fn bignum_panic_invalid_numeral(rt, _u: Obj) -> Obj<Nat> {
        crate::interp::trap("invalid decimal numeral")
    }
}


// Floating point as Lean's runtime computes it (`lean.h`, the C library's functions the `@[extern]`s name).
// `Float32` values are their bits in the low 32 bits of a scalar.

use leap_sys::libm::*;

macro_rules! libm1 {
    ($name:ident, $c:ident) => {
        crate::prim! {
            pub(crate) fn $name(rt, x: f64) -> f64 {
                Ok($c(x))
            }
        }
    };
}
macro_rules! libm1f {
    ($name:ident, $c:ident) => {
        crate::prim! {
            pub(crate) fn $name(rt, x: f32) -> f32 {
                Ok($c(x))
            }
        }
    };
}
macro_rules! float32_2 {
    ($name:ident, $e:expr) => {
        crate::prim! {
            pub(crate) fn $name(rt, x: f32, y: f32) -> f32 {
                let h: fn(f32, f32) -> f32 = $e;
                Ok(h(x, y))
            }
        }
    };
}
libm1!(fsin, sin);
libm1!(fcos, cos);
libm1!(ftan, tan);
libm1!(fasin, asin);
libm1!(facos, acos);
libm1!(fatan, atan);
libm1!(fsinh, sinh);
libm1!(fcosh, cosh);
libm1!(ftanh, tanh);
libm1!(fasinh, asinh);
libm1!(facosh, acosh);
libm1!(fatanh, atanh);
libm1!(fexp2, exp2);
libm1!(fexpm1, expm1);
libm1!(flog1p, log1p);
libm1!(fcbrt, cbrt);
libm1!(ferf, erf);
libm1!(ferfc, erfc);
libm1!(ftgamma, tgamma);
libm1!(ftrunc, trunc);
crate::prim! { pub(crate) fn ffmod(rt, x: f64, y: f64) -> f64 { Ok(fmod(x, y)) } }
crate::prim! { pub(crate) fn fhypot(rt, x: f64, y: f64) -> f64 { Ok(hypot(x, y)) } }
crate::prim! { pub(crate) fn fnextafter(rt, x: f64, y: f64) -> f64 { Ok(nextafter(x, y)) } }
crate::prim! { pub(crate) fn fremainder(rt, x: f64, y: f64) -> f64 { Ok(remainder(x, y)) } }
crate::prim! {
    pub(crate) fn fatan2(rt, y: f64, x: f64) -> f64 {
        Ok(atan2(y, x))
    }
}
crate::prim! {
    pub(crate) fn ffma(rt, x: f64, y: f64, z: f64) -> f64 {
        Ok(fma(x, y, z))
    }
}
crate::prim! {
    pub(crate) fn fisnan(rt, x: f64) -> bool {
        Ok(x.is_nan())
    }
}
crate::prim! {
    pub(crate) fn fisfinite(rt, x: f64) -> bool {
        Ok(x.is_finite())
    }
}
crate::prim! {
    pub(crate) fn fisinf(rt, x: f64) -> bool {
        Ok(x.is_infinite())
    }
}
pub(crate) fn float_frexp_val(x: f64) -> Obj<Prod<Float, Int>> {
    let mut e = 0i32;
    let m = frexp(x, &mut e);
    Obj::pair(Obj::<Float>::boxed(m), Obj::of_i64(if x.is_finite() { e as i64 } else { 0 }))
}
pub(crate) fn float_scaleb_val(x: f64, i: Ref<Int>) -> f64 {
    match i.small() {
        Some(k) => scalbn(x, k as i32),
        None if x == 0.0 || i.big().is_negative() => 0.0,
        None => x * f64::INFINITY,
    }
}
crate::prim! {
    /// `lean_float_frexp`: the mantissa and, for a finite value, the exponent (`0` otherwise).
    pub(crate) fn ffrexp(rt, x: f64) -> Obj<Prod<Float, Int>> { Ok(float_frexp_val(x)) }
}
crate::prim! {
    /// `lean_float_scaleb (x) (i : @& Int)`: `scalbn (x) (i)` for a small `i`; for a big one, `0` when `x` is zero or
    /// `i` negative, else `x * ∞`.
    pub(crate) fn fscaleb(rt, x: f64, i: Ref<Int>) -> f64 { Ok(float_scaleb_val(x, i)) }
}
/// `lean_float_to_int<N>` and `lean_float32_to_int<N>`: `0` for NaN, saturated beyond `[lo, hi]`, truncated toward 0;
/// the low bits of the signed value.
fn to_signed(x: f64, lo: f64, hi: f64, min: i64, max: i64, mask: u64) -> R<u64> {
    let r = if x.is_nan() { 0 } else if lo < x { if x < hi { x as i64 } else { max } } else { min };
    Ok(r as u64 & mask)
}
/// `lean_float_to_uint<N>` and `lean_float32_to_uint<N>`: `0` below 0 and for NaN, saturated at the top.
fn to_unsigned(x: f64, top: f64, max: u64) -> R<u64> {
    Ok(if 0.0 <= x { if x < top { x as u64 } else { max } } else { 0 })
}
crate::prim! { pub(crate) fn fto_u16(rt, x: f64) -> u16 { to_unsigned(x, 65536.0, u16::MAX as u64).map(|v| v as u16) } }
crate::prim! { pub(crate) fn fto_u32(rt, x: f64) -> u32 { to_unsigned(x, 4294967296.0, u32::MAX as u64).map(|v| v as u32) } }
crate::prim! { pub(crate) fn fto_i8(rt, x: f64) -> u8 { to_signed(x, -129.0, 128.0, i8::MIN as i64, i8::MAX as i64, 0xff).map(|v| v as u8) } }
crate::prim! { pub(crate) fn fto_i16(rt, x: f64) -> u16 { to_signed(x, -32769.0, 32768.0, i16::MIN as i64, i16::MAX as i64, 0xffff).map(|v| v as u16) } }
crate::prim! { pub(crate) fn fto_i32(rt, x: f64) -> u32 { to_signed(x, -2147483649.0, 2147483648.0, i32::MIN as i64, i32::MAX as i64, 0xffff_ffff).map(|v| v as u32) } }
/// `Float.toInt64`'s saturating conversion.
fn fto_i64_of(x: f64) -> R<u64> {
    to_signed(x, -9223372036854775809.0, 9223372036854775808.0, i64::MIN, i64::MAX, u64::MAX)
}
crate::prim! { pub(crate) fn fto_i64(rt, x: f64) -> u64 { fto_i64_of(x) } }
crate::prim! { pub(crate) fn fto_isize(rt, x: f64) -> usize { fto_i64_of(x).map(|v| v as usize) } }
crate::prim! { pub(crate) fn fto_float32(rt, x: f64) -> f32 { Ok(x as f32) } }

float32_2!(f32_add, |x, y| x + y);
float32_2!(f32_sub, |x, y| x - y);
float32_2!(f32_mul, |x, y| x * y);
float32_2!(f32_div, |x, y| x / y);
crate::prim! { pub(crate) fn f32_neg(rt, x: f32) -> f32 { Ok(-x) } }
crate::prim! { pub(crate) fn f32_beq(rt, x: f32, y: f32) -> bool { Ok(x == y) } }
crate::prim! { pub(crate) fn f32_lt(rt, x: f32, y: f32) -> bool { Ok(x < y) } }
crate::prim! { pub(crate) fn f32_le(rt, x: f32, y: f32) -> bool { Ok(x <= y) } }
/// The bits of `x`, a NaN as the canonical quiet NaN (`Float32.toBits`, `Float32.ofBits`).
fn canonical_bits32(x: u32) -> u32 {
    if f32::from_bits(x).is_nan() { 0x7fc0_0000 } else { x }
}
pub(crate) fn float32_to_bits_val(x: f32) -> u32 { canonical_bits32(x.to_bits()) }
pub(crate) fn float32_of_bits_val(x: u32) -> f32 { f32::from_bits(canonical_bits32(x)) }
crate::prim! { pub(crate) fn f32_to_bits(rt, x: f32) -> u32 { Ok(float32_to_bits_val(x)) } }
crate::prim! { pub(crate) fn f32_of_bits(rt, x: u32) -> f32 { Ok(float32_of_bits_val(x)) } }

crate::prim! {
    pub(crate) fn f_minimum(rt, a: f64, b: f64) -> f64 {
        Ok(if a.is_nan() || b.is_nan() { a + b } else if a == b { if a.is_sign_negative() { a } else { b } } else if a < b { a } else { b })
    }
}
crate::prim! {
    pub(crate) fn f_minimum_number(rt, a: f64, b: f64) -> f64 {
        Ok(if a.is_nan() && b.is_nan() { a + b } else if a.is_nan() { b } else if b.is_nan() { a } else if a == b { if a.is_sign_negative() { a } else { b } } else if a < b { a } else { b })
    }
}
crate::prim! {
    pub(crate) fn f_maximum(rt, a: f64, b: f64) -> f64 {
        Ok(if a.is_nan() || b.is_nan() { a + b } else if a == b { if a.is_sign_negative() { b } else { a } } else if a > b { a } else { b })
    }
}
crate::prim! {
    pub(crate) fn f_maximum_number(rt, a: f64, b: f64) -> f64 {
        Ok(if a.is_nan() && b.is_nan() { a + b } else if a.is_nan() { b } else if b.is_nan() { a } else if a == b { if a.is_sign_negative() { b } else { a } } else if a > b { a } else { b })
    }
}
crate::prim! {
    pub(crate) fn f32_minimum(rt, a: f32, b: f32) -> f32 {
        Ok(if a.is_nan() || b.is_nan() { a + b } else if a == b { if a.is_sign_negative() { a } else { b } } else if a < b { a } else { b })
    }
}
crate::prim! {
    pub(crate) fn f32_minimum_number(rt, a: f32, b: f32) -> f32 {
        Ok(if a.is_nan() && b.is_nan() { a + b } else if a.is_nan() { b } else if b.is_nan() { a } else if a == b { if a.is_sign_negative() { a } else { b } } else if a < b { a } else { b })
    }
}
crate::prim! {
    pub(crate) fn f32_maximum(rt, a: f32, b: f32) -> f32 {
        Ok(if a.is_nan() || b.is_nan() { a + b } else if a == b { if a.is_sign_negative() { b } else { a } } else if a > b { a } else { b })
    }
}
crate::prim! {
    pub(crate) fn f32_maximum_number(rt, a: f32, b: f32) -> f32 {
        Ok(if a.is_nan() && b.is_nan() { a + b } else if a.is_nan() { b } else if b.is_nan() { a } else if a == b { if a.is_sign_negative() { b } else { a } } else if a > b { a } else { b })
    }
}
pub(crate) fn float32_to_string_val(x: f32) -> Obj<Str> {
    float_to_string_val(x as f64)
}
crate::prim! { pub(crate) fn f32_to_string(rt, x: f32) -> Obj<Str> { Ok(float32_to_string_val(x)) } }
crate::prim! { pub(crate) fn f32_to_u8(rt, x: f32) -> u8 { to_unsigned(x as f64, 256.0, u8::MAX as u64).map(|v| v as u8) } }
crate::prim! { pub(crate) fn f32_to_u16(rt, x: f32) -> u16 { to_unsigned(x as f64, 65536.0, u16::MAX as u64).map(|v| v as u16) } }
crate::prim! { pub(crate) fn f32_to_u32(rt, x: f32) -> u32 { to_unsigned(x as f64, 4294967296.0, u32::MAX as u64).map(|v| v as u32) } }
crate::prim! { pub(crate) fn f32_to_u64(rt, x: f32) -> u64 { to_unsigned(x as f64, 18446744073709551616.0, u64::MAX) } }
crate::prim! { pub(crate) fn f32_to_usize(rt, x: f32) -> usize { to_unsigned(x as f64, 18446744073709551616.0, u64::MAX).map(|v| v as usize) } }
crate::prim! { pub(crate) fn f32_to_i8(rt, x: f32) -> u8 { to_signed(x as f64, -129.0, 128.0, i8::MIN as i64, i8::MAX as i64, 0xff).map(|v| v as u8) } }
crate::prim! { pub(crate) fn f32_to_i16(rt, x: f32) -> u16 { to_signed(x as f64, -32769.0, 32768.0, i16::MIN as i64, i16::MAX as i64, 0xffff).map(|v| v as u16) } }
crate::prim! { pub(crate) fn f32_to_i32(rt, x: f32) -> u32 { to_signed(x as f64, -2147483649.0, 2147483648.0, i32::MIN as i64, i32::MAX as i64, 0xffff_ffff).map(|v| v as u32) } }
/// `Float32.toInt64`'s saturating conversion.
fn f32_to_i64_of(x: f32) -> R<u64> {
    to_signed(x as f64, -9223372036854775809.0, 9223372036854775808.0, i64::MIN, i64::MAX, u64::MAX)
}
crate::prim! { pub(crate) fn f32_to_i64(rt, x: f32) -> u64 { f32_to_i64_of(x) } }
crate::prim! { pub(crate) fn f32_to_isize(rt, x: f32) -> usize { f32_to_i64_of(x).map(|v| v as usize) } }
crate::prim! { pub(crate) fn f32_isnan(rt, x: f32) -> bool { Ok(x.is_nan()) } }
crate::prim! { pub(crate) fn f32_isfinite(rt, x: f32) -> bool { Ok(x.is_finite()) } }
crate::prim! { pub(crate) fn f32_isinf(rt, x: f32) -> bool { Ok(x.is_infinite()) } }
pub(crate) fn float32_frexp_val(x: f32) -> Obj<Prod<Float32, Int>> {
    let mut e = 0i32;
    let m = frexpf(x, &mut e);
    Obj::pair(Obj::<Float32>::boxed(m), Obj::of_i64(if x.is_finite() { e as i64 } else { 0 }))
}
pub(crate) fn float32_scaleb_val(x: f32, i: Ref<Int>) -> f32 {
    match i.small() {
        Some(k) => scalbnf(x, k as i32),
        None if x == 0.0 || i.big().is_negative() => 0.0,
        None => x * f32::INFINITY,
    }
}
crate::prim! {
    /// `lean_float32_frexp`: the mantissa and, for a finite value, the exponent (`0` otherwise).
    pub(crate) fn f32_frexp(rt, x: f32) -> Obj<Prod<Float32, Int>> { Ok(float32_frexp_val(x)) }
}
crate::prim! {
    /// `lean_float32_scaleb`, as `lean_float_scaleb`.
    pub(crate) fn f32_scaleb(rt, x: f32, i: Ref<Int>) -> f32 { Ok(float32_scaleb_val(x, i)) }
}
crate::prim! { pub(crate) fn f32_to_float(rt, x: f32) -> f64 { Ok(x as f64) } }
libm1f!(f32_sin, sinf);
libm1f!(f32_cos, cosf);
libm1f!(f32_tan, tanf);
libm1f!(f32_asin, asinf);
libm1f!(f32_acos, acosf);
libm1f!(f32_atan, atanf);
libm1f!(f32_sinh, sinhf);
libm1f!(f32_cosh, coshf);
libm1f!(f32_tanh, tanhf);
libm1f!(f32_asinh, asinhf);
libm1f!(f32_acosh, acoshf);
libm1f!(f32_atanh, atanhf);
libm1f!(f32_exp, expf);
libm1f!(f32_exp2, exp2f);
libm1f!(f32_expm1, expm1f);
libm1f!(f32_log, logf);
libm1f!(f32_log1p, log1pf);
libm1f!(f32_log2, log2f);
libm1f!(f32_log10, log10f);
libm1f!(f32_sqrt, sqrtf);
libm1f!(f32_cbrt, cbrtf);
libm1f!(f32_erf, erff);
libm1f!(f32_erfc, erfcf);
libm1f!(f32_tgamma, tgammaf);
libm1f!(f32_trunc, truncf);
libm1f!(f32_ceil, ceilf);
libm1f!(f32_floor, floorf);
libm1f!(f32_round, roundf);
libm1f!(f32_abs, fabsf);
crate::prim! { pub(crate) fn f32_atan2(rt, y: f32, x: f32) -> f32 { Ok(atan2f(y, x)) } }
crate::prim! { pub(crate) fn f32_fmod(rt, x: f32, y: f32) -> f32 { Ok(fmodf(x, y)) } }
crate::prim! { pub(crate) fn f32_hypot(rt, x: f32, y: f32) -> f32 { Ok(hypotf(x, y)) } }
crate::prim! { pub(crate) fn f32_nextafter(rt, x: f32, y: f32) -> f32 { Ok(nextafterf(x, y)) } }
crate::prim! { pub(crate) fn f32_remainder(rt, x: f32, y: f32) -> f32 { Ok(remainderf(x, y)) } }
crate::prim! { pub(crate) fn f32_pow(rt, x: f32, y: f32) -> f32 { Ok(powf(x, y)) } }
crate::prim! { pub(crate) fn f32_fma(rt, x: f32, y: f32, z: f32) -> f32 { Ok(fmaf(x, y, z)) } }

pub(crate) fn nat_succ_val(x: Ref<Nat>) -> Obj<Nat> {
    match x.small() {
        Some(a) => Obj::of_u64(a as u64 + 1),
        None => Obj::<Nat>::of_big(x.big() + 1),
    }
}
pub(crate) fn nat_overflow_mul_val(a1: usize, a2: usize) -> Obj<Nat> {
    Obj::<Nat>::of_big(BigInt::from(a1 as u128 * a2 as u128))
}
/// `lean_nat_size_in_bytes`: upper bound on the size in bytes of `a` (one word for scalars).
pub(crate) fn nat_size_in_bytes_val(x: Ref<Nat>) -> usize {
    if x.is_scalar() { return std::mem::size_of::<usize>(); }
    let bits = x.big().bits() as usize;
    ((bits + 63) / 64).max(1) * std::mem::size_of::<u64>()
}
/// `lean_big_int_to_nat` consumes `a` (guaranteed non-negative by `lean_int_to_nat`).
pub(crate) fn big_int_to_nat_val(a: Obj<Int>) -> Obj<Nat> {
    let v = a.borrow().big();
    drop(a);
    Obj::<Nat>::of_big(if v.is_negative() { BigInt::zero() } else { v })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nat_shiftl_and_pow_trivial_bases_skip_huge_exponents() {
        let zero = Obj::<Nat>::of_u64(0);
        let one = Obj::<Nat>::of_u64(1);
        let three = Obj::<Nat>::of_u64(3);
        let four = Obj::<Nat>::of_u64(4);
        let huge = Obj::<Nat>::of_big(BigInt::one() << 100usize);
        let huge_small = Obj::<Nat>::of_u64(1_000_000);

        assert_eq!(nat_shiftl_val(zero.borrow(), huge.borrow()).borrow().big(), BigInt::zero());
        assert_eq!(nat_shiftl_val(zero.borrow(), huge_small.borrow()).borrow().big(), BigInt::zero());
        assert_eq!(nat_shiftl_val(three.borrow(), four.borrow()).borrow().big(), BigInt::from(48u64));

        assert_eq!(nat_pow_val(one.borrow(), huge.borrow()).borrow().big(), BigInt::one());
        assert_eq!(nat_pow_val(one.borrow(), huge_small.borrow()).borrow().big(), BigInt::one());
        assert_eq!(nat_pow_val(zero.borrow(), huge.borrow()).borrow().big(), BigInt::zero());
        assert_eq!(nat_pow_val(zero.borrow(), huge_small.borrow()).borrow().big(), BigInt::zero());
        assert_eq!(nat_pow_val(zero.borrow(), zero.borrow()).borrow().big(), BigInt::one());
        assert_eq!(nat_pow_val(huge.borrow(), zero.borrow()).borrow().big(), BigInt::one());
        assert_eq!(nat_pow_val(three.borrow(), four.borrow()).borrow().big(), BigInt::from(81u64));
    }

    #[test]
    fn small_and_big_int_nat_fast_paths_match_bigint() {
        use crate::views::{IrArg, IrDecl, IrDeclInfo, IrExpr, IrFnBody, IrParam, IrType, Name};
        struct NoHost;
        impl crate::interp::Host for NoHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut crate::interp::Rt<Self>, _: Ref<'_>) -> R<usize> { crate::interp::trap("external") }
            fn ext_proj<'a>(_: &mut crate::interp::Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { crate::interp::trap("external") }
            fn ext_sproj(_: &mut crate::interp::Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { crate::interp::trap("external") }
        }
        let mut rt = crate::interp::Rt::new(NoHost);
        crate::externs::register(&mut rt);

        let mk_wrap = |name: &str, callee: &str, params: &[(bool, Obj<IrType>)], ret_ty: Obj<IrType>| -> Obj<IrDecl> {
            let ps: Vec<_> = params.iter().enumerate()
                .map(|(i, (borrow, ty))| Obj::<IrParam>::new(Obj::<Nat>::small(i), *borrow, ty.clone()).erase())
                .collect();
            let xs: Obj<crate::view::Array<IrParam>> = Obj::array(ps.into_iter()).downcast().unwrap();
            let args: Vec<_> = (0..params.len())
                .map(|i| Obj::<IrArg>::var(Obj::<Nat>::small(i)).erase())
                .collect();
            let ys: Obj<crate::view::Array<IrArg>> = Obj::array(args.into_iter()).downcast().unwrap();
            let e = Obj::<IrExpr>::fap(Obj::<Name>::of_str(callee), ys, Obj::<Name>::anonymous_impl());
            let res_var = Obj::<Nat>::small(params.len());
            let body = Obj::<IrFnBody>::vdecl(
                res_var.clone(),
                ret_ty.clone(),
                e,
                Obj::<IrFnBody>::ret(Obj::<IrArg>::var(res_var)),
            );
            let none: Obj<crate::view::Opt<Name>> = Obj::scalar(0).downcast().unwrap();
            let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
            Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, ret_ty, body, info)
        };
        let obj = || Obj::<IrType>::object();
        let u8t = || Obj::<IrType>::uint8();
        let u64t = || Obj::<IrType>::uint64();
        // Run with `trace = true` so `Op::Bi2` exercises the `prims/num.rs` implementations directly,
        // and then again with `trace = false` to exercise the inline `Bi` paths through `Rt`.
        for trace in [true, false] {
            rt.trace = trace;
            let decls = [
                mk_wrap("N.natLt", "Nat.decLt", &[(true, obj()), (true, obj())], u8t()),
                mk_wrap("N.natLe", "Nat.decLe", &[(true, obj()), (true, obj())], u8t()),
                mk_wrap("N.natLog2", "Nat.log2", &[(true, obj())], obj()),
                mk_wrap("N.intOfNat", "Int.ofNat", &[(false, obj())], obj()),
                mk_wrap("N.intNegSucc", "Int.negSucc", &[(false, obj())], obj()),
                mk_wrap("N.intNeg", "Int.neg", &[(true, obj())], obj()),
                mk_wrap("N.intNatAbs", "Int.natAbs", &[(true, obj())], obj()),
                mk_wrap("N.intDecEq", "Int.decEq", &[(true, obj()), (true, obj())], u8t()),
                mk_wrap("N.i64OfInt", "Int64.ofInt", &[(true, obj())], u64t()),
                mk_wrap("N.i64ToInt", "Int64.toInt", &[(false, u64t())], obj()),
            ];
            if trace {
                for d in &decls {
                    rt.add_ir_decl(d.borrow());
                }
            }

            let big_nat = Obj::<Nat>::of_big(BigInt::one() << 64usize);
            let bigger_nat = Obj::<Nat>::of_big((BigInt::one() << 64usize) + BigInt::one());
            let mid_nat = Obj::<Nat>::of_u64((i32::MAX as u64) + 1);
            let max_i32_nat = Obj::<Nat>::of_u64(i32::MAX as u64);
            let zero_nat = Obj::<Nat>::of_u64(0);
            let small_nat = Obj::<Nat>::of_u64(42);

            let call_scalar = |rt: &mut crate::interp::Rt<NoHost>, name: &str, args: Vec<crate::typed::Value>| -> u64 {
                let f = rt.fun_id_of(Obj::<Name>::of_str(name).borrow());
                rt.call_values_scalar(f, args).unwrap()
            };
            let call_obj = |rt: &mut crate::interp::Rt<NoHost>, name: &str, args: Vec<crate::typed::Value>| -> Obj {
                let f = rt.fun_id_of(Obj::<Name>::of_str(name).borrow());
                rt.call_values(f, args).unwrap()
            };

            let v = crate::typed::Value::Obj;
            assert_eq!(call_scalar(&mut rt, "N.natLt", vec![v(small_nat.clone().erase()), v(big_nat.clone().erase())]), 1);
            assert_eq!(call_scalar(&mut rt, "N.natLt", vec![v(big_nat.clone().erase()), v(small_nat.clone().erase())]), 0);
            assert_eq!(call_scalar(&mut rt, "N.natLt", vec![v(big_nat.clone().erase()), v(bigger_nat.clone().erase())]), 1);
            assert_eq!(call_scalar(&mut rt, "N.natLe", vec![v(small_nat.clone().erase()), v(big_nat.clone().erase())]), 1);
            assert_eq!(call_scalar(&mut rt, "N.natLe", vec![v(big_nat.clone().erase()), v(small_nat.clone().erase())]), 0);
            assert_eq!(call_scalar(&mut rt, "N.natLe", vec![v(big_nat.clone().erase()), v(big_nat.clone().erase())]), 1);

            assert_eq!(call_obj(&mut rt, "N.natLog2", vec![v(zero_nat.clone().erase())]).borrow().unbox(), 0);
            assert_eq!(call_obj(&mut rt, "N.natLog2", vec![v(small_nat.clone().erase())]).borrow().unbox(), 5);
            assert_eq!(call_obj(&mut rt, "N.natLog2", vec![v(big_nat.clone().erase())]).borrow().unbox(), 64);

            let i_max = call_obj(&mut rt, "N.intOfNat", vec![v(max_i32_nat.clone().erase())]);
            assert_eq!(int_big(i_max.borrow()), BigInt::from(i32::MAX));
            let i_mid = call_obj(&mut rt, "N.intOfNat", vec![v(mid_nat.clone().erase())]);
            assert!(!i_mid.borrow().is_scalar());
            assert_eq!(int_big(i_mid.borrow()), BigInt::from(i32::MAX as i64 + 1));
            let big_addr = big_nat.borrow().addr();
            let i_big = call_obj(&mut rt, "N.intOfNat", vec![v(big_nat.clone().erase())]);
            assert_eq!(i_big.borrow().addr(), big_addr);
            assert_eq!(int_big(i_big.borrow()), BigInt::one() << 64usize);

            let i_m1 = call_obj(&mut rt, "N.intNegSucc", vec![v(zero_nat.clone().erase())]);
            assert!(i_m1.borrow().is_scalar());
            assert_eq!(int_big(i_m1.borrow()), BigInt::from(-1));
            let i_min = call_obj(&mut rt, "N.intNegSucc", vec![v(max_i32_nat.clone().erase())]);
            assert!(i_min.borrow().is_scalar());
            assert_eq!(int_big(i_min.borrow()), BigInt::from(i32::MIN));
            let i_below_min = call_obj(&mut rt, "N.intNegSucc", vec![v(mid_nat.clone().erase())]);
            assert!(!i_below_min.borrow().is_scalar());
            assert_eq!(int_big(i_below_min.borrow()), BigInt::from(i32::MIN as i64 - 1));

            let neg_m1 = call_obj(&mut rt, "N.intNeg", vec![v(i_m1.clone())]);
            assert_eq!(int_big(neg_m1.borrow()), BigInt::from(1));
            let neg_min = call_obj(&mut rt, "N.intNeg", vec![v(i_min.clone())]);
            assert!(!neg_min.borrow().is_scalar());
            assert_eq!(int_big(neg_min.borrow()), BigInt::from(-(i32::MIN as i64)));
            let neg_big = call_obj(&mut rt, "N.intNeg", vec![v(i_big.clone())]);
            assert_eq!(int_big(neg_big.borrow()), -(BigInt::one() << 64usize));

            assert_eq!(big(call_obj(&mut rt, "N.intNatAbs", vec![v(i_m1.clone())]).borrow()), BigInt::from(1));
            let abs_min = call_obj(&mut rt, "N.intNatAbs", vec![v(i_min.clone())]);
            assert!(abs_min.borrow().is_scalar());
            assert_eq!(big(abs_min.borrow()), BigInt::from(2147483648u64));
            let abs_big = call_obj(&mut rt, "N.intNatAbs", vec![v(neg_big.clone())]);
            assert_eq!(big(abs_big.borrow()), BigInt::one() << 64usize);

            assert_eq!(call_scalar(&mut rt, "N.intDecEq", vec![v(i_m1.clone()), v(i_m1.clone())]), 1);
            assert_eq!(call_scalar(&mut rt, "N.intDecEq", vec![v(i_m1.clone()), v(i_min.clone())]), 0);
            assert_eq!(call_scalar(&mut rt, "N.intDecEq", vec![v(i_m1.clone()), v(i_big.clone())]), 0);
            assert_eq!(call_scalar(&mut rt, "N.intDecEq", vec![v(i_big.clone()), v(i_m1.clone())]), 0);
            assert_eq!(call_scalar(&mut rt, "N.intDecEq", vec![v(neg_min.clone()), v(i_mid.clone())]), 1);
            assert_eq!(call_scalar(&mut rt, "N.intDecEq", vec![v(neg_min.clone()), v(i_big.clone())]), 0);

            assert_eq!(call_scalar(&mut rt, "N.i64OfInt", vec![v(i_m1.clone())]), u64::MAX);
            assert_eq!(call_scalar(&mut rt, "N.i64OfInt", vec![v(i_min.clone())]), (i32::MIN as i64) as u64);
            let ti_small = call_obj(&mut rt, "N.i64ToInt", vec![crate::typed::Value::Scalar(123)]);
            assert!(ti_small.borrow().is_scalar());
            assert_eq!(int_big(ti_small.borrow()), BigInt::from(123));
            let ti_neg = call_obj(&mut rt, "N.i64ToInt", vec![crate::typed::Value::Scalar((-5i64) as u64)]);
            assert!(ti_neg.borrow().is_scalar());
            assert_eq!(int_big(ti_neg.borrow()), BigInt::from(-5));
            let ti_big = call_obj(&mut rt, "N.i64ToInt", vec![crate::typed::Value::Scalar((i32::MAX as u64) + 1)]);
            assert!(!ti_big.borrow().is_scalar());
            assert_eq!(int_big(ti_big.borrow()), BigInt::from((i32::MAX as u64) + 1));
        }
    }

    #[test]
    fn lean_438_wide_mul_div_decimal_and_bignum_byte_layout() {
        // UInt64.mulHi & UInt64.divWide
        assert_eq!((((u64::MAX as u128) * (u64::MAX as u128)) >> 64) as u64, u64::MAX - 1);
        assert_eq!(((((1u64 as u128) << 64) | 0u128) / (3u64 as u128)) as u64, 0x5555_5555_5555_5555);

        // parse_decimal_digits strict vs non-strict (decodeDecimalLit vs String.Slice.toNat?)
        assert_eq!(parse_decimal_digits(b"0", true).unwrap().borrow().big(), BigInt::zero());
        assert_eq!(parse_decimal_digits(b"1_000_000", true).unwrap().borrow().big(), BigInt::from(1_000_000u64));
        assert!(parse_decimal_digits(b"", true).is_none());
        assert!(parse_decimal_digits(b"_123", true).is_none());
        assert!(parse_decimal_digits(b"123_", true).is_none());
        assert!(parse_decimal_digits(b"12__34", true).is_none());
        assert_eq!(parse_decimal_digits(b"", false).unwrap().borrow().big(), BigInt::zero());
        assert_eq!(parse_decimal_digits(b"_12__34_", false).unwrap().borrow().big(), BigInt::from(1234u64));
        let big_str = b"123456789012345678901234567890";
        let big_val = parse_decimal_digits(big_str, true).unwrap();
        assert_eq!(big_val.borrow().big().to_string(), "123456789012345678901234567890");
        assert_eq!(parse_decimal_digits(b"1234567890_1234567890_1234567890", false).unwrap().borrow().big(), big_val.borrow().big());

        // ByteArray bignum layout (tag = SCALAR_ARRAY, elem_size = 1, LE u64 limbs + trailing 1u8 when negative)
        let big_pos = Obj::<Nat>::of_u64(1u64 << 63);
        assert_eq!(big_pos.borrow().erase().tag(), SCALAR_ARRAY);
        assert_eq!(big_pos.borrow().erase().scalar_array(), (1, &(1u64 << 63).to_le_bytes()[..]));
        assert_eq!(big_pos.borrow().big(), BigInt::from(1u64 << 63));
        assert_eq!(big_pos.borrow().to_machine::<u64>(), Some(1u64 << 63));

        let big_neg = Obj::<Int>::of_i64(-(1i64 << 31) - 1);
        assert_eq!(big_neg.borrow().erase().tag(), SCALAR_ARRAY);
        let (elem, bytes) = big_neg.borrow().erase().scalar_array();
        assert_eq!(elem, 1);
        assert_eq!(bytes.len(), 9);
        assert_eq!(bytes[8], 1);
        assert_eq!(&bytes[..8], &((1u64 << 31) + 1).to_le_bytes());
        assert_eq!(big_neg.borrow().big(), BigInt::from(-(1i64 << 31) - 1));
    }
}
