//! Complete Lean 4.37.0 `Level` and `Expr` runtime externs for standalone direct-LLVM executables.
//!
//! Covers all 25 stateless `Level`/`Expr` externs:
//! - `lean_level_mk_data`, `lean_level_eq`
//! - `lean_expr_mk_data`, `lean_expr_mk_app_data`
//! - `lean_expr_eqv`, `lean_expr_equal`, `lean_expr_eqv_budgeted`, `lean_expr_equal_budgeted`
//! - `lean_expr_lt`, `lean_expr_quick_lt`
//! - `lean_expr_has_loose_bvar`, `lean_expr_lift_loose_bvars`, `lean_expr_lower_loose_bvars`
//! - `lean_expr_instantiate`, `lean_expr_instantiate1`, `lean_expr_instantiate_range`,
//!   `lean_expr_instantiate_rev`, `lean_expr_instantiate_rev_range`
//! - `lean_expr_abstract`, `lean_expr_abstract_range`
//! - `lean_expr_instantiate_level_params`
//! - `lean_expr_dbg_to_string`
//! - `lean_find_expr`, `lean_find_ext_expr`, `lean_replace_expr`

use lean_rt::obj::{ARRAY, MAX_CTOR_TAG, MPZ, O, Obj, Ref, STRING, bx};
use lean_rt::prog::expr_app_data;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::cmp::Ordering;

unsafe extern "C" {
    fn lean_apply_1(f: O, a: O) -> O;
    fn lean_internal_panic(msg: *const std::ffi::c_char) -> !;

    pub(crate) fn lean_level_mk_succ(u: O) -> O;
    pub(crate) fn lean_level_mk_max(u: O, v: O) -> O;
    pub(crate) fn lean_level_mk_imax(u: O, v: O) -> O;
    pub(crate) fn lean_level_instantiate_params(u: O, ps: O, vs: O) -> O;

    pub(crate) fn lean_expr_mk_bvar(idx: O) -> O;
    pub(crate) fn lean_expr_mk_fvar(id: O) -> O;
    pub(crate) fn lean_expr_mk_sort(u: O) -> O;
    pub(crate) fn lean_expr_mk_const(n: O, us: O) -> O;
    pub(crate) fn lean_expr_mk_app(f: O, a: O) -> O;
    pub(crate) fn lean_expr_mk_lambda(n: O, d: O, b: O, bi: u8) -> O;
    pub(crate) fn lean_expr_mk_forall(n: O, d: O, b: O, bi: u8) -> O;
    pub(crate) fn lean_expr_mk_let(n: O, t: O, v: O, b: O, nondep: u8) -> O;
    pub(crate) fn lean_expr_mk_mdata(d: O, e: O) -> O;
    pub(crate) fn lean_expr_mk_proj(s: O, idx: O, e: O) -> O;

    #[cfg(not(test))]
    fn lean_data_value_beq(a: O, b: O) -> u8;
    fn lean_name_mk_string(p: O, s: O) -> O;
    fn lean_name_mk_numeral(p: O, n: O) -> O;
}

// `Level` constructor tags (`Lean/Level.lean`).
pub(crate) const LVL_ZERO: u8 = 0;
pub(crate) const LVL_SUCC: u8 = 1;
pub(crate) const LVL_MAX: u8 = 2;
pub(crate) const LVL_IMAX: u8 = 3;
pub(crate) const LVL_PARAM: u8 = 4;
pub(crate) const LVL_MVAR: u8 = 5;

// `Expr` constructor tags (`Lean/Expr.lean`).
pub(crate) const EXPR_BVAR: u8 = 0;
pub(crate) const EXPR_FVAR: u8 = 1;
pub(crate) const EXPR_MVAR: u8 = 2;
pub(crate) const EXPR_SORT: u8 = 3;
pub(crate) const EXPR_CONST: u8 = 4;
pub(crate) const EXPR_APP: u8 = 5;
pub(crate) const EXPR_LAM: u8 = 6;
pub(crate) const EXPR_FORALL: u8 = 7;
pub(crate) const EXPR_LET: u8 = 8;
pub(crate) const EXPR_LIT: u8 = 9;
pub(crate) const EXPR_MDATA: u8 = 10;
pub(crate) const EXPR_PROJ: u8 = 11;

#[inline(always)]
pub(crate) fn level_kind(l: Ref<'_>) -> u8 {
    if l.is_scalar() { LVL_ZERO } else { l.obj_tag() as u8 }
}

#[inline(always)]
pub(crate) fn level_data(l: Ref<'_>) -> u64 {
    if l.is_scalar() {
        2221
    } else {
        let n = l.num_objs();
        l.scalar_field::<u64>(n, 0)
    }
}

#[inline(always)]
pub(crate) fn level_hash(l: Ref<'_>) -> u32 {
    level_data(l) as u32
}

#[inline(always)]
pub(crate) fn level_depth(l: Ref<'_>) -> u32 {
    (level_data(l) >> 40) as u32
}

#[inline(always)]
pub(crate) fn level_has_mvar(l: Ref<'_>) -> bool {
    ((level_data(l) >> 32) & 1) != 0
}

#[inline(always)]
pub(crate) fn level_has_param(l: Ref<'_>) -> bool {
    ((level_data(l) >> 33) & 1) != 0
}

#[inline(always)]
pub(crate) fn expr_kind(e: Ref<'_>) -> u8 {
    e.obj_tag() as u8
}

#[inline(always)]
pub(crate) fn expr_data(e: Ref<'_>) -> u64 {
    let n = e.num_objs();
    e.scalar_field::<u64>(n, 0)
}

#[inline(always)]
pub(crate) fn expr_hash(e: Ref<'_>) -> u32 {
    expr_data(e) as u32
}

#[inline(always)]
pub(crate) fn expr_loose_bvar_range(e: Ref<'_>) -> u32 {
    (expr_data(e) >> 44) as u32
}

#[inline(always)]
pub(crate) fn expr_has_loose_bvars(e: Ref<'_>) -> bool {
    expr_loose_bvar_range(e) > 0
}

#[inline(always)]
pub(crate) fn expr_has_fvar(e: Ref<'_>) -> bool {
    ((expr_data(e) >> 40) & 1) != 0
}

#[inline(always)]
pub(crate) fn expr_has_expr_mvar(e: Ref<'_>) -> bool {
    ((expr_data(e) >> 41) & 1) != 0
}

#[inline(always)]
pub(crate) fn expr_has_mvar(e: Ref<'_>) -> bool {
    ((expr_data(e) >> 41) & 3) != 0
}

#[inline(always)]
pub(crate) fn expr_has_level_param(e: Ref<'_>) -> bool {
    ((expr_data(e) >> 43) & 1) != 0
}

#[inline(always)]
pub(crate) fn expr_binder_info(e: Ref<'_>) -> u8 {
    e.scalar_field::<u8>(3, 8)
}

#[inline(always)]
pub(crate) fn expr_let_nondep(e: Ref<'_>) -> u8 {
    e.scalar_field::<u8>(4, 8)
}

#[inline(always)]
pub(crate) fn mk_bvar(idx: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_bvar(idx.into_raw()) as u64) }
}

#[inline(always)]
pub(crate) fn mk_fvar(id: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_fvar(id.into_raw()) as u64) }
}

#[inline(always)]
pub(crate) fn mk_sort(u: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_sort(u.into_raw()) as u64) }
}

#[inline(always)]
pub(crate) fn mk_const(n: Obj, us: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_const(n.into_raw(), us.into_raw()) as u64) }
}

#[inline(always)]
pub(crate) fn mk_app(f: Obj, a: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_app(f.into_raw(), a.into_raw()) as u64) }
}

#[inline(always)]
pub(crate) fn mk_binding(kind: u8, n: Obj, d: Obj, b: Obj, bi: u8) -> Obj {
    let raw = if kind == EXPR_LAM {
        unsafe { lean_expr_mk_lambda(n.into_raw(), d.into_raw(), b.into_raw(), bi) }
    } else {
        unsafe { lean_expr_mk_forall(n.into_raw(), d.into_raw(), b.into_raw(), bi) }
    };
    unsafe { Obj::from_word(raw as u64) }
}

#[inline(always)]
pub(crate) fn mk_let(n: Obj, t: Obj, v: Obj, b: Obj, nondep: u8) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_let(n.into_raw(), t.into_raw(), v.into_raw(), b.into_raw(), nondep) as u64) }
}

#[inline(always)]
pub(crate) fn mk_mdata(d: Obj, e: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_mdata(d.into_raw(), e.into_raw()) as u64) }
}

#[inline(always)]
pub(crate) fn mk_proj(s: Obj, idx: Obj, e: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_proj(s.into_raw(), idx.into_raw(), e.into_raw()) as u64) }
}

#[inline(always)]
pub(crate) fn update_mdata(e: Ref<'_>, new_e: Obj) -> Obj {
    if e.field(1).same(new_e.borrow()) {
        e.to_owned()
    } else {
        mk_mdata(e.field(0).to_owned(), new_e)
    }
}

#[inline(always)]
pub(crate) fn update_proj(e: Ref<'_>, new_e: Obj) -> Obj {
    if e.field(2).same(new_e.borrow()) {
        e.to_owned()
    } else {
        mk_proj(e.field(0).to_owned(), e.field(1).to_owned(), new_e)
    }
}

#[inline(always)]
pub(crate) fn update_app(e: Ref<'_>, new_f: Obj, new_a: Obj) -> Obj {
    if e.field(0).same(new_f.borrow()) && e.field(1).same(new_a.borrow()) {
        e.to_owned()
    } else {
        mk_app(new_f, new_a)
    }
}

#[inline(always)]
pub(crate) fn update_binding(e: Ref<'_>, new_d: Obj, new_b: Obj) -> Obj {
    if e.field(1).same(new_d.borrow()) && e.field(2).same(new_b.borrow()) {
        e.to_owned()
    } else {
        mk_binding(expr_kind(e), e.field(0).to_owned(), new_d, new_b, expr_binder_info(e))
    }
}

#[inline(always)]
pub(crate) fn update_let(e: Ref<'_>, new_t: Obj, new_v: Obj, new_b: Obj) -> Obj {
    if e.field(1).same(new_t.borrow()) && e.field(2).same(new_v.borrow()) && e.field(3).same(new_b.borrow()) {
        e.to_owned()
    } else {
        mk_let(e.field(0).to_owned(), new_t, new_v, new_b, expr_let_nondep(e))
    }
}

#[inline(always)]
pub(crate) fn update_sort(e: Ref<'_>, new_u: Obj) -> Obj {
    if e.field(0).same(new_u.borrow()) {
        e.to_owned()
    } else {
        mk_sort(new_u)
    }
}

#[inline(always)]
pub(crate) fn update_const(e: Ref<'_>, new_ls: Obj) -> Obj {
    if e.field(1).same(new_ls.borrow()) {
        e.to_owned()
    } else {
        mk_const(e.field(0).to_owned(), new_ls)
    }
}

// ============================================================================
// Nat / Name / Literal / KVMap / Level comparisons
// ============================================================================

pub(crate) fn nat_eq(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.same(b) {
        return true;
    }
    if a.is_scalar() || b.is_scalar() {
        return false;
    }
    a.big_number() == b.big_number()
}

pub(crate) fn nat_cmp(a: Ref<'_>, b: Ref<'_>) -> Ordering {
    if a.same(b) {
        return Ordering::Equal;
    }
    match (a.is_scalar(), b.is_scalar()) {
        (true, true) => a.unbox().cmp(&b.unbox()),
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (false, false) => a.big_number().cmp(&b.big_number()),
    }
}

fn nat_ge_u64(a: Ref<'_>, v: u64) -> bool {
    if a.is_scalar() {
        (a.unbox() as u64) >= v
    } else {
        true
    }
}

fn nat_eq_u64(a: Ref<'_>, v: u64) -> bool {
    a.is_scalar() && (a.unbox() as u64) == v
}

pub(crate) fn nat_obj(n: usize) -> Obj {
    if n <= (usize::MAX >> 1) {
        Obj::scalar(n)
    } else {
        Obj::big_int(num_bigint::BigInt::from(n))
    }
}

fn nat_sub_usize(a: Ref<'_>, n: usize) -> Obj {
    if a.is_scalar() {
        nat_obj(a.unbox() - n)
    } else {
        let bi = a.big_number().expect("Nat") - n;
        Obj::big_int(bi)
    }
}

fn nat_add_usize(a: Ref<'_>, n: usize) -> Obj {
    if a.is_scalar() {
        if let Some(v) = a.unbox().checked_add(n) {
            return nat_obj(v);
        }
    }
    let bi = if a.is_scalar() {
        num_bigint::BigInt::from(a.unbox()) + n
    } else {
        a.big_number().expect("Nat") + n
    };
    Obj::big_int(bi)
}

pub(crate) fn name_hash(n: Ref<'_>) -> u64 {
    if n.is_scalar() { 1723 } else { n.scalar_field::<u64>(2, 0) }
}

pub(crate) fn name_eq(mut a: Ref<'_>, mut b: Ref<'_>) -> bool {
    loop {
        if a.same(b) {
            return true;
        }
        if a.is_scalar() || b.is_scalar() {
            return false;
        }
        if a.obj_tag() != b.obj_tag() || name_hash(a) != name_hash(b) {
            return false;
        }
        if a.obj_tag() == 1 {
            if a.field(1).bytes() != b.field(1).bytes() {
                return false;
            }
        } else if !nat_eq(a.field(1), b.field(1)) {
            return false;
        }
        a = a.field(0);
        b = b.field(0);
    }
}

fn name_limbs<'a>(mut n: Ref<'a>) -> SmallVec<[Ref<'a>; 8]> {
    let mut limbs = SmallVec::new();
    while !n.is_scalar() {
        limbs.push(n);
        n = n.field(0);
    }
    limbs.reverse();
    limbs
}

/// Exact port of stock `name::cmp_core` (`src/util/name.cpp:122`).
/// Note: numeral (`tag 2`) compares `<` string (`tag 1`).
pub(crate) fn name_cmp(a: Ref<'_>, b: Ref<'_>) -> Ordering {
    if a.same(b) {
        return Ordering::Equal;
    }
    let la = name_limbs(a);
    let lb = name_limbs(b);
    for (x, y) in la.iter().zip(lb.iter()) {
        let kx = x.obj_tag();
        let ky = y.obj_tag();
        if kx != ky {
            return if kx == 1 { Ordering::Greater } else { Ordering::Less };
        }
        let ord = if kx == 1 {
            x.field(1).bytes().cmp(y.field(1).bytes())
        } else {
            nat_cmp(x.field(1), y.field(1))
        };
        if ord != Ordering::Equal {
            return ord;
        }
    }
    la.len().cmp(&lb.len())
}

pub(crate) fn name_lt(a: Ref<'_>, b: Ref<'_>) -> bool {
    name_cmp(a, b) == Ordering::Less
}

pub(crate) fn level_eq(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.same(b) {
        return true;
    }
    let ka = level_kind(a);
    if ka != level_kind(b) || level_hash(a) != level_hash(b) {
        return false;
    }
    match ka {
        LVL_ZERO => true,
        LVL_PARAM | LVL_MVAR => name_eq(a.field(0), b.field(0)),
        LVL_SUCC => level_depth(a) == level_depth(b) && level_eq(a.field(0), b.field(0)),
        LVL_MAX | LVL_IMAX => {
            level_depth(a) == level_depth(b)
                && level_eq(a.field(0), b.field(0))
                && level_eq(a.field(1), b.field(1))
        }
        _ => false,
    }
}

fn levels_eq(mut a: Ref<'_>, mut b: Ref<'_>) -> bool {
    loop {
        if a.same(b) {
            return true;
        }
        if a.is_scalar() || b.is_scalar() {
            return false;
        }
        if !level_eq(a.field(0), b.field(0)) {
            return false;
        }
        a = a.field(1);
        b = b.field(1);
    }
}

fn level_lt(a: Ref<'_>, b: Ref<'_>, use_hash: bool) -> bool {
    if a.same(b) {
        return false;
    }
    let da = level_depth(a);
    let db = level_depth(b);
    if da != db {
        return da < db;
    }
    let ka = level_kind(a);
    let kb = level_kind(b);
    if ka != kb {
        return ka < kb;
    }
    if use_hash {
        let ha = level_hash(a);
        let hb = level_hash(b);
        if ha != hb {
            return ha < hb;
        }
    }
    if level_eq(a, b) {
        return false;
    }
    match ka {
        LVL_PARAM | LVL_MVAR => name_lt(a.field(0), b.field(0)),
        LVL_MAX | LVL_IMAX => {
            if !level_eq(a.field(0), b.field(0)) {
                level_lt(a.field(0), b.field(0), use_hash)
            } else {
                level_lt(a.field(1), b.field(1), use_hash)
            }
        }
        LVL_SUCC => level_lt(a.field(0), b.field(0), use_hash),
        _ => false,
    }
}

fn levels_lt(mut a: Ref<'_>, mut b: Ref<'_>, use_hash: bool) -> bool {
    loop {
        if a.is_scalar() {
            return !b.is_scalar();
        }
        if b.is_scalar() {
            return false;
        }
        if !level_eq(a.field(0), b.field(0)) {
            return level_lt(a.field(0), b.field(0), use_hash);
        }
        a = a.field(1);
        b = b.field(1);
    }
}

fn lit_eq(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.same(b) {
        return true;
    }
    if a.obj_tag() != b.obj_tag() {
        return false;
    }
    if a.obj_tag() == 0 {
        nat_eq(a.field(0), b.field(0))
    } else {
        a.field(0).bytes() == b.field(0).bytes()
    }
}

fn lit_lt(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.obj_tag() != b.obj_tag() {
        return a.obj_tag() < b.obj_tag();
    }
    if a.obj_tag() == 0 {
        nat_cmp(a.field(0), b.field(0)) == Ordering::Less
    } else {
        a.field(0).bytes() < b.field(0).bytes()
    }
}

fn data_value_eq(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.same(b) {
        return true;
    }
    if a.obj_tag() != b.obj_tag() {
        return false;
    }
    #[cfg(not(test))]
    {
        unsafe { lean_data_value_beq(a.to_owned().into_raw(), b.to_owned().into_raw()) != 0 }
    }
    #[cfg(test)]
    {
        match a.obj_tag() {
            0 => a.field(0).bytes() == b.field(0).bytes(),
            1 => a.scalar_field::<u8>(0, 0) == b.scalar_field::<u8>(0, 0),
            2 => name_eq(a.field(0), b.field(0)),
            3 => nat_cmp(a.field(0), b.field(0)) == Ordering::Equal,
            _ => false,
        }
    }
}

fn data_value_lt(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.obj_tag() != b.obj_tag() {
        return a.obj_tag() < b.obj_tag();
    }
    match a.obj_tag() {
        0 => a.field(0).bytes() < b.field(0).bytes(),
        1 => a.scalar_field::<u8>(0, 0) < b.scalar_field::<u8>(0, 0),
        2 => name_lt(a.field(0), b.field(0)),
        3 => nat_cmp(a.field(0), b.field(0)) == Ordering::Less,
        _ => false,
    }
}

fn kvmap_eq(mut a: Ref<'_>, mut b: Ref<'_>) -> bool {
    loop {
        if a.same(b) {
            return true;
        }
        if a.is_scalar() || b.is_scalar() {
            return false;
        }
        let pa = a.field(0);
        let pb = b.field(0);
        if !name_eq(pa.field(0), pb.field(0)) || !data_value_eq(pa.field(1), pb.field(1)) {
            return false;
        }
        a = a.field(1);
        b = b.field(1);
    }
}

fn kvmap_lt(mut a: Ref<'_>, mut b: Ref<'_>) -> bool {
    loop {
        if a.is_scalar() {
            return !b.is_scalar();
        }
        if b.is_scalar() {
            return false;
        }
        let pa = a.field(0);
        let pb = b.field(0);
        if !name_eq(pa.field(0), pb.field(0)) {
            return name_lt(pa.field(0), pb.field(0));
        }
        if !data_value_eq(pa.field(1), pb.field(1)) {
            return data_value_lt(pa.field(1), pb.field(1));
        }
        a = a.field(1);
        b = b.field(1);
    }
}

fn internal_panic(msg: &std::ffi::CStr) -> ! {
    // SAFETY: `msg` is a valid NUL-terminated C string literal; `lean_internal_panic` aborts.
    unsafe { lean_internal_panic(msg.as_ptr()) }
}

macro_rules! expr_arg_ty {
    (b) => { O };
    (own) => { O };
    ($ty:ty) => { $ty };
}

macro_rules! expr_arg_conv {
    (b, $arg:ident) => { unsafe { Ref::from_word($arg as u64) } };
    (own, $arg:ident) => { unsafe { Obj::from_word($arg as u64) } };
    ($ty:ty, $arg:ident) => { $arg };
}

macro_rules! def_expr_c_abi {
    ($( $name:ident ( $($arg:ident : $kind:tt),* ) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($($arg : expr_arg_ty!($kind)),*) -> $ret {
                $( let $arg = expr_arg_conv!($kind, $arg); )*
                $body
            }
        )*
    };
}

// ============================================================================
// Level.mkData / Level.beq / Expr.mkData / Expr.mkAppData
// ============================================================================

def_expr_c_abi! {
    lean_level_mk_data(h: u64, d_obj: own, has_mvar: u8, has_param: u8) -> u64 => {
        let r = d_obj.borrow();
        if !r.is_scalar() {
            internal_panic(c"universe level depth is too big");
        }
        let d = r.unbox();
        if d > 16_777_215 {
            internal_panic(c"universe level depth is too big");
        }
        (h as u32 as u64) | ((has_mvar as u64) << 32) | ((has_param as u64) << 33) | ((d as u64) << 40)
    };
    lean_level_eq(ra: b, rb: b) -> u8 => level_eq(ra, rb) as u8;
    lean_expr_mk_data(
        hash: u32,
        r_obj: own,
        approx_depth: u32,
        has_fvar: u8,
        has_expr_mvar: u8,
        has_level_mvar: u8,
        has_level_param: u8
    ) -> u64 => {
        let r_ref = r_obj.borrow();
        if !r_ref.is_scalar() {
            internal_panic(c"too many bound variables");
        }
        let range = r_ref.unbox();
        if range > 1_048_575 {
            internal_panic(c"too many bound variables");
        }
        let depth = approx_depth.min(255) as u64;
        (hash as u64)
            | (depth << 32)
            | ((has_fvar as u64) << 40)
            | ((has_expr_mvar as u64) << 41)
            | ((has_level_mvar as u64) << 42)
            | ((has_level_param as u64) << 43)
            | ((range as u64) << 44)
    };
    lean_expr_data(e: b) -> u64 => expr_data(e);
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_expr_mk_app_data(f_data: u64, a_data: u64) -> u64 {
    expr_app_data(f_data, a_data)
}

// ============================================================================
// Expr.eqv / Expr.equal / Expr.eqvBudgeted / Expr.equalBudgeted
// ============================================================================

struct ExprEqFn<const COMPARE_BINDER: bool> {
    cache: Option<FxHashSet<(usize, usize)>>,
    counter: usize,
}

impl<const COMPARE_BINDER: bool> ExprEqFn<COMPARE_BINDER> {
    fn new() -> Self {
        Self { cache: None, counter: 0 }
    }

    fn check_cache(&mut self, a: Ref<'_>, b: Ref<'_>) -> bool {
        if !a.is_shared() || !b.is_shared() {
            return false;
        }
        let cache = self.cache.get_or_insert_with(FxHashSet::default);
        !cache.insert((a.addr(), b.addr()))
    }

    fn apply(&mut self, a: Ref<'_>, b: Ref<'_>, root: bool) -> bool {
        if a.same(b) {
            return true;
        }
        if expr_hash(a) != expr_hash(b) {
            return false;
        }
        let ka = expr_kind(a);
        if ka != expr_kind(b) {
            return false;
        }
        match ka {
            EXPR_BVAR => return nat_eq(a.field(0), b.field(0)),
            EXPR_LIT => return lit_eq(a.field(0), b.field(0)),
            EXPR_MVAR | EXPR_FVAR => return name_eq(a.field(0), b.field(0)),
            EXPR_SORT => return level_eq(a.field(0), b.field(0)),
            _ => {}
        }
        if !root && self.check_cache(a, b) {
            return true;
        }
        self.counter += 1;
        match ka {
            EXPR_MDATA => self.apply(a.field(1), b.field(1), false) && kvmap_eq(a.field(0), b.field(0)),
            EXPR_PROJ => {
                self.apply(a.field(2), b.field(2), false)
                    && name_eq(a.field(0), b.field(0))
                    && nat_eq(a.field(1), b.field(1))
            }
            EXPR_CONST => name_eq(a.field(0), b.field(0)) && levels_eq(a.field(1), b.field(1)),
            EXPR_APP => {
                if !self.apply(a.field(1), b.field(1), false) {
                    return false;
                }
                let mut ca = a.field(0);
                let mut cb = b.field(0);
                while expr_kind(ca) == EXPR_APP {
                    if expr_kind(cb) != EXPR_APP {
                        return false;
                    }
                    if !self.apply(ca.field(1), cb.field(1), false) {
                        return false;
                    }
                    ca = ca.field(0);
                    cb = cb.field(0);
                }
                self.apply(ca, cb, false)
            }
            EXPR_LAM | EXPR_FORALL => {
                self.apply(a.field(1), b.field(1), false)
                    && self.apply(a.field(2), b.field(2), false)
                    && (!COMPARE_BINDER || name_eq(a.field(0), b.field(0)))
                    && (!COMPARE_BINDER || expr_binder_info(a) == expr_binder_info(b))
            }
            EXPR_LET => {
                self.apply(a.field(1), b.field(1), false)
                    && self.apply(a.field(2), b.field(2), false)
                    && self.apply(a.field(3), b.field(3), false)
                    && expr_let_nondep(a) == expr_let_nondep(b)
                    && (!COMPARE_BINDER || name_eq(a.field(0), b.field(0)))
            }
            _ => unreachable!(),
        }
    }
}

impl<const COMPARE_BINDER: bool> Drop for ExprEqFn<COMPARE_BINDER> {
    fn drop(&mut self) {
        if self.counter > 0 {
            lean_rt::obj::add_heartbeats(self.counter as u64);
        }
    }
}

pub(crate) fn expr_eqv(a: Ref<'_>, b: Ref<'_>) -> bool {
    ExprEqFn::<false>::new().apply(a, b, true)
}

def_expr_c_abi! {
    lean_expr_eqv(ra: b, rb: b) -> u8 => ExprEqFn::<false>::new().apply(ra, rb, true) as u8;
    lean_expr_equal(ra: b, rb: b) -> u8 => ExprEqFn::<true>::new().apply(ra, rb, true) as u8;
}

fn eq_budgeted(a: Ref<'_>, b: Ref<'_>, binders: bool, mut remaining: usize) -> u8 {
    enum Work<'a> {
        Pair(Ref<'a>, Ref<'a>, bool),
        AppSpine(Ref<'a>, Ref<'a>),
        Fields(Ref<'a>, Ref<'a>),
        MData(Ref<'a>, Ref<'a>),
    }
    #[inline]
    fn consume_n(rem: &mut usize, n: usize) -> bool {
        if *rem < n {
            *rem = 0;
            false
        } else {
            *rem -= n;
            true
        }
    }
    fn charge_payload(root: Ref<'_>, rem: &mut usize) -> bool {
        let mut stack: SmallVec<[Ref<'_>; 16]> = SmallVec::from_slice(&[root]);
        while let Some(o) = stack.pop() {
            if o.is_scalar() {
                continue;
            }
            match o.obj_tag() as u8 {
                0..=MAX_CTOR_TAG => {
                    let n = o.num_objs();
                    if !consume_n(rem, n) {
                        return false;
                    }
                    for i in (0..n).rev() {
                        stack.push(o.field(i));
                    }
                }
                ARRAY => {
                    let n = o.array_size();
                    if !consume_n(rem, n) {
                        return false;
                    }
                    for i in (0..n).rev() {
                        stack.push(o.array_get(i));
                    }
                }
                STRING => {
                    if !consume_n(rem, o.bytes().len() + 1) {
                        return false;
                    }
                }
                MPZ => {
                    let bytes = o.big_number().map_or(1, |n| (n.bits() as usize).div_ceil(8).max(1));
                    if !consume_n(rem, bytes) {
                        return false;
                    }
                }
                _ => {
                    *rem = 0;
                    return false;
                }
            }
        }
        true
    }
    #[inline]
    fn push_spine<'a>(todo: &mut SmallVec<[Work<'a>; 16]>, a: Ref<'a>, b: Ref<'a>) {
        if !a.same(b) || expr_kind(a) == EXPR_APP {
            todo.push(Work::AppSpine(a, b));
        }
    }

    let mut todo: SmallVec<[Work<'_>; 16]> = SmallVec::new();
    todo.push(Work::Pair(a, b, true));
    let mut seen: Option<FxHashSet<(usize, usize)>> = None;

    while let Some(item) = todo.pop() {
        let (a, b, root) = match item {
            Work::Pair(a, b, root) => (a, b, root),
            Work::AppSpine(ca, cb) => {
                if expr_kind(ca) == EXPR_APP {
                    if expr_kind(cb) != EXPR_APP {
                        return 0;
                    }
                    if !consume_n(&mut remaining, 1) {
                        return 2;
                    }
                    push_spine(&mut todo, ca.field(0), cb.field(0));
                    todo.push(Work::Pair(ca.field(1), cb.field(1), false));
                } else {
                    todo.push(Work::Pair(ca, cb, false));
                }
                continue;
            }
            Work::Fields(a, b) => {
                let eq = match expr_kind(a) {
                    EXPR_LAM | EXPR_FORALL => {
                        name_eq(a.field(0), b.field(0)) && expr_binder_info(a) == expr_binder_info(b)
                    }
                    EXPR_LET => {
                        expr_let_nondep(a) == expr_let_nondep(b)
                            && (!binders || name_eq(a.field(0), b.field(0)))
                    }
                    EXPR_PROJ => name_eq(a.field(0), b.field(0)) && nat_eq(a.field(1), b.field(1)),
                    _ => unreachable!(),
                };
                if !eq {
                    return 0;
                }
                continue;
            }
            Work::MData(mut ia, mut ib) => {
                while !ia.is_scalar() && !ib.is_scalar() {
                    if ia.same(ib) {
                        break;
                    }
                    if !consume_n(&mut remaining, 1) {
                        return 2;
                    }
                    let pa = ia.field(0);
                    let pb = ib.field(0);
                    if !name_eq(pa.field(0), pb.field(0)) {
                        return 0;
                    }
                    let da = pa.field(1);
                    let db = pb.field(1);
                    if !da.same(db) {
                        if da.obj_tag() != db.obj_tag() {
                            return 0;
                        }
                        match da.obj_tag() {
                            0 => {
                                let sa = da.field(0);
                                let sb = db.field(0);
                                if !sa.same(sb) {
                                    let (bx, by) = (sa.bytes(), sb.bytes());
                                    if bx.len() != by.len() {
                                        return 0;
                                    }
                                    if !consume_n(&mut remaining, bx.len()) {
                                        return 2;
                                    }
                                    if bx != by {
                                        return 0;
                                    }
                                }
                            }
                            5 => {
                                if !charge_payload(da, &mut remaining) || !charge_payload(db, &mut remaining) {
                                    return 2;
                                }
                                if !data_value_eq(da, db) {
                                    return 0;
                                }
                            }
                            _ => {
                                if !data_value_eq(da, db) {
                                    return 0;
                                }
                            }
                        }
                    }
                    ia = ia.field(1);
                    ib = ib.field(1);
                }
                if ia.is_scalar() != ib.is_scalar() {
                    return 0;
                }
                continue;
            }
        };
        if a.same(b) {
            continue;
        }
        if expr_hash(a) != expr_hash(b) {
            return 0;
        }
        let ka = expr_kind(a);
        if ka != expr_kind(b) {
            return 0;
        }
        match ka {
            EXPR_BVAR => {
                if !nat_eq(a.field(0), b.field(0)) {
                    return 0;
                }
                continue;
            }
            EXPR_MVAR | EXPR_FVAR => {
                if !name_eq(a.field(0), b.field(0)) {
                    return 0;
                }
                continue;
            }
            EXPR_SORT => {
                if !level_eq(a.field(0), b.field(0)) {
                    return 0;
                }
                continue;
            }
            EXPR_LIT => {
                let la = a.field(0);
                let lb = b.field(0);
                if la.obj_tag() != lb.obj_tag() {
                    return 0;
                }
                if la.obj_tag() == 0 {
                    if !nat_eq(la.field(0), lb.field(0)) {
                        return 0;
                    }
                } else {
                    let sa = la.field(0);
                    let sb = lb.field(0);
                    if !sa.same(sb) {
                        let (bx, by) = (sa.bytes(), sb.bytes());
                        if bx.len() != by.len() {
                            return 0;
                        }
                        if !consume_n(&mut remaining, bx.len()) {
                            return 2;
                        }
                        if bx != by {
                            return 0;
                        }
                    }
                }
                continue;
            }
            _ => {}
        }
        if !root && a.is_shared() && b.is_shared() {
            let s = seen.get_or_insert_with(FxHashSet::default);
            if !s.insert((a.addr(), b.addr())) {
                continue;
            }
        }
        if !consume_n(&mut remaining, 1) {
            return 2;
        }
        match ka {
            EXPR_CONST => {
                if !name_eq(a.field(0), b.field(0)) || !levels_eq(a.field(1), b.field(1)) {
                    return 0;
                }
            }
            EXPR_MDATA => {
                todo.push(Work::MData(a.field(0), b.field(0)));
                todo.push(Work::Pair(a.field(1), b.field(1), false));
            }
            EXPR_PROJ => {
                todo.push(Work::Fields(a, b));
                todo.push(Work::Pair(a.field(2), b.field(2), false));
            }
            EXPR_APP => {
                push_spine(&mut todo, a.field(0), b.field(0));
                todo.push(Work::Pair(a.field(1), b.field(1), false));
            }
            EXPR_LAM | EXPR_FORALL => {
                if binders {
                    todo.push(Work::Fields(a, b));
                }
                todo.push(Work::Pair(a.field(2), b.field(2), false));
                todo.push(Work::Pair(a.field(1), b.field(1), false));
            }
            EXPR_LET => {
                todo.push(Work::Fields(a, b));
                todo.push(Work::Pair(a.field(3), b.field(3), false));
                todo.push(Work::Pair(a.field(2), b.field(2), false));
                todo.push(Work::Pair(a.field(1), b.field(1), false));
            }
            _ => unreachable!(),
        }
    }
    1
}

def_expr_c_abi! {
    lean_expr_eqv_budgeted(ra: b, rb: b, budget: usize) -> u8 => eq_budgeted(ra, rb, false, budget);
    lean_expr_equal_budgeted(ra: b, rb: b, budget: usize) -> u8 => eq_budgeted(ra, rb, true, budget);
}

// ============================================================================
// Expr.lt / Expr.quickLt
// ============================================================================

fn expr_lt_core(a: Ref<'_>, b: Ref<'_>, use_hash: bool) -> bool {
    if a.same(b) {
        return false;
    }
    let ka = expr_kind(a);
    let kb = expr_kind(b);
    if ka != kb {
        return ka < kb;
    }
    if use_hash {
        let ha = expr_hash(a);
        let hb = expr_hash(b);
        if ha != hb {
            return ha < hb;
        }
    }
    if expr_eqv(a, b) {
        return false;
    }
    match ka {
        EXPR_LIT => lit_lt(a.field(0), b.field(0)),
        EXPR_BVAR => nat_cmp(a.field(0), b.field(0)) == Ordering::Less,
        EXPR_MDATA => {
            if !expr_eqv(a.field(1), b.field(1)) {
                expr_lt_core(a.field(1), b.field(1), use_hash)
            } else {
                kvmap_lt(a.field(0), b.field(0))
            }
        }
        EXPR_PROJ => {
            if !expr_eqv(a.field(2), b.field(2)) {
                expr_lt_core(a.field(2), b.field(2), use_hash)
            } else if !name_eq(a.field(0), b.field(0)) {
                name_lt(a.field(0), b.field(0))
            } else {
                nat_cmp(a.field(1), b.field(1)) == Ordering::Less
            }
        }
        EXPR_CONST => {
            if !name_eq(a.field(0), b.field(0)) {
                name_lt(a.field(0), b.field(0))
            } else {
                levels_lt(a.field(1), b.field(1), use_hash)
            }
        }
        EXPR_APP => {
            if !expr_eqv(a.field(0), b.field(0)) {
                expr_lt_core(a.field(0), b.field(0), use_hash)
            } else {
                expr_lt_core(a.field(1), b.field(1), use_hash)
            }
        }
        EXPR_LAM | EXPR_FORALL => {
            if !expr_eqv(a.field(1), b.field(1)) {
                expr_lt_core(a.field(1), b.field(1), use_hash)
            } else {
                expr_lt_core(a.field(2), b.field(2), use_hash)
            }
        }
        EXPR_LET => {
            if expr_let_nondep(a) != expr_let_nondep(b) {
                expr_let_nondep(a) < expr_let_nondep(b)
            } else if !expr_eqv(a.field(1), b.field(1)) {
                expr_lt_core(a.field(1), b.field(1), use_hash)
            } else if !expr_eqv(a.field(2), b.field(2)) {
                expr_lt_core(a.field(2), b.field(2), use_hash)
            } else {
                expr_lt_core(a.field(3), b.field(3), use_hash)
            }
        }
        EXPR_SORT => level_lt(a.field(0), b.field(0), use_hash),
        EXPR_FVAR | EXPR_MVAR => name_lt(a.field(0), b.field(0)),
        _ => unreachable!(),
    }
}

def_expr_c_abi! {
    lean_expr_quick_lt(ra: b, rb: b) -> u8 => expr_lt_core(ra, rb, true) as u8;
    lean_expr_lt(ra: b, rb: b) -> u8 => expr_lt_core(ra, rb, false) as u8;
}

// ============================================================================
// Generic cached traversals (`for_each`, `replace_rec`)
// ============================================================================

fn for_each_offset(e: Ref<'_>, f: &mut impl FnMut(Ref<'_>, u32) -> bool) {
    struct State<F> {
        cache: FxHashSet<(usize, u32)>,
        f: F,
    }
    impl<F: FnMut(Ref<'_>, u32) -> bool> State<F> {
        fn apply(&mut self, e: Ref<'_>, offset: u32) {
            let k = expr_kind(e);
            if matches!(k, EXPR_CONST | EXPR_BVAR | EXPR_SORT) {
                (self.f)(e, offset);
                return;
            }
            if e.is_shared() && !self.cache.insert((e.addr(), offset)) {
                return;
            }
            if !(self.f)(e, offset) {
                return;
            }
            match k {
                EXPR_CONST | EXPR_BVAR | EXPR_SORT | EXPR_LIT | EXPR_MVAR | EXPR_FVAR => {}
                EXPR_MDATA => self.apply(e.field(1), offset),
                EXPR_PROJ => self.apply(e.field(2), offset),
                EXPR_APP => {
                    self.apply(e.field(0), offset);
                    self.apply(e.field(1), offset);
                }
                EXPR_LAM | EXPR_FORALL => {
                    self.apply(e.field(1), offset);
                    self.apply(e.field(2), offset + 1);
                }
                EXPR_LET => {
                    self.apply(e.field(1), offset);
                    self.apply(e.field(2), offset);
                    self.apply(e.field(3), offset + 1);
                }
                _ => unreachable!(),
            }
        }
    }
    let mut st = State { cache: FxHashSet::default(), f };
    st.apply(e, 0);
}

fn replace_rec(e: Ref<'_>, f: &mut impl FnMut(Ref<'_>, u32) -> Option<Obj>) -> Obj {
    struct State<F> {
        cache: FxHashMap<(usize, u32), Obj>,
        f: F,
    }
    impl<F: FnMut(Ref<'_>, u32) -> Option<Obj>> State<F> {
        fn apply(&mut self, e: Ref<'_>, offset: u32) -> Obj {
            let shared = e.is_shared();
            if shared {
                if let Some(hit) = self.cache.get(&(e.addr(), offset)) {
                    return hit.borrow().to_owned();
                }
            }
            let res = if let Some(r) = (self.f)(e, offset) {
                r
            } else {
                match expr_kind(e) {
                    EXPR_CONST | EXPR_SORT | EXPR_BVAR | EXPR_LIT | EXPR_MVAR | EXPR_FVAR => {
                        e.to_owned()
                    }
                    EXPR_MDATA => {
                        let new_e = self.apply(e.field(1), offset);
                        update_mdata(e, new_e)
                    }
                    EXPR_PROJ => {
                        let new_e = self.apply(e.field(2), offset);
                        update_proj(e, new_e)
                    }
                    EXPR_APP => {
                        let new_f = self.apply(e.field(0), offset);
                        let new_a = self.apply(e.field(1), offset);
                        update_app(e, new_f, new_a)
                    }
                    EXPR_LAM | EXPR_FORALL => {
                        let new_d = self.apply(e.field(1), offset);
                        let new_b = self.apply(e.field(2), offset + 1);
                        update_binding(e, new_d, new_b)
                    }
                    EXPR_LET => {
                        let new_t = self.apply(e.field(1), offset);
                        let new_v = self.apply(e.field(2), offset);
                        let new_b = self.apply(e.field(3), offset + 1);
                        update_let(e, new_t, new_v, new_b)
                    }
                    _ => unreachable!(),
                }
            };
            if shared {
                self.cache.insert((e.addr(), offset), res.borrow().to_owned());
            }
            res
        }
    }
    let mut st = State { cache: FxHashMap::default(), f };
    st.apply(e, 0)
}

// ============================================================================
// Loose bvar operations, instantiate, abstract, instantiateLevelParams
// ============================================================================

pub(crate) fn has_loose_bvar(e: Ref<'_>, i: u32) -> bool {
    if !expr_has_loose_bvars(e) {
        return false;
    }
    let mut found = false;
    for_each_offset(e, &mut |m, offset| {
        if found {
            return false;
        }
        let Some(ni) = i.checked_add(offset) else {
            return false;
        };
        if ni >= expr_loose_bvar_range(m) {
            return false;
        }
        if expr_kind(m) == EXPR_BVAR && nat_eq_u64(m.field(0), ni as u64) {
            found = true;
            return false;
        }
        true
    });
    found
}

def_expr_c_abi! {
    lean_expr_has_loose_bvar(re: b, ri: b) -> u8 => {
        if !ri.is_scalar() {
            return 0;
        }
        let idx = ri.unbox();
        if idx > u32::MAX as usize {
            return 0;
        }
        has_loose_bvar(re, idx as u32) as u8
    };
}

pub(crate) fn lift_loose_bvars(e: Ref<'_>, s: u32, d: u32) -> Obj {
    if d == 0 || s >= expr_loose_bvar_range(e) {
        return e.to_owned();
    }
    replace_rec(e, &mut |m, offset| {
        let Some(s1) = s.checked_add(offset) else {
            return Some(m.to_owned());
        };
        if s1 >= expr_loose_bvar_range(m) {
            return Some(m.to_owned());
        }
        if expr_kind(m) == EXPR_BVAR && nat_ge_u64(m.field(0), s1 as u64) {
            return Some(mk_bvar(nat_add_usize(m.field(0), d as usize)));
        }
        None
    })
}

pub(crate) fn lower_loose_bvars(e: Ref<'_>, s: u32, d: u32) -> Obj {
    if d == 0 || s >= expr_loose_bvar_range(e) {
        return e.to_owned();
    }
    replace_rec(e, &mut |m, offset| {
        let Some(s1) = s.checked_add(offset) else {
            return Some(m.to_owned());
        };
        if s1 >= expr_loose_bvar_range(m) {
            return Some(m.to_owned());
        }
        if expr_kind(m) == EXPR_BVAR && nat_ge_u64(m.field(0), s1 as u64) {
            return Some(mk_bvar(nat_sub_usize(m.field(0), d as usize)));
        }
        None
    })
}

def_expr_c_abi! {
    lean_expr_lift_loose_bvars(re: b, rs: b, rd: b) -> O => {
        if !rs.is_scalar() || !rd.is_scalar() {
            return re.to_owned().into_raw();
        }
        let sv = rs.unbox();
        let dv = rd.unbox();
        if sv > u32::MAX as usize || dv > u32::MAX as usize {
            return re.to_owned().into_raw();
        }
        lift_loose_bvars(re, sv as u32, dv as u32).into_raw()
    };
    lean_expr_lower_loose_bvars(re: b, rs: b, rd: b) -> O => {
        if !rs.is_scalar() || !rd.is_scalar() || rs.unbox() < rd.unbox() {
            return re.to_owned().into_raw();
        }
        let sv = rs.unbox();
        let dv = rd.unbox();
        if sv > u32::MAX as usize || dv > u32::MAX as usize {
            return re.to_owned().into_raw();
        }
        lower_loose_bvars(re, sv as u32, dv as u32).into_raw()
    };
}

pub(crate) fn instantiate_slice(a: Ref<'_>, subst: &[Ref<'_>], rev: bool) -> Obj {
    let n = subst.len();
    if !expr_has_loose_bvars(a) || n == 0 {
        return a.to_owned();
    }
    replace_rec(a, &mut |m, offset| {
        if offset >= expr_loose_bvar_range(m) {
            return Some(m.to_owned());
        }
        if expr_kind(m) == EXPR_BVAR {
            let vidx = m.field(0);
            if nat_ge_u64(vidx, offset as u64) {
                let h = (offset as usize).checked_add(n);
                let in_range = match h {
                    None => true,
                    Some(hi) => vidx.is_scalar() && vidx.unbox() < hi,
                };
                if in_range {
                    let rel = vidx.unbox() - (offset as usize);
                    let target = if rev { subst[n - rel - 1] } else { subst[rel] };
                    return Some(lift_loose_bvars(target, 0, offset));
                } else {
                    return Some(mk_bvar(nat_sub_usize(vidx, n)));
                }
            }
        }
        None
    })
}

pub(crate) fn instantiate_at(a: Ref<'_>, s: u32, subst: &[Ref<'_>]) -> Obj {
    let n = subst.len();
    if n == 0 || s >= expr_loose_bvar_range(a) {
        return a.to_owned();
    }
    replace_rec(a, &mut |m, offset| {
        let Some(s1) = s.checked_add(offset) else {
            return Some(m.to_owned());
        };
        if s1 >= expr_loose_bvar_range(m) {
            return Some(m.to_owned());
        }
        if expr_kind(m) == EXPR_BVAR {
            let vidx = m.field(0);
            if nat_ge_u64(vidx, s1 as u64) {
                let h = (s1 as usize).checked_add(n);
                let in_range = match h {
                    None => true,
                    Some(hi) => vidx.is_scalar() && vidx.unbox() < hi,
                };
                if in_range {
                    let rel = vidx.unbox() - (s1 as usize);
                    return Some(lift_loose_bvars(subst[rel], 0, offset));
                } else {
                    return Some(mk_bvar(nat_sub_usize(vidx, n)));
                }
            }
        }
        None
    })
}

fn array_range_refs<'a>(arr: Ref<'a>, b: usize, e: usize) -> SmallVec<[Ref<'a>; 16]> {
    let mut v = SmallVec::with_capacity(e - b);
    for i in b..e {
        v.push(arr.array_get(i));
    }
    v
}

def_expr_c_abi! {
    lean_expr_instantiate1(ra: b, re: b) -> O => instantiate_slice(ra, &[re], false).into_raw();
    lean_expr_instantiate(ra: b, rs: b) -> O => {
        let elems = array_range_refs(rs, 0, rs.array_size());
        instantiate_slice(ra, &elems, false).into_raw()
    };
    lean_expr_instantiate_range(ra: b, rb: b, re: b, rs: b) -> O => {
        if !rb.is_scalar() || !re.is_scalar() {
            internal_panic(c"invalid range for Expr.instantiateRange");
        }
        let b = rb.unbox();
        let e = re.unbox();
        if b > e || e > rs.array_size() {
            internal_panic(c"invalid range for Expr.instantiateRange");
        }
        let elems = array_range_refs(rs, b, e);
        instantiate_slice(ra, &elems, false).into_raw()
    };
    lean_expr_instantiate_rev(ra: b, rs: b) -> O => {
        let elems = array_range_refs(rs, 0, rs.array_size());
        instantiate_slice(ra, &elems, true).into_raw()
    };
    lean_expr_instantiate_rev_range(ra: b, rb: b, re: b, rs: b) -> O => {
        if !rb.is_scalar() || !re.is_scalar() {
            internal_panic(c"invalid range for Expr.instantiateRevRange");
        }
        let b = rb.unbox();
        let e = re.unbox();
        if b > e || e > rs.array_size() {
            internal_panic(c"invalid range for Expr.instantiateRevRange");
        }
        let elems = array_range_refs(rs, b, e);
        instantiate_slice(ra, &elems, true).into_raw()
    };
}

fn abstract_core(e: Ref<'_>, n: usize, subst: Ref<'_>) -> Obj {
    if (!expr_has_fvar(e) && !expr_has_mvar(e)) || n == 0 {
        return e.to_owned();
    }
    replace_rec(e, &mut |m, offset| {
        if !expr_has_fvar(m) && !expr_has_mvar(m) {
            return Some(m.to_owned());
        }
        let k = expr_kind(m);
        if k == EXPR_FVAR || k == EXPR_MVAR {
            let mname = m.field(0);
            let mut i = n;
            while i > 0 {
                i -= 1;
                let v = subst.array_get(i);
                if expr_kind(v) == k && name_eq(v.field(0), mname) {
                    return Some(mk_bvar(nat_obj((offset as usize) + n - i - 1)));
                }
            }
        }
        None
    })
}

def_expr_c_abi! {
    lean_expr_abstract_range(re: b, rn: b, rs: b) -> O => {
        let sz = rs.array_size();
        let count = if rn.is_scalar() { rn.unbox().min(sz) } else { sz };
        abstract_core(re, count, rs).into_raw()
    };
    lean_expr_abstract(re: b, rs: b) -> O => abstract_core(re, rs.array_size(), rs).into_raw();
}

pub(crate) fn map_list_reuse(ls: Ref<'_>, f: &mut impl FnMut(Ref<'_>) -> Obj) -> Obj {
    let mut items: SmallVec<[Ref<'_>; 8]> = SmallVec::new();
    let mut cur = ls;
    while !cur.is_scalar() {
        items.push(cur);
        cur = cur.field(1);
    }
    let mut mapped: SmallVec<[Obj; 8]> = SmallVec::with_capacity(items.len());
    let mut changed = false;
    for node in &items {
        let h = node.field(0);
        let nh = f(h);
        if !h.same(nh.borrow()) {
            changed = true;
        }
        mapped.push(nh);
    }
    if !changed {
        return ls.to_owned();
    }
    let mut acc = Obj::scalar(0);
    for nh in mapped.into_iter().rev() {
        acc = Obj::ctor(1, [nh, acc], 0);
    }
    acc
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_instantiate_level_params(e: O, param_names: O, lvls: O) -> O {
    let re = unsafe { Ref::from_word(e as u64) };
    let rps = unsafe { Ref::from_word(param_names as u64) };
    let rls = unsafe { Ref::from_word(lvls as u64) };
    if !expr_has_level_param(re) {
        return re.to_owned().into_raw();
    }
    replace_rec(re, &mut |m, _off| {
        if !expr_has_level_param(m) {
            return Some(m.to_owned());
        }
        match expr_kind(m) {
            EXPR_CONST => {
                let new_ls = map_list_reuse(m.field(1), &mut |u| {
                    if !level_has_param(u) {
                        u.to_owned()
                    } else {
                        unsafe {
                            Obj::from_word(lean_level_instantiate_params(
                                u.to_owned().into_raw(),
                                rps.to_owned().into_raw(),
                                rls.to_owned().into_raw(),
                            ) as u64)
                        }
                    }
                });
                Some(update_const(m, new_ls))
            }
            EXPR_SORT => {
                let u = m.field(0);
                let new_u = if !level_has_param(u) {
                    u.to_owned()
                } else {
                    unsafe {
                        Obj::from_word(lean_level_instantiate_params(
                            u.to_owned().into_raw(),
                            rps.to_owned().into_raw(),
                            rls.to_owned().into_raw(),
                        ) as u64)
                    }
                };
                Some(update_sort(m, new_u))
            }
            _ => None,
        }
    })
    .into_raw()
}

// ============================================================================
// Expr.findImpl? / Expr.findExtImpl? / Expr.replaceImpl
// ============================================================================

fn for_each_expr<const PARTIAL_APPS: bool>(e: Ref<'_>, f: &mut impl FnMut(Ref<'_>) -> bool) {
    struct State<const PARTIAL_APPS: bool, F> {
        cache: FxHashSet<usize>,
        f: F,
    }
    impl<const PARTIAL_APPS: bool, F: FnMut(Ref<'_>) -> bool> State<PARTIAL_APPS, F> {
        fn apply_fn(&mut self, e: Ref<'_>) {
            if expr_kind(e) == EXPR_APP {
                self.apply_fn(e.field(0));
                self.apply(e.field(1));
            } else {
                self.apply(e);
            }
        }
        fn apply(&mut self, e: Ref<'_>) {
            let k = expr_kind(e);
            if matches!(k, EXPR_CONST | EXPR_BVAR | EXPR_SORT) {
                (self.f)(e);
                return;
            }
            if e.is_shared() && !self.cache.insert(e.addr()) {
                return;
            }
            if !(self.f)(e) {
                return;
            }
            match k {
                EXPR_CONST | EXPR_BVAR | EXPR_SORT | EXPR_LIT | EXPR_MVAR | EXPR_FVAR => {}
                EXPR_MDATA => self.apply(e.field(1)),
                EXPR_PROJ => self.apply(e.field(2)),
                EXPR_APP => {
                    if PARTIAL_APPS {
                        self.apply(e.field(0));
                    } else {
                        self.apply_fn(e.field(0));
                    }
                    self.apply(e.field(1));
                }
                EXPR_LAM | EXPR_FORALL => {
                    self.apply(e.field(1));
                    self.apply(e.field(2));
                }
                EXPR_LET => {
                    self.apply(e.field(1));
                    self.apply(e.field(2));
                    self.apply(e.field(3));
                }
                _ => unreachable!(),
            }
        }
    }
    let mut st = State::<PARTIAL_APPS, _> { cache: FxHashSet::default(), f };
    st.apply(e);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_find_expr(p: O, e: O) -> O {
    let rp = unsafe { Ref::from_word(p as u64) };
    let re = unsafe { Ref::from_word(e as u64) };
    let mut found: Option<Obj> = None;
    for_each_expr::<true>(re, &mut |sub| {
        if found.is_some() {
            return false;
        }
        let r = unsafe { lean_apply_1(rp.to_owned().into_raw(), sub.to_owned().into_raw()) };
        if (r as usize) >> 1 != 0 {
            found = Some(sub.to_owned());
            return false;
        }
        true
    });
    match found {
        Some(obj) => Obj::ctor(1, [obj], 0).into_raw(),
        None => bx(0),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_find_ext_expr(p: O, e: O) -> O {
    let rp = unsafe { Ref::from_word(p as u64) };
    let re = unsafe { Ref::from_word(e as u64) };
    let mut found: Option<Obj> = None;
    for_each_expr::<false>(re, &mut |sub| {
        if found.is_some() {
            return false;
        }
        let r = unsafe { lean_apply_1(rp.to_owned().into_raw(), sub.to_owned().into_raw()) };
        match (r as usize) >> 1 {
            0 => {
                found = Some(sub.to_owned());
                false
            }
            1 => true,
            _ => false,
        }
    });
    match found {
        Some(obj) => Obj::ctor(1, [obj], 0).into_raw(),
        None => bx(0),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_replace_expr(f: O, e: O) -> O {
    let rf = unsafe { Ref::from_word(f as u64) };
    let re = unsafe { Ref::from_word(e as u64) };
    struct ReplaceFn<'a> {
        cache: FxHashMap<usize, Obj>,
        f: Ref<'a>,
    }
    impl<'a> ReplaceFn<'a> {
        fn apply(&mut self, e: Ref<'a>) -> Obj {
            let shared = e.is_shared();
            if shared {
                if let Some(hit) = self.cache.get(&(e.addr())) {
                    return hit.borrow().to_owned();
                }
            }
            let r_obj = unsafe {
                Obj::from_word(lean_apply_1(self.f.to_owned().into_raw(), e.to_owned().into_raw()) as u64)
            };
            let res = if !r_obj.borrow().is_scalar() {
                r_obj.borrow().field(0).to_owned()
            } else {
                drop(r_obj);
                match expr_kind(e) {
                    EXPR_CONST | EXPR_SORT | EXPR_BVAR | EXPR_LIT | EXPR_MVAR | EXPR_FVAR => {
                        e.to_owned()
                    }
                    EXPR_MDATA => {
                        let new_e = self.apply(e.field(1));
                        update_mdata(e, new_e)
                    }
                    EXPR_PROJ => {
                        let new_e = self.apply(e.field(2));
                        update_proj(e, new_e)
                    }
                    EXPR_APP => {
                        let new_f = self.apply(e.field(0));
                        let new_a = self.apply(e.field(1));
                        update_app(e, new_f, new_a)
                    }
                    EXPR_LAM | EXPR_FORALL => {
                        let new_d = self.apply(e.field(1));
                        let new_b = self.apply(e.field(2));
                        update_binding(e, new_d, new_b)
                    }
                    EXPR_LET => {
                        let new_t = self.apply(e.field(1));
                        let new_v = self.apply(e.field(2));
                        let new_b = self.apply(e.field(3));
                        update_let(e, new_t, new_v, new_b)
                    }
                    _ => unreachable!(),
                }
            };
            if shared {
                self.cache.insert(e.addr(), res.borrow().to_owned());
            }
            res
        }
    }
    let mut state = ReplaceFn { cache: FxHashMap::default(), f: rf };
    state.apply(re).into_raw()
}

// ============================================================================
// Expr.dbgToString (`src/library/print.cpp` exact port)
// ============================================================================

fn format_nat(n: Ref<'_>) -> String {
    if n.is_scalar() {
        n.unbox().to_string()
    } else {
        n.big_number().map_or_else(|| "0".to_owned(), |bi| bi.to_string())
    }
}

pub(crate) fn format_name(n: Ref<'_>) -> String {
    if n.is_scalar() {
        return "[anonymous]".to_owned();
    }
    let limbs = name_limbs(n);
    let mut out = String::new();
    for (i, limb) in limbs.iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        if limb.obj_tag() == 1 {
            let s = limb.field(1).str();
            if s.is_empty() {
                out.push_str("«»");
            } else {
                out.push_str(s);
            }
        } else {
            out.push_str(&format_nat(limb.field(1)));
        }
    }
    out
}

fn level_is_explicit(mut l: Ref<'_>) -> bool {
    loop {
        match level_kind(l) {
            LVL_ZERO => return true,
            LVL_SUCC => l = l.field(0),
            _ => return false,
        }
    }
}

fn format_level(out: &mut String, mut l: Ref<'_>) {
    fn print_child(out: &mut String, l: Ref<'_>) {
        if level_is_explicit(l) || matches!(level_kind(l), LVL_PARAM | LVL_MVAR) {
            format_level(out, l);
        } else {
            out.push('(');
            format_level(out, l);
            out.push(')');
        }
    }
    if level_is_explicit(l) {
        out.push_str(&level_depth(l).to_string());
        return;
    }
    match level_kind(l) {
        LVL_PARAM => out.push_str(&format_name(l.field(0))),
        LVL_MVAR => {
            out.push('?');
            out.push_str(&format_name(l.field(0)));
        }
        LVL_SUCC => {
            out.push_str("succ ");
            print_child(out, l.field(0));
        }
        k @ (LVL_MAX | LVL_IMAX) => {
            out.push_str(if k == LVL_MAX { "max " } else { "imax " });
            print_child(out, l.field(0));
            while level_kind(l.field(1)) == k {
                l = l.field(1);
                out.push(' ');
                print_child(out, l.field(0));
            }
            out.push(' ');
            print_child(out, l.field(1));
        }
        _ => {}
    }
}

fn name_root(mut n: Ref<'_>) -> Ref<'_> {
    if n.is_scalar() {
        return n;
    }
    while !n.field(0).is_scalar() {
        n = n.field(0);
    }
    n
}

fn is_used_name(t: Ref<'_>, n: Ref<'_>) -> bool {
    let mut found = false;
    for_each_offset(t, &mut |e, _| {
        if found {
            return false;
        }
        let k = expr_kind(e);
        if (k == EXPR_CONST && name_eq(name_root(e.field(0)), n))
            || (k == EXPR_FVAR && name_eq(e.field(0), n))
        {
            found = true;
            return false;
        }
        true
    });
    found
}

fn mk_name_str(prefix: Obj, s: &str) -> Obj {
    unsafe { Obj::from_word(lean_name_mk_string(prefix.into_raw(), Obj::string(s).into_raw()) as u64) }
}

fn mk_name_num(prefix: Obj, n: Obj) -> Obj {
    unsafe { Obj::from_word(lean_name_mk_numeral(prefix.into_raw(), n.into_raw()) as u64) }
}

fn name_append_after(n: Ref<'_>, suffix: u32) -> Obj {
    if n.is_scalar() {
        mk_name_str(Obj::scalar(0), &format!("_{suffix}"))
    } else if n.obj_tag() == 1 {
        let mut s = n.field(1).str().to_owned();
        s.push_str(&suffix.to_string());
        mk_name_str(n.field(0).to_owned(), &s)
    } else {
        mk_name_str(n.to_owned(), &format!("_{suffix}"))
    }
}

fn pick_unused_name(t: Ref<'_>, s: Ref<'_>) -> Obj {
    let mut r = s.to_owned();
    let mut i = 1u32;
    while is_used_name(t, r.borrow()) {
        r = name_append_after(s, i);
        i += 1;
    }
    r
}

fn cleanup_name(n: Ref<'_>) -> Obj {
    if !n.is_scalar() && name_root(n).obj_tag() == 2 {
        mk_name_str(Obj::scalar(0), "x")
    } else {
        n.to_owned()
    }
}

fn fix_name(n: Ref<'_>) -> Obj {
    if n.is_scalar() {
        return n.to_owned();
    }
    let pre = n.field(0);
    if pre.is_scalar() {
        if n.obj_tag() == 2 {
            mk_name_str(Obj::scalar(0), "M")
        } else {
            n.to_owned()
        }
    } else {
        let p = fix_name(pre);
        if p.borrow().same(pre) {
            n.to_owned()
        } else if n.obj_tag() == 2 {
            mk_name_num(p, n.field(1).to_owned())
        } else {
            mk_name_str(p, n.field(1).str())
        }
    }
}

fn escaped(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            _ => out.push(c),
        }
    }
    out
}

fn is_expr_atomic(a: Ref<'_>) -> bool {
    match expr_kind(a) {
        EXPR_CONST | EXPR_SORT | EXPR_BVAR | EXPR_LIT | EXPR_MVAR | EXPR_FVAR => true,
        EXPR_PROJ => is_expr_atomic(a.field(2)),
        _ => false,
    }
}

fn is_arrow(t: Ref<'_>) -> bool {
    if expr_kind(t) != EXPR_FORALL {
        return false;
    }
    if expr_has_loose_bvars(t) {
        !has_loose_bvar(t.field(2), 0)
    } else {
        !expr_has_loose_bvars(t.field(2))
    }
}

fn is_default_arrow(t: Ref<'_>) -> bool {
    is_arrow(t) && expr_binder_info(t) == 0
}

fn dbg_print_expr(out: &mut String, a: Ref<'_>) {
    fn print_child(out: &mut String, a: Ref<'_>) {
        if is_expr_atomic(a) {
            dbg_print_expr(out, a);
        } else {
            out.push('(');
            dbg_print_expr(out, a);
            out.push(')');
        }
    }
    match expr_kind(a) {
        EXPR_MVAR => {
            let fixed = fix_name(a.field(0));
            out.push('?');
            out.push_str(&format_name(fixed.borrow()));
        }
        EXPR_FVAR => out.push_str(&format_name(a.field(0))),
        EXPR_MDATA => {
            out.push_str("[mdata ");
            let mut k = a.field(0);
            while !k.is_scalar() {
                let p = k.field(0);
                out.push_str(&format_name(p.field(0)));
                out.push(':');
                let v = p.field(1);
                match v.obj_tag() {
                    0 => out.push_str(&escaped(v.field(0).str())),
                    1 => out.push_str(if v.scalar_field::<u8>(0, 0) != 0 { "1" } else { "0" }),
                    2 => out.push_str(&format_name(v.field(0))),
                    3 => out.push_str(&format_nat(v.field(0))),
                    _ => {}
                }
                out.push(' ');
                k = k.field(1);
            }
            dbg_print_expr(out, a.field(1));
            out.push(']');
        }
        EXPR_PROJ => {
            print_child(out, a.field(2));
            out.push('.');
            let idx = nat_add_usize(a.field(1), 1);
            out.push_str(&format_nat(idx.borrow()));
        }
        EXPR_BVAR => {
            out.push('#');
            out.push_str(&format_nat(a.field(0)));
        }
        EXPR_CONST => {
            out.push_str(&format_name(a.field(0)));
            let mut ls = a.field(1);
            if !ls.is_scalar() {
                out.push_str(".{");
                let mut first = true;
                while !ls.is_scalar() {
                    if !first {
                        out.push_str(", ");
                    }
                    first = false;
                    format_level(out, ls.field(0));
                    ls = ls.field(1);
                }
                out.push('}');
            }
        }
        EXPR_APP => {
            let f = a.field(0);
            if expr_kind(f) == EXPR_APP {
                dbg_print_expr(out, f);
            } else {
                print_child(out, f);
            }
            out.push(' ');
            print_child(out, a.field(1));
        }
        EXPR_LET => {
            out.push_str(if expr_let_nondep(a) != 0 { "have " } else { "let " });
            let n = cleanup_name(a.field(0));
            let n = pick_unused_name(a.field(3), n.borrow());
            let c = mk_fvar(n);
            let body = instantiate_slice(a.field(3), &[c.borrow()], false);
            dbg_print_expr(out, c.borrow());
            out.push_str(" : ");
            dbg_print_expr(out, a.field(1));
            out.push_str(" := ");
            dbg_print_expr(out, a.field(2));
            out.push_str("; ");
            dbg_print_expr(out, body.borrow());
        }
        k @ (EXPR_LAM | EXPR_FORALL) => {
            if k == EXPR_FORALL && is_default_arrow(a) {
                print_child(out, a.field(1));
                out.push_str(" -> ");
                let body = lower_loose_bvars(a.field(2), 1, 1);
                if is_expr_atomic(body.borrow()) || is_default_arrow(body.borrow()) {
                    dbg_print_expr(out, body.borrow());
                } else {
                    print_child(out, body.borrow());
                }
                return;
            }
            out.push_str(if k == EXPR_LAM { "fun" } else { "forall" });
            let mut cur = a.to_owned();
            while expr_kind(cur.borrow()) == k && !is_default_arrow(cur.borrow()) {
                out.push(' ');
                let r = cur.borrow();
                let n = cleanup_name(r.field(0));
                let n = pick_unused_name(r.field(2), n.borrow());
                let c = mk_fvar(n);
                let bi = expr_binder_info(r);
                let (open, close) = match bi {
                    1 => ("{", "}"),
                    2 => ("{{", "}}"),
                    3 => ("[", "]"),
                    _ => ("(", ")"),
                };
                out.push_str(open);
                dbg_print_expr(out, c.borrow());
                out.push_str(" : ");
                dbg_print_expr(out, r.field(1));
                out.push_str(close);
                cur = instantiate_slice(r.field(2), &[c.borrow()], false);
            }
            out.push_str(if k == EXPR_LAM { " => " } else { ", " });
            dbg_print_expr(out, cur.borrow());
        }
        EXPR_SORT => {
            let u = a.field(0);
            if level_kind(u) == LVL_ZERO {
                out.push_str("Prop");
            } else if level_kind(u) == LVL_SUCC && level_kind(u.field(0)) == LVL_ZERO {
                out.push_str("Type");
            } else if level_kind(u) == LVL_SUCC {
                out.push_str("Type.{");
                format_level(out, u.field(0));
                out.push('}');
            } else {
                out.push_str("Sort.{");
                format_level(out, u);
                out.push('}');
            }
        }
        EXPR_LIT => {
            let l = a.field(0);
            if l.obj_tag() == 0 {
                out.push_str(&format_nat(l.field(0)));
            } else {
                out.push('"');
                out.push_str(&escaped(l.field(0).str()));
                out.push('"');
            }
        }
        _ => unreachable!(),
    }
}

def_expr_c_abi! {
    lean_expr_dbg_to_string(re: b) -> O => {
        let mut out = String::new();
        dbg_print_expr(&mut out, re);
        Obj::string(&out).into_raw()
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_raw_bvar(idx: usize) -> Obj {
        // Expr.bvar = tag 0, 1 obj field (`Nat`), 8 scalar bytes (`data: u64` = hash/flags).
        let mut o = Obj::ctor(EXPR_BVAR, [Obj::scalar(idx)], 8);
        let data = ((idx as u64) + 1) | ((idx as u64 + 1) << 44);
        o.set_scalar_field::<u64>(1, 0, data);
        o
    }

    fn mk_raw_app(f: Obj, a: Obj) -> Obj {
        let f_data = expr_data(f.borrow());
        let a_data = expr_data(a.borrow());
        let mut o = Obj::ctor(EXPR_APP, [f, a], 8);
        o.set_scalar_field::<u64>(2, 0, expr_app_data(f_data, a_data));
        o
    }

    #[test]
    fn expr_eqv_charges_stock_heartbeat_steps_on_drop() {
        // Build two distinct structural copies of a small application tree (`((#0 #1) (#2 #3))`).
        let mk_tree = || {
            let l = mk_raw_app(mk_raw_bvar(0), mk_raw_bvar(1));
            let r = mk_raw_app(mk_raw_bvar(2), mk_raw_bvar(3));
            mk_raw_app(l, r)
        };
        let t1 = mk_tree();
        let t2 = mk_tree();
        // Matching stock `src/kernel/expr_eq_fn.cpp:65-118`: `apply` returns early on leaf `BVar`s
        // before `m_counter++`, and walks the left `App` spine inline without recursing, so
        // `((#0 #1) (#2 #3))` increments `counter` twice: once for the root `App` and once for the
        // right argument `(#2 #3)`.
        let before = lean_rt::obj::heartbeats();
        assert!(expr_eqv(t1.borrow(), t2.borrow()));
        let after = lean_rt::obj::heartbeats();
        assert_eq!(after - before, 2);
    }
}
