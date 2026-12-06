//! The generated native code's data layout and calling convention.

use crate::name::{mk_cached_name_num, mk_cached_name_str};
use crate::obj::{O, Obj, Ref, bx};

/// The bit in a slot's function word (fid + 1) that identifies a runtime or host primitive.
/// Native code calls that primitive through `call` at the call site, without the slot's stub.
pub const PRIM_BIT: u64 = 1 << 63;

/// Whether this runtime checks reference counts (`rc-check`): native code for it is compiled checked as well
/// (`lean-native`), its libraries kept apart from the others by the compiler's hash.
pub const CHECKED: bool = cfg!(feature = "rc-check");

/// Whether this runtime checks its free lists (`heap-check`): native code for it checks each cell it takes from one
/// (`NativeCtx::pop_check`), its libraries kept apart from the others by the compiler's hash.
pub const HEAP_CHECK: bool = cfg!(feature = "heap-check");

/// The version of the descriptor layout and of the native calling convention; a library of another is refused.
pub const VERSION: u64 = 15;

/// The symbol of a library's index of module descriptors.
pub const INDEX_SYMBOL: &str = "leap_native_index";

/// The words of a slot in a module's table: the code a call runs (the callee's native code, or the slot's stub), the
/// callee's function id plus one (0 while unresolved; [`PRIM_BIT`] set for a primitive), a cached constant and whether
/// it is cached or, for a call, whether its stub ran.
pub const SLOT_WORDS: usize = 4;

/// An external object's header `other` byte when it carries what the host knows of it as a constructor value
/// (`crate::obj::alloc_external_fields`): its tag plus one at byte `layout::EXTERNAL_TAG` and up to `EXTERNAL_FIELD_COUNT`
/// of its fields from byte `layout::EXTERNAL_FIELDS`, each borrowed from the host, 0 where it knows none. Native code
/// reads them without calling the host.
pub const EXTERNAL_FIELDS: u8 = 2;
pub const EXTERNAL_FIELD_COUNT: usize = 4;

/// What native code is passed: the field offsets are part of the calling convention (`lean-native` emits them).
#[repr(C)]
pub struct NativeCtx {
    /// Nonzero after a trap, until the interpreter's entry takes it.
    pub trapped: u64,
    /// The `Rt<H>` running.
    pub rt: *mut (),
    /// By module index, the module's table.
    pub tables: *mut *mut u64,
    /// `call(ctx, fid, args, n)`: [`crate::interp::Rt::call`].
    pub call: unsafe extern "C" fn(*mut NativeCtx, u64, *const u64, u64) -> u64,
    /// `apply(ctx, closure, args, n)`: [`crate::interp::Rt::apply`], the closure and arguments owned.
    pub apply: unsafe extern "C" fn(*mut NativeCtx, Obj, *const Obj, u64) -> u64,
    /// `constant(ctx, slot, name)`: the value of the nullary function of the slot (whose callee is `name`), cached there
    /// once it is the declaration's constant value.
    pub constant: unsafe extern "C" fn(*mut NativeCtx, *mut u64, *const u8) -> u64,
    /// `pap(ctx, slot, name, args, n)`: a closure of the slot's function with the `n` owned arguments.
    pub pap: unsafe extern "C" fn(*mut NativeCtx, *mut u64, *const u8, *const Obj, u64) -> u64,
    /// `alloc_ctor(tag, objects, scalar bytes)`: a new constructor object, owned.
    pub alloc_ctor: unsafe extern "C" fn(u64, u64, u64) -> Obj,
    /// `free(o)`: releases the owned `o` (native code calls it when the count is 1, checked code for every `dec`).
    pub free: unsafe extern "C" fn(Obj),
    /// `del`: the cell alone, whose fields native code took over, so no value.
    pub free_cell: unsafe extern "C" fn(u64),
    /// `ext_tag(ctx, o)`, `ext_proj(ctx, o, i)`, `ext_sproj(ctx, o, n, off)`: the host's meaning of the borrowed external
    /// object `o`; `ext_proj`'s result is borrowed from `o`.
    pub ext_tag: unsafe extern "C" fn(*mut NativeCtx, Ref<'_>) -> u64,
    pub ext_proj: unsafe extern "C" fn(*mut NativeCtx, Ref<'_>, u64) -> u64,
    pub ext_sproj: unsafe extern "C" fn(*mut NativeCtx, Ref<'_>, u64, u64) -> u64,
    /// `trap(ctx, message, length)`.
    pub trap: unsafe extern "C" fn(*mut NativeCtx, *const u8, u64),
    /// `first(ctx, slot, name)`: the stub of a slot runs for the first time: resolve the slot, record its callee among
    /// the externs reached, and give its function id.
    pub first: unsafe extern "C" fn(*mut NativeCtx, *mut u64, *const u8) -> u64,
    /// The runtime's name and expression helpers of the host forms (`Bi::for_host`): `name_node(parent, component,
    /// kind)`, `name_cmp(a, b)` (`Name.quickCmp` as 0, 1, 2), `app_data(f, a)` (`Expr.mkAppData`).
    pub name_node: unsafe extern "C" fn(Obj, Obj, u64) -> Obj,
    pub name_cmp: unsafe extern "C" fn(Ref<'_>, Ref<'_>) -> u64,
    pub app_data: unsafe extern "C" fn(u64, u64) -> u64,
    /// The runtime thread's small-object free lists and heartbeat count (`obj::small_lists`), which native code pops
    /// and counts as `alloc_ctor` does, calling it when a list is empty.
    pub heads: *mut *mut u8,
    pub beats: *mut u64,
    /// `expr_app(ctx, f, a)`: `Expr.app._override` on owned arguments ([`crate::interp::Rt::expr_app`]), for those of the host.
    pub expr_app: unsafe extern "C" fn(*mut NativeCtx, Obj, Obj) -> u64,
    /// `live(o)`: the runtime's `check_live`, which [`CHECKED`] code calls before it changes an object's count or
    /// reads or writes the object.
    pub live: unsafe extern "C" fn(Ref<'_>),
    /// `name_eq(a, b)`: `Name.beq` of two names of the same cached hash, which the code of the form compares inline
    /// otherwise.
    pub name_eq: unsafe extern "C" fn(Ref<'_>, Ref<'_>) -> u64,
    /// `pop_check(cell, class)`: under [`HEAP_CHECK`], that the cell of `8 * class` bytes native code takes from its
    /// free list holds what freeing it left (`obj::heap_check`).
    pub pop_check: unsafe extern "C" fn(u64, u64),
    /// The host's current cell context (`Host::cell_context`), set for each entry into native code: a cell of that
    /// context takes a value as it is (`ST.Prim.Ref.put`'s inline form), any other converts it.
    pub cell_context: *const usize,
}

/// A function's native code: the entry native code calls (`tailcc`, the context then the arguments as words) and the
/// adapter of its arity the interpreter calls it through (the context, that entry and a pointer to the argument words).
#[derive(Clone, Copy)]
pub struct NativeFn {
    pub direct: *const (),
    pub adapter: Adapter,
}

pub type Adapter = unsafe extern "C" fn(*mut NativeCtx, *const (), *const u64) -> u64;

/// A library's index of module descriptors.
#[repr(C)]
pub struct Index {
    pub version: u64,
    pub n: u64,
    pub modules: *const *const Desc,
}

/// A module's native code. Its arrays refer to code and data by self-relative offsets ([`rel`]), so that loading the
/// library relocates nothing in them.
#[repr(C)]
pub struct Desc {
    /// The module's index in the process, which its code reads (written by the first loader).
    pub index: *mut u64,
    /// The module's name ([`encode_name`]) and the hash of its IR image ([`super::image_hash`]), whose objects its
    /// literals are; zero for a module compiled from its declarations, whose library is chosen by the LLVM IR they
    /// compile to.
    pub name: *const u8,
    pub image_hash: *const [u8; 32],
    pub nfuns: u64,
    pub funs: *const FunDesc,
    pub nslots: u64,
    /// Each slot's stub (none for a slot only applied partially or read as a constant).
    pub slot_stubs: *const i64,
    pub nlits: u64,
    pub lits: *const LitDesc,
    /// The functions whose common case the code runs inline on objects: they must take their arguments as the rule
    /// says.
    pub nprims: u64,
    pub prims: *const PrimDesc,
    /// In a profiling build, a byte per function that its code sets when it runs; null otherwise.
    pub hits: *const u8,
}

#[repr(C)]
pub struct FunDesc {
    /// The function's IR declaration: its offset in the module's IR image (a module compiled from an image).
    pub decl: u32,
    pub nparams: u32,
    /// The function's code and its arity's adapter ([`NativeFn`]), self-relative ([`rel32`]).
    pub direct: i32,
    pub adapter: i32,
    /// The function's name ([`encode_name`], self-relative) in a module compiled from its declarations, which it is
    /// installed by; 0 in a module compiled from an image.
    pub name: i32,
}

/// The address a self-relative offset at `p` refers to (null for offset 0).
pub unsafe fn rel(p: *const i64) -> *const u8 {
    unsafe { if *p == 0 { std::ptr::null() } else { (p as *const u8).offset(*p as isize) } }
}

/// [`rel`] of a 32-bit offset.
pub unsafe fn rel32(p: *const i32) -> *const u8 {
    unsafe { if *p == 0 { std::ptr::null() } else { (p as *const u8).offset(*p as isize) } }
}

/// A function native code runs inline in its common case, and how it must take its arguments: by argument, `b`
/// borrowed, `o` owned, `-` either (NUL-terminated), `B` for every object argument borrowed, or `H:` and a host form
/// (`Bi::for_host`) the interpreter must run for it too.
#[repr(C)]
pub struct PrimDesc {
    pub name: i64,
    pub rule: i64,
}

/// A literal: the object at offset `len` of the module's IR image (kind 2), or one made from `bytes`: a string (kind 0,
/// UTF-8) or a natural number (kind 1, decimal digits).
#[repr(C)]
pub struct LitDesc {
    pub kind: u64,
    pub bytes: i64,
    pub len: u64,
}

/// A name as bytes: the number of components, then each from the root, as LEB128 numbers: a string's length times two
/// plus one and its UTF-8 text, or 0 and the number.
pub fn encode_name(n: Ref<'_, crate::views::Name>) -> Vec<u8> {
    encode_components(crate::name::name_components(n))
}

/// [`encode_name`] of a raw name.
pub fn encode_raw_name(n: O) -> Vec<u8> {
    // SAFETY: the caller lends a name.
    encode_components(unsafe { crate::name::components(n) })
}

fn encode_components(cs: Vec<crate::name::Comp<'_>>) -> Vec<u8> {
    let mut v = Vec::new();
    put_uleb(&mut v, cs.len() as u64);
    for c in cs {
        match c {
            crate::name::Comp::Str(s) => {
                put_uleb(&mut v, 2 * s.len() as u64 + 1);
                v.extend(s.as_bytes());
            }
            crate::name::Comp::Num(k) => {
                v.push(0);
                put_uleb(&mut v, k);
            }
        }
    }
    v
}

fn put_uleb(v: &mut Vec<u8>, mut x: u64) {
    loop {
        let b = (x & 0x7f) as u8;
        x >>= 7;
        if x == 0 { v.push(b); return; }
        v.push(b | 0x80);
    }
}

unsafe fn get_uleb(p: &mut *const u8) -> u64 {
    let (mut x, mut shift) = (0u64, 0);
    loop {
        let b = unsafe { **p };
        *p = unsafe { p.add(1) };
        x |= ((b & 0x7f) as u64) << shift;
        if b & 0x80 == 0 { return x; }
        shift += 7;
    }
}

/// The components of [`encode_name`]'s bytes at `p`, from the root, and the bytes' end.
pub unsafe fn encoded_components<'a>(mut p: *const u8) -> (smallvec::SmallVec<[crate::name::Comp<'a>; 8]>, *const u8) {
    unsafe {
        let count = get_uleb(&mut p);
        let mut cs = smallvec::SmallVec::new();
        for _ in 0..count {
            let h = get_uleb(&mut p);
            if h & 1 == 1 {
                let len = (h >> 1) as usize;
                cs.push(crate::name::Comp::Str(std::str::from_utf8_unchecked(std::slice::from_raw_parts(p, len))));
                p = p.add(len);
            } else {
                cs.push(crate::name::Comp::Num(get_uleb(&mut p)));
            }
        }
        (cs, p)
    }
}

/// A call slot's callee name, as native code passes it on the slot's first use: `1`, the name's Lean hash
/// (little-endian) and [`encode_name`]'s bytes, so that the runtime finds the callee without hashing its components;
/// or, for a name in the IR image a module is compiled from, [`encode_image_slot_name`].
pub fn encode_slot_name(n: O) -> Vec<u8> {
    let mut v = vec![1];
    v.extend(unsafe { crate::name::name_hash_raw(n) }.to_le_bytes());
    v.extend(encode_raw_name(n));
    v
}

/// A call slot's callee name that is the object at `offset` in the module's IR image: `0` and the offset
/// (little-endian).
pub fn encode_image_slot_name(offset: u64) -> Vec<u8> {
    let mut v = vec![0];
    v.extend(offset.to_le_bytes());
    v
}

/// The persistent name of [`encode_name`]'s bytes at `p`.
pub unsafe fn decode_name(p: *const u8) -> O {
    let mut n = bx(0);
    for c in unsafe { encoded_components(p) }.0 {
        n = match c {
            crate::name::Comp::Str(s) => mk_cached_name_str(n, s),
            crate::name::Comp::Num(k) => mk_cached_name_num(n, k as usize),
        };
    }
    n
}
