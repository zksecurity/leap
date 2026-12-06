//! The form a function body runs in: the decoded IR ([`Code`]) flattened into an array of operations.
//!
//! Blocks and join points become ranges of the array and jumps become operation indices; `case` becomes a table
//! from constructor tag to alternative. Argument lists live in a side array, a variable each, and so do join point
//! parameters; an erased argument is the frame's last variable, which holds the box of 0. Types are reduced to what the operations need: the scalar width of `sproj`, `sset`,
//! `box` and `unbox`, and literals are decided into their value word when flattened.
use crate::ir::*;
use crate::obj::*;

/// A case table entry for a tag no alternative covers.
pub const NONE: u32 = u32::MAX;

/// A scalar type's width: what `sproj`, `sset`, `box` and `unbox` read, write or allocate.
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug, PartialEq)]
#[repr(u8)]
pub enum Sc {
    U8,
    U16,
    U32,
    U64,
    USize,
    Float,
    Float32,
    /// Not a scalar (an object, or erased): `box`/`unbox` are the identity.
    Obj,
}

pub fn sc(t: &Ty) -> Sc {
    match t {
        Ty::U8 => Sc::U8,
        Ty::U16 => Sc::U16,
        Ty::U32 => Sc::U32,
        Ty::U64 => Sc::U64,
        Ty::USize => Sc::USize,
        Ty::Float => Sc::Float,
        Ty::Float32 => Sc::Float32,
        _ => Sc::Obj,
    }
}

/// A primitive that runs inline in its common case, with the result and the reference counting of lean-rt's primitive
/// there: `Nat` operations on small numbers, fixed-width unsigned operations (of `bits` bits), `mixHash`, array reads
/// and updates, `ST.Ref` reads. Each mirrors the primitive of its name in `prims/`, and changes with it.
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug, PartialEq)]
pub enum Bi {
    NatAdd,
    NatSub,
    NatMul,
    NatDiv,
    NatMod,
    NatEq,
    NatLt,
    NatLe,
    NameEq,
    NameLt,
    NameCmp,
    NameLexCmp,
    NameLexLt,
    /// Lean's JSON string-body parser, consuming its accumulator and input cursor.
    JsonString,
    /// Lean's name constructors, consuming their parent and string or numeral.
    NameStr,
    NameNum,
    Add(u8),
    Sub(u8),
    Mul(u8),
    Land(u8),
    Lor(u8),
    Xor(u8),
    Shl(u8),
    Shr(u8),
    Eq(u8),
    Lt(u8),
    Le(u8),
    ToNat(u8),
    /// A conversion between unsigned widths: the low `bits` bits.
    Trunc(u8),
    MixHash,
    /// `Lean.Expr.data` of a constructor object: the `u64` Lean stored after its object fields when it built it, as
    /// the host's override of `Lean.Expr.data` reads it (its first branch); a handle goes to the override.
    ExprData,
    /// The low 32 bits of `Expr.data`, including native expression views.
    ExprHash,
    /// Whether a bit range in `Expr.data` is nonzero.
    ExprHas { shift: u8, width: u8 },
    ExprIs(u8),
    ExprIsAtomic,
    ExprIsAppOf,
    /// The head of an application spine, optionally stripping metadata.
    ExprAppFn { mdata: bool },
    ExprAppNumArgs { mdata: bool },
    ExprMkAppData,
    /// Lean's application constructor, with its computed data field.
    ExprApp,
    /// `Expr.cleanupAnnotations`, using the runtime's expression views.
    ExprCleanup,
    ArraySize,
    ArrayUSize,
    /// `Array.insertIdx.loop`: rotate the element at `j` into position `i`.
    ArrayInsert,
    /// `Array.getInternal` and `Array.uget` (owned element), their `Borrowed` forms, by a `Nat` or a `USize` index.
    Get { owned: bool, usize: bool },
    /// `Array.get!InternalBorrowed`, and `Array.get!Internal` in bounds.
    GetD { owned: bool },
    Push,
    /// `Array.set` (by a `Nat` index) and `Array.uset` (by a `USize` index).
    Set { usize: bool },
    /// `Array.swap` and `Array.swapIfInBounds`.
    Swap,
    /// `ptrAddrUnsafe`: the address of its (borrowed) argument.
    PtrAddr,
    RefGet,
    RefTake,
    RefPut,
}

impl Bi {
    /// Whether the primitive consumes its owned arguments itself (`Own::Decl`), as the inline form does.
    pub fn consumes(self) -> bool {
        matches!(self, Bi::Push | Bi::Set { .. } | Bi::Swap | Bi::ExprApp | Bi::ExprCleanup | Bi::ArrayInsert | Bi::NameStr | Bi::NameNum | Bi::JsonString | Bi::RefPut)
    }
    /// Whether it takes at most two arguments, kept directly in the operation instead of a side array.
    pub fn two_args(self) -> bool {
        !matches!(self, Bi::Get { .. } | Bi::GetD { .. } | Bi::Push | Bi::Set { .. } | Bi::Swap | Bi::RefGet | Bi::RefTake | Bi::RefPut | Bi::ArrayInsert)
    }

    pub(crate) fn bool_args(self) -> Option<usize> {
        match self {
            Bi::ExprHas { .. } | Bi::ExprIs(_) | Bi::ExprIsAtomic => Some(1),
            Bi::ExprIsAppOf => Some(2),
            Bi::NatEq | Bi::NatLt | Bi::NatLe | Bi::NameEq | Bi::NameLt | Bi::NameLexLt | Bi::Eq(_) | Bi::Lt(_) | Bi::Le(_) => Some(2),
            _ => None,
        }
    }
}

impl Bi {
    /// Whether the form also runs in place of the host's replacement of its function: it mirrors the replacement's
    /// branch for plain Lean objects, and leaves external objects to the replacement. The interpreter and native code
    /// run exactly these forms for replaced functions.
    pub fn for_host(self) -> bool {
        matches!(self, Bi::ExprData | Bi::ExprMkAppData | Bi::ExprApp | Bi::NameStr | Bi::NameNum | Bi::NameLt | Bi::NameCmp)
    }
}

/// The inline form of the primitive named `name`, if it has one.
pub fn builtin(name: &str) -> Option<Bi> {
    Some(match name {
        "Nat.add" => Bi::NatAdd,
        "Nat.sub" => Bi::NatSub,
        "Nat.mul" => Bi::NatMul,
        "Nat.div" => Bi::NatDiv,
        "Nat.mod" => Bi::NatMod,
        "Nat.decEq" | "Nat.beq" => Bi::NatEq,
        "Nat.decLt" | "Nat.blt" => Bi::NatLt,
        "Nat.decLe" | "Nat.ble" => Bi::NatLe,
        "Lean.Name.beq" => Bi::NameEq,
        "Lean.Name.quickLt" => Bi::NameLt,
        "_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl" => Bi::NameCmp,
        "Lean.Name.str._override" => Bi::NameStr,
        "Lean.Name.num._override" => Bi::NameNum,
        "Array.size" => Bi::ArraySize,
        "Array.usize" => Bi::ArrayUSize,
        "mixHash" => Bi::MixHash,
        "Lean.Expr.data" => Bi::ExprData,
        "Lean.Expr.hash" | "Lean.ExprStructEq.hash" => Bi::ExprHash,
        "Lean.Expr.mkAppData" => Bi::ExprMkAppData,
        "Lean.Expr.app._override" => Bi::ExprApp,
        "Lean.Expr.cleanupAnnotations" => Bi::ExprCleanup,
        "Array.getInternal" => Bi::Get { owned: true, usize: false },
        "Array.getInternalBorrowed" => Bi::Get { owned: false, usize: false },
        "Array.uget" => Bi::Get { owned: true, usize: true },
        "Array.ugetBorrowed" => Bi::Get { owned: false, usize: true },
        "Array.get!Internal" => Bi::GetD { owned: true },
        "Array.get!InternalBorrowed" => Bi::GetD { owned: false },
        "Array.push" => Bi::Push,
        "Array.set" | "Array.set!" | "Array.setIfInBounds" => Bi::Set { usize: false },
        "Array.uset" => Bi::Set { usize: true },
        "Array.swap" | "Array.swapIfInBounds" => Bi::Swap,
        "ptrAddrUnsafe" => Bi::PtrAddr,
        "ST.Prim.Ref.get" => Bi::RefGet,
        "ST.Prim.Ref.take" => Bi::RefTake,
        "ST.Prim.Ref.put" => Bi::RefPut,
        _ => {
            let (t, op) = name.split_once('.')?;
            let bits = match t {
                "UInt8" => 8,
                "UInt16" => 16,
                "UInt32" => 32,
                "UInt64" | "USize" => 64,
                _ => return None,
            };
            match op {
                "add" => Bi::Add(bits),
                "sub" => Bi::Sub(bits),
                "mul" => Bi::Mul(bits),
                "land" => Bi::Land(bits),
                "lor" => Bi::Lor(bits),
                "xor" => Bi::Xor(bits),
                "shiftLeft" => Bi::Shl(bits),
                "shiftRight" => Bi::Shr(bits),
                "decEq" => Bi::Eq(bits),
                "decLt" => Bi::Lt(bits),
                "decLe" => Bi::Le(bits),
                "toNat" => Bi::ToNat(bits),
                "toUInt8" => Bi::Trunc(8),
                "toUInt16" => Bi::Trunc(16),
                "toUInt32" => Bi::Trunc(32),
                "toUInt64" | "toUSize" => Bi::Trunc(64),
                _ => return None,
            }
        }
    })
}

const MAX_SMALL_NAT: u64 = (usize::MAX >> 1) as u64;

/// `lean_expr_mk_app_data`: the computed data of `Expr.app f a`.
pub fn expr_app_data(f: u64, a: u64) -> u64 {
    let depth = (((f >> 32) & 255).max((a >> 32) & 255) + 1).min(255);
    let range = (f >> 44).max(a >> 44);
    let h = crate::name::mix_hash(f, a) as u32 as u64;
    ((f | a) & (15 << 40)) | h | (depth << 32) | (range << 44)
}

/// `mk_nat_u64` where it gives a boxed scalar.
#[inline(always)]
fn small_nat(r: u64) -> Option<u64> {
    if r <= MAX_SMALL_NAT { Some(bx(r as usize) as u64) } else { None }
}

/// The value of scalar form `bi` on its first two argument words `a`, where it runs inline.
#[inline(always)]
pub fn eval_bi(bi: Bi, a: [u64; 2]) -> Option<u64> {
    let mask = |bits: u8, x: u64| if bits == 64 { x } else { x & ((1u64 << bits) - 1) };
    let nat2 = |a: [u64; 2]| {
        let (x, y) = (a[0] as O, a[1] as O);
        if is_scalar(x) && is_scalar(y) { Some((unbx(x) as u64, unbx(y) as u64)) } else { None }
    };
    match bi {
        Bi::NatAdd => nat2(a).and_then(|(x, y)| x.checked_add(y)).and_then(small_nat),
        Bi::NatSub => nat2(a).and_then(|(x, y)| small_nat(x.saturating_sub(y))),
        Bi::NatMul => nat2(a).and_then(|(x, y)| x.checked_mul(y)).and_then(small_nat),
        Bi::NatDiv => nat2(a).and_then(|(x, y)| small_nat(if y == 0 { 0 } else { x / y })),
        Bi::NatMod => nat2(a).and_then(|(x, y)| small_nat(if y == 0 { x } else { x % y })),
        Bi::NatEq => {
            let (x, y) = (a[0] as O, a[1] as O);
            if is_scalar(x) || is_scalar(y) { Some((x == y) as u64) } else { None }
        }
        Bi::NatLt => nat2(a).map(|(x, y)| (x < y) as u64),
        Bi::NatLe => nat2(a).map(|(x, y)| (x <= y) as u64),
        Bi::NameEq | Bi::NameLt | Bi::NameCmp | Bi::NameLexLt | Bi::NameLexCmp => {
            // SAFETY: a name builtin's arguments are two names, borrowed for the call.
            let (x, y): (Ref<'_, crate::views::Name>, Ref<'_, crate::views::Name>) = unsafe { (Ref::from_raw(a[0] as O).cast(), Ref::from_raw(a[1] as O).cast()) };
            let code = |o: std::cmp::Ordering| match o {
                std::cmp::Ordering::Less => 0,
                std::cmp::Ordering::Equal => 1,
                std::cmp::Ordering::Greater => 2,
            };
            Some(match bi {
                Bi::NameEq => u64::from(crate::name::eq(x, y)),
                Bi::NameLt => u64::from(crate::name::quick_cmp(x, y).is_lt()),
                Bi::NameCmp => code(crate::name::quick_cmp(x, y)),
                Bi::NameLexLt => u64::from(crate::name::cmp(x, y).is_lt()),
                _ => code(crate::name::cmp(x, y)),
            })
        }
        Bi::JsonString => Some(crate::prims::json::string_body(a[0] as O, a[1] as O) as u64),
        Bi::NameStr | Bi::NameNum => Some(crate::name::name_node(a[0] as O, a[1] as O, if bi == Bi::NameStr { 1 } else { 2 }) as u64),
        Bi::Add(b) => Some(mask(b, a[0].wrapping_add(a[1]))),
        Bi::Sub(b) => Some(mask(b, a[0].wrapping_sub(a[1]))),
        Bi::Mul(b) => Some(mask(b, a[0].wrapping_mul(a[1]))),
        Bi::Land(b) => Some(mask(b, a[0] & a[1])),
        Bi::Lor(b) => Some(mask(b, a[0] | a[1])),
        Bi::Xor(b) => Some(mask(b, a[0] ^ a[1])),
        Bi::Shl(b) => Some(mask(b, a[0] << (a[1] % b as u64) as u32)),
        Bi::Shr(b) => Some(mask(b, a[0] >> (a[1] % b as u64))),
        Bi::Eq(_) => Some((a[0] == a[1]) as u64),
        Bi::Lt(_) => Some((a[0] < a[1]) as u64),
        Bi::Le(_) => Some((a[0] <= a[1]) as u64),
        Bi::ToNat(_) => small_nat(a[0]),
        Bi::Trunc(b) => Some(mask(b, a[0])),
        Bi::MixHash => Some(crate::name::mix_hash(a[0], a[1])),
        Bi::PtrAddr => Some(a[1]),
        Bi::ExprData | Bi::ExprHash => {
            let o = a[0] as O;
            if unsafe { tag(o) } != EXTERNAL {
                let data = unsafe { *(ctor_scalar(o, ctor_num_objs(o), 0) as *const u64) };
                Some(if bi == Bi::ExprHash { data as u32 as u64 } else { data })
            } else { None }
        }
        Bi::ExprMkAppData => Some(expr_app_data(a[0], a[1])),
        Bi::ArraySize => Some(bx(unsafe { array_size(a[1] as O) }) as u64),
        Bi::ArrayUSize => Some(unsafe { array_size(a[1] as O) } as u64),
        _ => unreachable!("{bi:?} is not a scalar inline form"),
    }
}

/// The value of array or reference form `bi` on argument words `a`, where it runs inline; out of line, so as not to
/// weigh on the interpreter's loop.
#[inline(never)]
pub fn eval_bi_obj(bi: Bi, a: &[u64]) -> Option<u64> {
    match bi {
        Bi::Get { owned, usize } => {
            let i = if usize { a[2] as usize } else { unbx(a[2] as O) };
            let x = unsafe { array_get(a[1] as O, i) };
            if owned {
                inc(x);
            }
            Some(x as u64)
        }
        Bi::GetD { owned } => {
            let (d, arr, i) = (a[1] as O, a[2] as O, a[3] as O);
            let i = if is_scalar(i) { unbx(i) } else { usize::MAX };
            if i < unsafe { array_size(arr) } {
                let x = unsafe { array_get(arr, i) };
                if owned {
                    inc(x);
                }
                Some(x as u64)
            } else if owned {
                // `Array.get!Internal` reports the panic: the primitive's path.
                None
            } else {
                Some(d as u64)
            }
        }
        Bi::Push => unsafe {
            let r = crate::containers::exclusive_array(a[1] as O, 1);
            let n = array_size(r);
            *array_data(r).add(n) = a[2] as O;
            set_array_size(r, n + 1);
            Some(r as u64)
        },
        Bi::Set { usize } => unsafe {
            let (arr, v) = (a[1] as O, a[3] as O);
            let i = if usize { a[2] as usize } else if is_scalar(a[2] as O) { unbx(a[2] as O) } else { usize::MAX };
            if i >= array_size(arr) {
                dec(v);
                return Some(arr as u64);
            }
            let r = crate::containers::exclusive_array(arr, 0);
            let p = array_data(r).add(i);
            dec(*p);
            *p = v;
            Some(r as u64)
        },
        Bi::Swap => {
            let (i, j) = (a[2] as O, a[3] as O);
            if !is_scalar(i) || !is_scalar(j) {
                return None;
            }
            Some(crate::containers::swap_core(a[1] as O, unbx(i), unbx(j)) as u64)
        }
        Bi::ArrayInsert => unsafe {
            let (i, arr, j) = (a[0] as O, a[1] as O, a[2] as O);
            if !is_scalar(i) || !is_scalar(j) { return None; }
            let (i, j) = (unbx(i), unbx(j));
            if i >= j { return Some(arr as u64); }
            if j >= array_size(arr) { return None; }
            let r = crate::containers::exclusive_array(arr, 0);
            let data = array_data(r);
            let value = *data.add(j);
            std::ptr::copy(data.add(i), data.add(i + 1), j - i);
            *data.add(i) = value;
            Some(r as u64)
        },
        Bi::RefGet | Bi::RefTake => Some(unsafe { read_ref(a[2] as O, bi == Bi::RefTake) } as u64),
        Bi::RefPut => None,
        _ => unreachable!("{bi:?} is a scalar inline form"),
    }
}

/// An operation. `x` is the variable defined or updated, `a` the start of an argument list of `n` in [`Prog::args`].
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug)]
pub enum Op {
    /// A constructor with fields: `cidx`, object fields `size`, scalar area `scalar` bytes.
    Ctor { x: u32, cidx: u32, size: u32, scalar: u32, a: u32 },
    /// Allocate a constructor and return it immediately.
    CtorRet { cidx: u32, size: u32, scalar: u32, a: u32 },
    Reset { x: u32, n: u32, y: u32 },
    Reuse { x: u32, y: u32, cidx: u32, size: u32, scalar: u32, upd: bool, a: u32 },
    Proj { x: u32, i: u32, y: u32 },
    /// Two consecutive borrowed projections, evaluated in order.
    ProjPair { first: [u32; 3], second: [u32; 3] },
    UProj { x: u32, i: u32, y: u32 },
    SProj { x: u32, n: u32, off: u32, y: u32, sc: Sc },
    Fap { x: u32, f: u32, a: u32, n: u32 },
    Pap { x: u32, f: u32, a: u32, n: u32 },
    Ap { x: u32, c: u32, a: u32, n: u32 },
    Box { x: u32, y: u32, sc: Sc },
    Unbox { x: u32, y: u32, sc: Sc },
    /// A value known when flattened: a literal, or a constructor without fields.
    Val { x: u32, v: u64 },
    /// A nullary call: cached IR constants are read directly; unresolved or native functions are invoked.
    Constant { x: u32, f: u32 },
    /// Two consecutive constant assignments.
    ValPair { x: u32, y: u32, first: u64, second: u64 },
    /// Return a literal or constructor without fields directly.
    ValRet { v: u64 },
    IsShared { x: u32, y: u32 },
    /// Compute `isShared` and branch on its Boolean result, keeping the result variable live.
    SharedCase { x: u32, y: u32, t: u32 },
    Set { x: u32, i: u32, y: u32 },
    SetTag { x: u32, c: u32 },
    USet { x: u32, i: u32, y: u32 },
    SSet { x: u32, n: u32, off: u32, y: u32, sc: Sc },
    Inc { x: u32, n: u32 },
    /// `inc` of the `n` pairs (variable, count) from `a`.
    Incs { a: u32, n: u32 },
    /// `proj` and `inc` of the result.
    ProjInc { x: u32, i: u32, y: u32, n: u32 },
    /// `proj`, `inc` of the result and `dec` of the source constructor.
    TakeProj { x: u32, i: u32, y: u32, n: u32 },
    Dec { x: u32 },
    /// `dec` of the `n` variables from `a`.
    Decs { a: u32, n: u32 },
    Del { x: u32 },
    Ret { y: u32 },
    /// Continue at `to` without moving arguments.
    Jump { to: u32 },
    /// Assign one join-point parameter, then continue at `to`.
    MoveJump { to: u32, x: u32, y: u32 },
    /// Assign the jump's `n` destination/source pairs from `args[a..]`, then continue at `to`.
    Jmp { to: u32, a: u32, n: u32 },
    /// Continue at `tables[t + tag]`, `tables[t + len]` for a tag past the table (`NONE`: no alternative).
    Case { y: u32, t: u32, len: u32 },
    /// `case` on a scalar.
    CaseU { y: u32, t: u32, len: u32 },
    /// A call of primitive `f` that runs inline when its arguments allow ([`Bi`]), and as a call otherwise.
    Bi { x: u32, bi: Bi, a: u32, n: u32, f: u32 },
    /// A reference read or take, with its cell variable directly in the operation.
    RefRead { x: u32, reference: u32, take: bool, a: u32, n: u32, f: u32 },
    /// A reference write through the host's escaped-value retention path.
    RefWrite { x: u32, reference: u32, value: u32, a: u32, f: u32 },
    /// An array read with its three argument variables kept directly in the operation.
    ArrayGet { x: u32, erased: u32, array: u32, index: u32, owned: bool, usize: bool, f: u32 },
    /// An operation with its `n` arguments `y` and `z` (`y` again for one argument).
    Bi2 { x: u32, bi: Bi, y: u32, z: u32, n: u32, f: u32 },
    /// A Boolean operation followed by its case dispatch; the Boolean stays in `x` for the branches.
    BiCase { x: u32, bi: Bi, y: u32, z: u32, f: u32, t: u32 },
    /// A call of the function itself in tail position: apply the destination/source pairs and start over.
    TailSelf { a: u32, n: u32 },
    /// A call followed immediately by returning its result.
    Tail { x: u32, f: u32, a: u32, n: u32 },
    Unreachable,
    /// A closure application whose result is returned directly.
    TailAp { x: u32, c: u32, a: u32, n: u32 },
}

/// A flattened function body.
pub struct Prog {
    pub ops: Vec<Op>,
    pub args: Vec<u32>,
    /// Absolute operation addresses for case alternatives; zero denotes a missing alternative.
    pub tables: Vec<usize>,
    /// The frame size: one more than the largest variable index, and the variable of erased arguments.
    pub nvars: u32,
    /// The number of parameters, which are the first variables, in order.
    pub np: u32,
    /// Whether an argument is erased: the frame's last variable then holds the box of 0.
    pub erased: bool,
}

/// Resolve case alternatives after emitting every operation. Moving the program preserves its vector's allocation.
pub fn case_targets(ops: &[Op], targets: impl IntoIterator<Item = u32>) -> Vec<usize> {
    targets.into_iter().map(|i| {
        if i == NONE { 0 } else { &ops[i as usize] as *const Op as usize }
    }).collect()
}

struct Fl<'a> {
    f: u32,
    /// The inline form of a call of each function, if any.
    bi: &'a dyn Fn(u32) -> Option<Bi>,
    code: &'a Code,
    p: Prog,
    tables: Vec<u32>,
    /// The start of each join point, once emitted.
    jp_at: Vec<u32>,
}

impl Fl<'_> {
    fn arg(&mut self, a: &Arg) {
        self.p.args.push(match a {
            Arg::Var(v) => *v,
            Arg::Erased => {
                    self.p.erased = true;
                    self.code.nvars + 1
                }
        });
    }
    fn args(&mut self, a: &[Arg]) -> u32 {
        let s = self.p.args.len() as u32;
        for a in a {
            self.arg(a);
        }
        s
    }
    fn op(&mut self, o: Op) -> u32 {
        self.p.ops.push(o);
        self.p.ops.len() as u32 - 1
    }

    /// Emit block `b` at the end of the operations, the blocks it branches to after it; its start.
    fn block(&mut self, b: &Block) -> u32 {
        let start = self.p.ops.len() as u32;
        let n = b.instrs.len();
        // An inlined function can forward its result through a return-only join point.
        let returned = match &*b.term {
            Term::Ret(a) => Some(a),
            Term::Jmp(j, args) => {
                let jp = &self.code.jps[*j as usize];
                if jp.body.instrs.is_empty() {
                    match &*jp.body.term {
                        Term::Ret(Arg::Var(v)) => jp.params.iter().position(|p| p.x == *v).map(|i| &args[i]),
                        Term::Ret(a @ Arg::Erased) => Some(a),
                        _ => None,
                    }
                } else { None }
            }
            _ => None,
        };
        for (k, ins) in b.instrs.iter().enumerate() {
            match ins {
                Instr::VDecl(x, ty, e) => {
                    if let Expr::Fap(g, ys) = e
                        && *g == self.f
                        && k + 1 == n
                        && matches!(returned, Some(Arg::Var(r)) if r == x)
                    {
                        let (a, n) = self.moves(ys.iter().enumerate().map(|(i, y)| (i as u32, y)));
                        self.op(Op::TailSelf { a, n });
                        return start;
                    }
                    let tail = k + 1 == n && matches!(returned, Some(Arg::Var(r)) if r == x);
                    // Leave a projection followed by an increment to `inc`'s ownership fusion.
                    if let Expr::Proj(i, y) = e
                        && !matches!(b.instrs.get(k + 1), Some(Instr::Inc(v, ..)) if v == x)
                        && let Some(Op::Proj { x: prior, i: field, y: source }) = self.last(start)
                    {
                        self.replace_last(Op::ProjPair { first: [prior, field, source], second: [*x, *i, *y] });
                    } else if matches!(e, Expr::Lit(_) | Expr::Ctor(_, _)) && !tail {
                        self.vdecl(*x, ty, e, false);
                        let end = self.p.ops.len();
                        if end >= start as usize + 2
                            && let (Op::Val { x, v: first }, Op::Val { x: y, v: second }) = (self.p.ops[end - 2], self.p.ops[end - 1])
                        {
                            self.p.ops.pop();
                            self.replace_last(Op::ValPair { x, y, first, second });
                        }
                    } else {
                        self.vdecl(*x, ty, e, tail);
                    }
                }
                Instr::Set(x, i, y) => {
                    let y = match y {
                        Arg::Var(v) => *v,
                        Arg::Erased => {
                    self.p.erased = true;
                    self.code.nvars + 1
                }
                    };
                    self.op(Op::Set { x: *x, i: *i, y });
                }
                Instr::SetTag(x, c) => {
                    self.op(Op::SetTag { x: *x, c: *c });
                }
                Instr::USet(x, i, y) => {
                    self.op(Op::USet { x: *x, i: *i, y: *y });
                }
                Instr::SSet(x, nn, off, y, ty) => {
                    self.op(Op::SSet { x: *x, n: *nn, off: *off, y: *y, sc: sc(ty) });
                }
                Instr::Inc(x, k, _) => self.inc(start, *x, *k),
                Instr::Dec(x, _, _) => self.dec(start, *x),
                Instr::Del(x) => {
                    self.op(Op::Del { x: *x });
                }
            }
        }
        if let Some(a) = returned {
            let y = match a {
                Arg::Var(v) => *v,
                Arg::Erased => { self.p.erased = true; self.code.nvars + 1 }
            };
            match self.last(start) {
                Some(Op::Ctor { x, cidx, size, scalar, a }) if x == y => {
                    self.replace_last(Op::CtorRet { cidx, size, scalar, a });
                }
                Some(Op::Val { x, v }) if x == y => self.replace_last(Op::ValRet { v }),
                _ => { self.op(Op::Ret { y }); }
            }
            return start;
        }
        match &*b.term {
            Term::Ret(a) => {
                let y = match a {
                    Arg::Var(v) => *v,
                    Arg::Erased => {
                    self.p.erased = true;
                    self.code.nvars + 1
                }
                };
                self.op(Op::Ret { y });
            }
            Term::Unreachable => {
                self.op(Op::Unreachable);
            }
            Term::Jmp(j, ys) => {
                let jp = &self.code.jps[*j as usize];
                let (a, n) = self.moves(jp.params.iter().zip(ys).map(|(p, y)| (p.x, y)));
                if n == 0 && self.jp_at[*j as usize] == NONE {
                    self.join_point(*j);
                } else {
                    let at = self.op(Op::Unreachable);
                    let to = self.join_point(*j);
                    self.p.ops[at as usize] = match n {
                        0 => Op::Jump { to },
                        1 => Op::MoveJump { to, x: self.p.args[a as usize], y: self.p.args[a as usize + 1] },
                        _ => Op::Jmp { to, a, n },
                    };
                }
            }
            Term::Case(_, x, ty, alts) => {
                // The first alternative in order that covers a tag, as the tree's `case` picks it.
                let max = alts.iter().filter_map(|(c, _, _)| *c).max().map_or(0, |m| m as usize + 1);
                let t = self.tables.len() as u32;
                self.tables.resize(self.tables.len() + max + 1, NONE);
                let fused = match self.last(start) {
                    Some(Op::IsShared { x: value, y }) if value == *x && *ty == Ty::U8 && (1..=2).contains(&max) => {
                        self.replace_last(Op::SharedCase { x: value, y, t });
                        true
                    }
                    Some(Op::Bi2 { x: value, bi, y, z, n, f }) if value == *x && *ty == Ty::U8 && (1..=2).contains(&max) && bi.bool_args() == Some(n as usize) => {
                        self.replace_last(Op::BiCase { x: value, bi, y, z, f, t });
                        true
                    }
                    _ => false,
                };
                if !fused { self.op(if ty.is_obj() { Op::Case { y: *x, t, len: max as u32 } } else { Op::CaseU { y: *x, t, len: max as u32 } }); }
                let mut starts = Vec::with_capacity(alts.len());
                for (_, _, blk) in alts {
                    starts.push(self.block(blk));
                }
                for tag in 0..=max {
                    let pick = alts.iter().zip(&starts).find(|((c, _, _), _)| match c {
                        Some(c) => tag < max && *c as usize == tag,
                        None => true,
                    });
                    if let Some((_, &s)) = pick {
                        // An alternative that only jumps, without arguments, goes to the join point directly.
                        let s = match self.p.ops[s as usize] {
                            Op::Jump { to } => to,
                            _ => s,
                        };
                        self.tables[t as usize + tag] = s;
                    }
                }
            }
        }
        start
    }

    /// The last operation emitted, if it belongs to the block starting at `start`.
    fn last(&self, start: u32) -> Option<Op> {
        if self.p.ops.len() as u32 > start { self.p.ops.last().copied() } else { None }
    }

    fn moves<'b>(&mut self, assignments: impl Iterator<Item = (u32, &'b Arg)>) -> (u32, u32) {
        let moves = assignments.map(|(x, y)| (x, match y {
            Arg::Var(y) => *y,
            Arg::Erased => { self.p.erased = true; self.code.nvars + 1 }
        })).collect();
        let a = self.p.args.len() as u32;
        let moves = sequential_moves(moves, self.code.nvars);
        let n = moves.len() as u32;
        for (x, y) in moves { self.p.args.extend([x, y]); }
        (a, n)
    }

    fn replace_last(&mut self, o: Op) {
        *self.p.ops.last_mut().unwrap() = o;
    }

    /// `inc x k`, fused with the operation before it: the projection defining `x`, or other increments.
    fn inc(&mut self, start: u32, x: u32, k: u32) {
        let end = self.p.args.len() as u32;
        match self.last(start) {
            Some(Op::Proj { x: px, i, y }) if px == x => self.replace_last(Op::ProjInc { x, i, y, n: k }),
            Some(Op::Inc { x: y, n }) => {
                self.replace_last(Op::Incs { a: end, n: 2 });
                self.p.args.extend([y, n, x, k]);
            }
            Some(Op::Incs { a, n }) if a + 2 * n == end => {
                self.replace_last(Op::Incs { a, n: n + 1 });
                self.p.args.extend([x, k]);
            }
            _ => {
                self.op(Op::Inc { x, n: k });
            }
        }
    }

    /// `dec x`, fused with decrements before it.
    fn dec(&mut self, start: u32, x: u32) {
        let end = self.p.args.len() as u32;
        match self.last(start) {
            Some(Op::ProjInc { x: result, i, y, n }) if x == y && result != y && n > 0 => {
                self.replace_last(Op::TakeProj { x: result, i, y, n });
            }
            Some(Op::Dec { x: y }) => {
                self.replace_last(Op::Decs { a: end, n: 2 });
                self.p.args.extend([y, x]);
            }
            Some(Op::Decs { a, n }) if a + n == end => {
                self.replace_last(Op::Decs { a, n: n + 1 });
                self.p.args.push(x);
            }
            _ => {
                self.op(Op::Dec { x });
            }
        }
    }

    fn join_point(&mut self, j: u32) -> u32 {
        if self.jp_at[j as usize] != NONE {
            return self.jp_at[j as usize];
        }
        let code = self.code;
        let s = self.block(&code.jps[j as usize].body);
        self.jp_at[j as usize] = s;
        s
    }

    fn vdecl(&mut self, x: u32, ty: &Ty, e: &Expr, tail: bool) {
        let o = match e {
            Expr::Ctor(info, ys) => {
                if info.size == 0 && info.usize == 0 && info.ssize == 0 {
                    Op::Val { x, v: bx(info.cidx as usize) as u64 }
                } else {
                    let a = self.args(ys);
                    Op::Ctor { x, cidx: info.cidx, size: info.size, scalar: 8 * info.usize + info.ssize, a }
                }
            }
            Expr::Reset(nn, y) => Op::Reset { x, n: *nn, y: *y },
            Expr::Reuse(y, info, upd, ys) => {
                let a = self.args(ys);
                Op::Reuse { x, y: *y, cidx: info.cidx, size: info.size, scalar: 8 * info.usize + info.ssize, upd: *upd, a }
            }
            Expr::Proj(i, y) => Op::Proj { x, i: *i, y: *y },
            Expr::UProj(i, y) => Op::UProj { x, i: *i, y: *y },
            Expr::SProj(nn, off, y) => Op::SProj { x, n: *nn, off: *off, y: *y, sc: sc(ty) },
            Expr::Fap(g, ys) => {
                let a = self.args(ys);
                match (self.bi)(*g) {
                    Some(Bi::Get { owned, usize }) if ys.len() == 4 => Op::ArrayGet {
                        x, erased: self.p.args[a as usize], array: self.p.args[a as usize + 1],
                        index: self.p.args[a as usize + 2], owned, usize, f: *g,
                    },
                    Some(bi @ (Bi::RefGet | Bi::RefTake)) if ys.len() == 4 => Op::RefRead {
                        x, reference: self.p.args[a as usize + 2], take: bi == Bi::RefTake,
                        a, n: ys.len() as u32, f: *g,
                    },
                    Some(Bi::RefPut) if ys.len() == 5 => Op::RefWrite {
                        x, reference: self.p.args[a as usize + 2], value: self.p.args[a as usize + 3], a, f: *g,
                    },
                    Some(bi) if bi.two_args() && (1..=2).contains(&ys.len()) => {
                        let (y, z) = (self.p.args[a as usize], self.p.args[a as usize + ys.len() - 1]);
                        Op::Bi2 { x, bi, y, z, n: ys.len() as u32, f: *g }
                    }
                    Some(bi) => Op::Bi { x, bi, a, n: ys.len() as u32, f: *g },
                    None if ys.is_empty() => Op::Constant { x, f: *g },
                    None if tail => Op::Tail { x, f: *g, a, n: ys.len() as u32 },
                    None => Op::Fap { x, f: *g, a, n: ys.len() as u32 },
                }
            }
            Expr::Pap(g, ys) => {
                let a = self.args(ys);
                Op::Pap { x, f: *g, a, n: ys.len() as u32 }
            }
            Expr::Ap(c, ys) => {
                let a = self.args(ys);
                if tail { Op::TailAp { x, c: *c, a, n: ys.len() as u32 } }
                else { Op::Ap { x, c: *c, a, n: ys.len() as u32 } }
            }
            Expr::Box(sty, y) => Op::Box { x, y: *y, sc: sc(sty) },
            Expr::Unbox(y) => Op::Unbox { x, y: *y, sc: sc(ty) },
            Expr::Lit(Lit::Str(s)) => Op::Val { x, v: s.addr() as u64 },
            Expr::Lit(Lit::Num(n)) => Op::Val { x, v: if ty.is_obj() { n.addr() as u64 } else { n.to_u64_wrapping() } },
            Expr::IsShared(y) => Op::IsShared { x, y: *y },
        };
        self.op(o);
    }
}

/// Remove identities and break assignment cycles using one otherwise unused frame word.
fn sequential_moves(mut pending: Vec<(u32, u32)>, temporary: u32) -> Vec<(u32, u32)> {
    pending.retain(|(x, y)| x != y);
    let mut moves = Vec::with_capacity(pending.len());
    while !pending.is_empty() {
        if let Some(i) = pending.iter().position(|(x, _)| !pending.iter().any(|(_, y)| x == y)) {
            moves.push(pending.swap_remove(i));
        } else {
            let save = pending[0].0;
            moves.push((temporary, save));
            for (_, y) in &mut pending { if *y == save { *y = temporary; } }
        }
    }
    moves
}

/// The flattened form of function `f`'s body.
pub fn flatten(f: u32, mut code: Code, bi: &dyn Fn(u32) -> Option<Bi>) -> Prog {
    renumber(&mut code);
    let code = &code;
    let mut fl = Fl { f, bi, code, p: Prog { ops: Vec::new(), args: Vec::new(), tables: Vec::new(), nvars: code.nvars + 2, np: code.params.len() as u32, erased: false }, tables: Vec::new(), jp_at: vec![NONE; code.jps.len()] };
    fl.block(&code.body);
    fl.p.tables = case_targets(&fl.p.ops, fl.tables);
    fl.p
}

/// Number parameters first, in order, followed by the variables encountered in the body and join points.
/// Only variables present in the code reserve frame slots; calls write arguments to the callee's first slots.
fn renumber(code: &mut Code) {
    let mut map = vec![u32::MAX; code.nvars as usize];
    for (i, &p) in code.params.iter().enumerate() {
        map[p as usize] = i as u32;
    }
    let mut next = code.params.len() as u32;
    let mut m = |x: &mut u32| {
        let mapped = &mut map[*x as usize];
        if *mapped == u32::MAX { *mapped = next; next += 1; }
        *x = *mapped;
    };
    fn arg(a: &mut Arg, m: &mut impl FnMut(&mut u32)) {
        if let Arg::Var(x) = a { m(x); }
    }
    fn block(b: &mut Block, m: &mut impl FnMut(&mut u32)) {
        for ins in &mut b.instrs {
            match ins {
                Instr::VDecl(x, _, e) => {
                    m(x);
                    match e {
                        Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => ys.iter_mut().for_each(|a| arg(a, m)),
                        Expr::Reuse(y, _, _, ys) => {
                            m(y);
                            ys.iter_mut().for_each(|a| arg(a, m));
                        }
                        Expr::Ap(y, ys) => {
                            m(y);
                            ys.iter_mut().for_each(|a| arg(a, m));
                        }
                        Expr::Reset(_, y) | Expr::Proj(_, y) | Expr::UProj(_, y) | Expr::SProj(_, _, y) | Expr::Box(_, y) | Expr::Unbox(y) | Expr::IsShared(y) => m(y),
                        Expr::Lit(_) => {}
                    }
                }
                Instr::Set(x, _, y) => {
                    m(x);
                    arg(y, m);
                }
                Instr::SetTag(x, _) | Instr::Inc(x, _, _) | Instr::Dec(x, _, _) | Instr::Del(x) => m(x),
                Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                    m(x);
                    m(y);
                }
            }
        }
        match &mut *b.term {
            Term::Case(_, x, _, alts) => {
                m(x);
                for (_, _, b) in alts { block(b, m); }
            }
            Term::Ret(a) => arg(a, m),
            Term::Jmp(_, ys) => ys.iter_mut().for_each(|a| arg(a, m)),
            Term::Unreachable => {}
        }
    }
    block(&mut code.body, &mut m);
    for jp in &mut code.jps {
        for p in &mut jp.params {
            m(&mut p.x);
        }
        block(&mut jp.body, &mut m);
    }
    for p in &mut code.params {
        m(p);
    }
    code.nvars = next;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sequential_assignments_preserve_cycles_duplicates_and_unchanged_variables() {
        for n in 1usize..=6 {
            let radix = n + 1;
            for mut pattern in 0..radix.pow(n as u32) {
                let mut parallel = Vec::new();
                for x in 0..n {
                    parallel.push((x as u32, (pattern % radix) as u32));
                    pattern /= radix;
                }
                let before: Vec<_> = (0..n + 2).map(|i| 100 + i).collect();
                let mut after = before.clone();
                for (x, y) in sequential_moves(parallel.clone(), (n + 1) as u32) { after[x as usize] = after[y as usize]; }
                for (x, y) in parallel { assert_eq!(after[x as usize], before[y as usize]); }
                assert_eq!(after[n], before[n]);
            }
        }
    }

    #[test]
    fn self_tail_assignment_cycles_keep_the_erased_argument() {
        let code = Code {
            params: vec![0, 1, 2], nvars: 4,
            body: Block {
                instrs: vec![Instr::VDecl(3, Ty::Object, Expr::Fap(7, vec![Arg::Var(1), Arg::Var(0), Arg::Erased]))],
                term: Box::new(Term::Ret(Arg::Var(3))),
            },
            jps: vec![],
        };
        let p = flatten(7, code, &|_| None);
        assert!(p.erased);
        let mut frame = vec![11, 22, 33, 0, 0, bx(0) as u64];
        let Op::TailSelf { a, n } = p.ops[0] else { panic!("self tail loop"); };
        for _ in 0..3 {
            for pair in p.args[a as usize..(a + 2 * n) as usize].chunks_exact(2) { frame[pair[0] as usize] = frame[pair[1] as usize]; }
            assert_eq!(frame[2], bx(0) as u64);
            assert_eq!(frame[p.nvars as usize - 1], bx(0) as u64);
        }
        assert_eq!(&frame[..2], &[22, 11]);
    }

    #[test]
    fn return_only_join_points_preserve_tail_calls() {
        let code = Code {
            params: vec![0], nvars: 3,
            body: Block {
                instrs: vec![Instr::VDecl(1, Ty::U64, Expr::Fap(42, vec![Arg::Var(0)]))],
                term: Box::new(Term::Jmp(0, vec![Arg::Var(1)])),
            },
            jps: vec![JoinPoint {
                params: vec![Param { x: 2, borrow: true, ty: Ty::U64 }],
                body: Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(2))) },
            }],
        };
        let p = flatten(7, code, &|_| None);
        assert!(matches!(p.ops[0], Op::Tail { f: 42, .. }));
        assert!(matches!(p.ops[1], Op::Ret { y: 1 }));
        assert_eq!(p.ops.len(), 2);
    }

    #[test]
    fn array_insertion_preserves_shared_sources_and_suffixes() {
        for n in 1..16 {
            for j in 0..n {
                for i in 0..=n {
                    let initial: Vec<_> = (0..n).map(bx).collect();
                    let original = crate::prims::array::mk_array(&initial);
                    inc(original);
                    let actual = eval_bi_obj(Bi::ArrayInsert, &[bx(i) as u64, original as u64, bx(j) as u64]).unwrap() as O;
                    let mut expected = initial.clone();
                    if i < j { let v = expected.remove(j); expected.insert(i, v); }
                    unsafe {
                        assert_eq!(array_size(actual), n);
                        for k in 0..n {
                            assert_eq!(array_get(actual, k), expected[k]);
                            assert_eq!(array_get(original, k), initial[k]);
                        }
                    }
                    dec(actual);
                    dec(original);
                }
            }
        }
    }

    #[test]
    fn array_insertion_moves_owned_references_without_releasing_them() {
        let a = mk_string("a");
        let b = mk_string("b");
        inc(a);
        let original = crate::prims::array::mk_array(&[a, b, a]);
        inc(original);
        let actual = eval_bi_obj(Bi::ArrayInsert, &[bx(0) as u64, original as u64, bx(2) as u64]).unwrap() as O;
        unsafe {
            assert_eq!([array_get(actual, 0), array_get(actual, 1), array_get(actual, 2)], [a, a, b]);
            assert_eq!([array_get(original, 0), array_get(original, 1), array_get(original, 2)], [a, b, a]);
            assert_eq!(ref_count(a), 4);
            assert_eq!(ref_count(b), 2);
        }
        dec(actual);
        unsafe { assert_eq!(ref_count(a), 2); assert_eq!(ref_count(b), 1); }
        dec(original);
    }
}
