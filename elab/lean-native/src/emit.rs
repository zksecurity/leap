//! A module's IR as LLVM IR text, against lean-rt's object model and native calling convention (`lean_rt::native`).
//!
//! Every IR variable is a stack slot (`alloca i64`) that LLVM promotes to registers; every value is an `i64` word
//! (objects, boxed scalars, and unboxed scalars zero-extended, floats as their bits). A function is `tailcc`, takes
//! the context then its arguments, and returns a word; a call in tail position is a guaranteed tail call and a call of
//! the function itself in tail position a jump to its start, so that tail recursion runs in constant stack as in the
//! interpreter. Calls of the module's own functions, and in the toolchain's library of those its other modules compile
//! ([`Layout::exported`]), are direct; calls of other functions go through the module's table
//! (`lean_rt::native::SLOT_WORDS` words a callee), which the loader points at the callee's native code or at the
//! slot's stub into the runtime. LLVM inlines only the
//! runtime's fast paths: reference counting, constructor field access, `case` tags, and the common case of `Nat`,
//! fixed-width and `Array` primitives; everything else is a call into the runtime. Reference counts follow lean-rt's
//! object header: a positive count is the owning thread's, zero marks a persistent object, and a negative one an
//! object shared across threads (its count negated), which inc changes atomically, as stock's `lean_inc_ref` does, and
//! dec leaves to the runtime's release, which frees it on its last reference. Every count read is an atomic monotonic
//! load, since another thread may change a shared count;
//! writes of a positive count stay plain, the owning thread's alone.
use lean_rt::ir::*;
use lean_rt::name::{NameKey, name_string};
use lean_rt::native::{NativeCtx, SLOT_WORDS, encode_image_slot_name, encode_name, encode_raw_name, encode_slot_name, EXTERNAL_FIELDS, EXTERNAL_FIELD_COUNT};
use lean_rt::layout;
use lean_rt::obj::*;
use lean_rt::views::IrDecl;
use lean_rt::prog::{Bi, builtin};
use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt::Write;

// Generated code tests the trap word through the context pointer itself.
const _: () = assert!(std::mem::offset_of!(NativeCtx, trapped) == 0);

// Offsets of `NativeCtx`'s other fields.
const TABLES: u32 = std::mem::offset_of!(NativeCtx, tables) as u32;
const CALL: u32 = std::mem::offset_of!(NativeCtx, call) as u32;
const APPLY: u32 = std::mem::offset_of!(NativeCtx, apply) as u32;
const CONSTANT: u32 = std::mem::offset_of!(NativeCtx, constant) as u32;
const PAP: u32 = std::mem::offset_of!(NativeCtx, pap) as u32;
const ALLOC_CTOR: u32 = std::mem::offset_of!(NativeCtx, alloc_ctor) as u32;
const FREE: u32 = std::mem::offset_of!(NativeCtx, free) as u32;
const FREE_CELL: u32 = std::mem::offset_of!(NativeCtx, free_cell) as u32;
const EXT_TAG: u32 = std::mem::offset_of!(NativeCtx, ext_tag) as u32;
const EXT_PROJ: u32 = std::mem::offset_of!(NativeCtx, ext_proj) as u32;
const EXT_SPROJ: u32 = std::mem::offset_of!(NativeCtx, ext_sproj) as u32;
const TRAP: u32 = std::mem::offset_of!(NativeCtx, trap) as u32;
const FIRST: u32 = std::mem::offset_of!(NativeCtx, first) as u32;
const NAME_NODE: u32 = std::mem::offset_of!(NativeCtx, name_node) as u32;
const NAME_CMP: u32 = std::mem::offset_of!(NativeCtx, name_cmp) as u32;
const NAME_EQ: u32 = std::mem::offset_of!(NativeCtx, name_eq) as u32;
const CELL_CONTEXT: u32 = std::mem::offset_of!(NativeCtx, cell_context) as u32;
const APP_DATA: u32 = std::mem::offset_of!(NativeCtx, app_data) as u32;
const HEADS: u32 = std::mem::offset_of!(NativeCtx, heads) as u32;
const BEATS: u32 = std::mem::offset_of!(NativeCtx, beats) as u32;
const EXPR_APP: u32 = std::mem::offset_of!(NativeCtx, expr_app) as u32;
const LIVE: u32 = std::mem::offset_of!(NativeCtx, live) as u32;
const POP_CHECK: u32 = std::mem::offset_of!(NativeCtx, pop_check) as u32;

/// Code for a runtime that checks reference counts (`rc-check`, [`lean_rt::native::CHECKED`]): the same code, inline
/// forms, counting and allocation included, with an object's liveness checked before native code changes its count,
/// reads or writes its header or fields, and at function entry.
const CHECKED: bool = lean_rt::native::CHECKED;

// The prelude's `lean_inc` and `lean_dec` read and write the count at the object's address.
const _: () = assert!(layout::RC == 0);

const MAX_SMALL_NAT: u64 = (usize::MAX >> 1) as u64;

/// A callee of the module.
struct Slot {
    name: O,
    /// The arguments of its full applications, when it has any (its stub's arity).
    arity: Option<usize>,
}

#[derive(Default)]
struct Slots {
    slots: Vec<Slot>,
    by_name: FxHashMap<NameKey, u32>,
}

impl Resolve for Slots {
    fn fun(&mut self, name: O) -> u32 {
        if let Some(&k) = self.by_name.get(&NameKey(name)) {
            return k;
        }
        let k = self.slots.len() as u32;
        self.slots.push(Slot { name, arity: None });
        self.by_name.insert(NameKey(name), k);
        k
    }
}

/// An operation native code runs inline in its common case, the function's call being the fallback.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Form {
    /// `Nat` and fixed-width operations on scalars, `Array` sizes and reads by index.
    Bi(Bi),
    PtrAddr,
    NameEq,
    StrEq,
    /// `String.Pos.Raw.next` and `get` (and their variants taking a proof) at an ASCII byte, and `atEnd`.
    StrNext,
    StrGet,
    StrAtEnd,
    RefGet,
    RefTake,
    /// `ST.Prim.Ref.put` into a cell of the current cell context, which takes the value as it is.
    RefPut,
    /// `ByteArray.size` and, with `string`, `String.utf8ByteSize`.
    BytesSize { string: bool },
    /// `ByteArray.get` (`usize`: `ByteArray.uget`) and, with `string`, `String.getUTF8Byte`: the byte at an index
    /// the caller's proof keeps within the bytes.
    ByteGet { string: bool, usize: bool },
    Push,
    Set { usize: bool },
    GetD { owned: bool },
    /// `UIntN.ofNat` of a small number.
    OfNat(u8),
    MixHash,
    /// A form that runs in place of a host replacement (`Bi::for_host`), as the interpreter runs it.
    Host(Bi),
}

impl Form {
    /// What the function must take owned or borrowed, by argument (`b` borrowed, `o` owned, `-` either), or `B` for
    /// every object argument borrowed: the loader checks it against the primitive's typed signature (`Rt::signature`;
    /// its declaration's for one not typed yet). Forms reading scalars only have no requirement.
    fn rule(self) -> Option<String> {
        if let Form::Host(bi) = self {
            return Some(format!("H:{bi:?}"));
        }
        Some(match self {
            Form::Bi(Bi::ArraySize | Bi::ArrayUSize | Bi::Get { .. }) | Form::PtrAddr | Form::NameEq | Form::StrEq
            | Form::StrNext | Form::StrGet | Form::StrAtEnd | Form::RefGet | Form::RefTake | Form::GetD { .. }
            | Form::BytesSize { .. } | Form::ByteGet { string: false, .. } => "B",
            Form::ByteGet { string: true, .. } => "bo-",
            Form::Push => "-oo",
            Form::RefPut => "--bo-",
            Form::Set { .. } => "-o-o",
            _ => return None,
        }.to_string())
    }
}

/// The inline form of a call of `name` on `nargs` arguments. The scalar forms are Lean core's functions of those names,
/// whatever implements them; the forms on objects mirror the runtime's primitives of the name, and the functions must
/// take their arguments as [`Form::rule`] says.
fn inline_form(name: &str, nargs: usize) -> Option<Form> {
    match name {
        "String.decEq" if nargs == 2 => return Some(Form::StrEq),
        "String.Pos.Raw.next" | "String.Internal.next" if nargs == 2 => return Some(Form::StrNext),
        "String.Pos.Raw.next'" | "String.Pos.next" if nargs == 3 => return Some(Form::StrNext),
        "String.Pos.Raw.get" | "String.Internal.get" if nargs == 2 => return Some(Form::StrGet),
        "String.Pos.Raw.get'" if nargs == 3 => return Some(Form::StrGet),
        "String.Pos.Raw.atEnd" | "String.Internal.atEnd" if nargs == 2 => return Some(Form::StrAtEnd),
        "ByteArray.size" if nargs == 1 => return Some(Form::BytesSize { string: false }),
        "String.utf8ByteSize" if nargs == 1 => return Some(Form::BytesSize { string: true }),
        "ByteArray.get" if nargs == 3 => return Some(Form::ByteGet { string: false, usize: false }),
        "ByteArray.uget" if nargs == 3 => return Some(Form::ByteGet { string: false, usize: true }),
        "String.getUTF8Byte" if nargs == 3 => return Some(Form::ByteGet { string: true, usize: false }),
        "UInt8.ofNat" | "UInt16.ofNat" | "UInt32.ofNat" | "UInt64.ofNat" | "USize.ofNat" if nargs == 1 => {
            let bits = match name { "UInt8.ofNat" => 8, "UInt16.ofNat" => 16, "UInt32.ofNat" => 32, _ => 64 };
            return Some(Form::OfNat(bits));
        }
        _ => {}
    }
    let bi = builtin(name)?;
    Some(match bi {
        Bi::NatAdd | Bi::NatSub | Bi::NatMul | Bi::NatDiv | Bi::NatMod | Bi::NatEq | Bi::NatLt | Bi::NatLe if nargs == 2 => Form::Bi(bi),
        Bi::Add(_) | Bi::Sub(_) | Bi::Mul(_) | Bi::Land(_) | Bi::Lor(_) | Bi::Xor(_) | Bi::Shl(_) | Bi::Shr(_)
        | Bi::Eq(_) | Bi::Lt(_) | Bi::Le(_) if nargs == 2 => Form::Bi(bi),
        Bi::ToNat(_) | Bi::Trunc(_) if nargs == 1 => Form::Bi(bi),
        Bi::ArraySize | Bi::ArrayUSize if nargs == 2 => Form::Bi(bi),
        Bi::Get { .. } if nargs >= 3 => Form::Bi(bi),
        Bi::PtrAddr if nargs == 2 => Form::PtrAddr,
        Bi::NameEq if nargs == 2 => Form::NameEq,
        Bi::RefGet if nargs == 4 => Form::RefGet,
        Bi::RefTake if nargs == 4 => Form::RefTake,
        Bi::RefPut if nargs == 5 => Form::RefPut,
        Bi::Push if nargs == 3 => Form::Push,
        Bi::Set { usize } if nargs >= 4 => Form::Set { usize },
        Bi::GetD { owned } if nargs == 4 => Form::GetD { owned },
        Bi::MixHash if nargs == 2 => Form::MixHash,
        Bi::ExprData if nargs == 1 => Form::Host(bi),
        Bi::ExprMkAppData | Bi::ExprApp | Bi::NameStr | Bi::NameNum | Bi::NameLt | Bi::NameCmp if nargs == 2 => Form::Host(bi),
        _ => return None,
    })
}

struct Lits {
    items: Vec<(u64, String)>,
    by_text: FxHashMap<(u64, String), u32>,
}

impl Lits {
    fn get(&mut self, kind: u64, s: String) -> u32 {
        if let Some(&j) = self.by_text.get(&(kind, s.clone())) {
            return j;
        }
        let j = self.items.len() as u32;
        self.items.push((kind, s.clone()));
        self.by_text.insert((kind, s), j);
        j
    }
}

/// An LLVM string constant's body.
fn bytes_lit(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len());
    for &c in b {
        if c.is_ascii_graphic() && c != b'"' && c != b'\\' || c == b' ' {
            s.push(c as char);
        } else {
            let _ = write!(s, "\\{c:02X}");
        }
    }
    s
}

struct Fun<'a> {
    out: String,
    tmp: u32,
    label: u32,
    code: &'a Code,
    /// This function's position in the module, which names its globals.
    fi: usize,
    /// The slots of the functions called directly, with the callee's symbol ([`direct_symbol`]) and arity.
    direct: &'a FxHashMap<u32, (String, usize)>,
    /// This function's slot, for calls of itself.
    me: u32,
    name: String,
    nparams: usize,
    nslots: usize,
    slots: &'a [Slot],
    lits: &'a mut Lits,
    prims: &'a mut Vec<(String, String)>,
    /// The words of the argument buffer runtime calls take.
    buf: usize,
    /// Where the module's IR image is mapped, and its size.
    image: (usize, usize),
    /// The variables an enclosing `case` read the tag of as objects of a type the host never represents: their
    /// projections read their fields.
    plain: Vec<u32>,
    /// Whether a call's null object result reaches the `nullres` block: a trap's result, or one that is no object.
    null: bool,
}

impl Fun<'_> {
    fn t(&mut self) -> String {
        self.tmp += 1;
        format!("%t{}", self.tmp)
    }
    fn l(&mut self) -> String {
        self.label += 1;
        format!("l{}", self.label)
    }
    fn line(&mut self, s: &str) {
        self.out.push_str("  ");
        self.out.push_str(s);
        self.out.push('\n');
    }
    fn begin(&mut self, label: &str) {
        let _ = writeln!(self.out, "{label}:");
    }
    fn rd(&mut self, x: u32) -> String {
        let t = self.t();
        self.line(&format!("{t} = load i64, ptr %v{x}"));
        t
    }
    fn arg(&mut self, a: &Arg) -> String {
        match a {
            Arg::Var(x) => self.rd(*x),
            Arg::Erased => "1".into(),
        }
    }
    fn wr(&mut self, x: u32, v: &str) {
        self.line(&format!("store i64 {v}, ptr %v{x}"));
    }
    /// The address of byte `off` of object `o`.
    fn at(&mut self, o: &str, off: u64) -> String {
        let p = self.t();
        self.line(&format!("{p} = inttoptr i64 {o} to ptr"));
        if off == 0 {
            return p;
        }
        let q = self.t();
        self.line(&format!("{q} = getelementptr i8, ptr {p}, i64 {off}"));
        q
    }
    fn load(&mut self, ty: &str, o: &str, off: u64) -> String {
        let p = self.at(o, off);
        let v = self.t();
        self.line(&format!("{v} = load {ty}, ptr {p}"));
        if ty == "i64" {
            return v;
        }
        let w = self.t();
        self.line(&format!("{w} = zext {ty} {v} to i64"));
        w
    }
    /// The signed reference count of object `o`, which another thread may update.
    fn load_rc(&mut self, o: &str) -> String {
        let p = self.at(o, layout::RC);
        let v = self.t();
        self.line(&format!("{v} = load atomic i32, ptr {p} monotonic, align 4"));
        v
    }
    fn store(&mut self, ty: &str, o: &str, off: u64, v: &str) {
        let p = self.at(o, off);
        let v = if ty == "i64" { v.to_string() } else {
            let w = self.t();
            self.line(&format!("{w} = trunc i64 {v} to {ty}"));
            w
        };
        self.line(&format!("store {ty} {v}, ptr {p}"));
    }
    /// The runtime entry point at `off` of the context.
    fn rt_fn(&mut self, off: u32) -> String {
        let p = self.t();
        self.line(&format!("{p} = getelementptr i8, ptr %ctx, i64 {off}"));
        let f = self.t();
        self.line(&format!("{f} = load ptr, ptr {p}"));
        f
    }
    /// Continue only when the call that gave `r` raised no trap: a call with an object result (`obj`) gives null after
    /// one (a trap returns 0, and no object or boxed scalar is 0), any other sets the context's flag.
    fn check_result(&mut self, r: &str, obj: bool) {
        if !obj { return self.check(); }
        let c = self.t();
        self.line(&format!("{c} = icmp eq i64 {r}, 0"));
        let ok = self.l();
        self.line(&format!("br i1 {c}, label %nullres, label %{ok}, !prof !0"));
        self.null = true;
        self.begin(&ok);
    }
    /// Continue only when no trap was raised.
    fn check(&mut self) {
        let p = self.t();
        self.line(&format!("{p} = load i64, ptr %ctx"));
        let c = self.t();
        self.line(&format!("{c} = icmp ne i64 {p}, 0"));
        let ok = self.l();
        self.line(&format!("br i1 {c}, label %trap, label %{ok}, !prof !0"));
        self.begin(&ok);
    }
    /// The word `i` of the module's table.
    fn table(&mut self, i: usize) -> String {
        let tab = self.t();
        self.line(&format!("{tab} = call ptr @lean_table(ptr %ctx)"));
        let p = self.t();
        self.line(&format!("{p} = getelementptr i64, ptr {tab}, i64 {i}"));
        p
    }
    /// A call of the runtime's function `name` (one of [`COLD`]) on `args`, through its thunk.
    fn cold(&mut self, name: &str, ret: &str, args: &str) -> Option<String> {
        let sep = if args.is_empty() { "" } else { ", " };
        if ret == "void" {
            self.line(&format!("call preserve_mostcc void @cold.{name}(ptr %ctx{sep}{args})"));
            return None;
        }
        let r = self.t();
        self.line(&format!("{r} = call preserve_mostcc {ret} @cold.{name}(ptr %ctx{sep}{args})"));
        Some(r)
    }
    /// Store `vs` in the argument buffer.
    fn fill_buf(&mut self, vs: &[String]) {
        self.buf = self.buf.max(vs.len().max(1));
        for (i, v) in vs.iter().enumerate() {
            let p = self.t();
            self.line(&format!("{p} = getelementptr i64, ptr %buf, i64 {i}"));
            self.line(&format!("store i64 {v}, ptr {p}"));
        }
    }
    fn is_scalar(&mut self, o: &str) -> String {
        let a = self.t();
        self.line(&format!("{a} = and i64 {o}, 1"));
        let c = self.t();
        self.line(&format!("{c} = icmp ne i64 {a}, 0"));
        c
    }
    fn bx(&mut self, v: &str) -> String {
        let a = self.t();
        self.line(&format!("{a} = shl i64 {v}, 1"));
        let b = self.t();
        self.line(&format!("{b} = or i64 {a}, 1"));
        b
    }
    fn unbx(&mut self, v: &str) -> String {
        let a = self.t();
        self.line(&format!("{a} = lshr i64 {v}, 1"));
        a
    }
    fn inc_n(&mut self, o: &str, n: u32) {
        self.live(o);
        self.line(&format!("call void @lean_inc(i64 {o}, i32 {n})"));
    }
    fn dec(&mut self, o: &str) {
        self.live(o);
        self.line(&format!("call void @lean_dec(ptr %ctx, i64 {o})"));
    }
    /// With [`CHECKED`], that `o` (an object or a scalar) is not freed.
    fn live(&mut self, o: &str) {
        if CHECKED {
            let f = self.rt_fn(LIVE);
            self.line(&format!("call void {f}(i64 {o})"));
        }
    }
    /// A value of type `ty` from either of two branches.
    fn phi(&mut self, a: (&str, &str), b: (&str, &str)) -> String {
        let r = self.t();
        self.line(&format!("{r} = phi i64 [ {}, %{} ], [ {}, %{} ]", a.0, a.1, b.0, b.1));
        r
    }
    /// The current block's label, for a `phi`: the last label begun.
    fn cur(&self) -> String {
        let start = self.out.rfind(":\n").expect("a block");
        let line = self.out[..start].rfind('\n').map_or(0, |i| i + 1);
        self.out[line..start].to_string()
    }
    /// `proj[i] o`, the host's for an external object: the field an `EXTERNAL_FIELDS` object carries, else the host's
    /// answer.
    fn proj(&mut self, o: &str, i: u32) -> String {
        self.live(o);
        let tg = self.load("i8", o, layout::TAG);
        let c = self.t();
        self.line(&format!("{c} = icmp eq i64 {tg}, {EXTERNAL}"));
        let (ext, own, done) = (self.l(), self.l(), self.l());
        self.line(&format!("br i1 {c}, label %{ext}, label %{own}, !prof !0"));
        self.begin(&ext);
        let carried = if (i as usize) < EXTERNAL_FIELD_COUNT {
            let (check, got, ask) = (self.l(), self.l(), self.l());
            let other = self.load("i8", o, layout::OTHER);
            let f = self.t();
            self.line(&format!("{f} = icmp eq i64 {other}, {EXTERNAL_FIELDS}"));
            self.line(&format!("br i1 {f}, label %{check}, label %{ask}, !prof !2"));
            self.begin(&check);
            let w = self.load("i64", o, layout::EXTERNAL_FIELDS + 8 * i as u64);
            let known = self.t();
            self.line(&format!("{known} = icmp ne i64 {w}, 0"));
            self.line(&format!("br i1 {known}, label %{got}, label %{ask}, !prof !2"));
            self.begin(&got);
            self.line(&format!("br label %{done}"));
            self.begin(&ask);
            Some((w, got))
        } else {
            None
        };
        let ve = self.cold("ext_proj", "i64", &format!("i64 {o}, i64 {i}")).unwrap();
        self.check();
        let ext_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&own);
        let vo = self.load("i64", o, layout::ctor_word(i as u64));
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        match carried {
            None => self.phi((&ve, &ext_end), (&vo, &own)),
            Some((w, got)) => {
                let r = self.t();
                self.line(&format!("{r} = phi i64 [ {ve}, %{ext_end} ], [ {vo}, %{own} ], [ {w}, %{got} ]"));
                r
            }
        }
    }
    /// The constructor tag of a value of a type the host never represents (none of [`HOST_CASED`]): the object's
    /// own, or the boxed scalar's.
    fn plain_tag(&mut self, v: &str) -> String {
        self.live(v);
        let s = self.is_scalar(v);
        let (sc, ob, done) = (self.l(), self.l(), self.l());
        self.line(&format!("br i1 {s}, label %{sc}, label %{ob}"));
        self.begin(&sc);
        let ts = self.unbx(v);
        self.line(&format!("br label %{done}"));
        self.begin(&ob);
        let tg = self.load("i8", v, layout::TAG);
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        self.phi((&ts, &sc), (&tg, &ob))
    }
    /// The constructor tag of a value of an object type, the host's for an external object.
    fn obj_tag(&mut self, v: &str) -> String {
        self.live(v);
        let s = self.is_scalar(v);
        let (sc, ob, ext, done) = (self.l(), self.l(), self.l(), self.l());
        self.line(&format!("br i1 {s}, label %{sc}, label %{ob}"));
        self.begin(&sc);
        let ts = self.unbx(v);
        self.line(&format!("br label %{done}"));
        self.begin(&ob);
        let tg = self.load("i8", v, layout::TAG);
        let c = self.t();
        self.line(&format!("{c} = icmp eq i64 {tg}, {EXTERNAL}"));
        let ob_end = self.l();
        self.line(&format!("br i1 {c}, label %{ext}, label %{ob_end}, !prof !0"));
        self.begin(&ext);
        // An `EXTERNAL_FIELDS` object carries its tag plus one, 0 when the host is to be asked.
        let (check, got, ask) = (self.l(), self.l(), self.l());
        let other = self.load("i8", v, layout::OTHER);
        let fc = self.t();
        self.line(&format!("{fc} = icmp eq i64 {other}, {EXTERNAL_FIELDS}"));
        self.line(&format!("br i1 {fc}, label %{check}, label %{ask}, !prof !2"));
        self.begin(&check);
        let w = self.load("i64", v, layout::EXTERNAL_TAG);
        let known = self.t();
        self.line(&format!("{known} = icmp ne i64 {w}, 0"));
        self.line(&format!("br i1 {known}, label %{got}, label %{ask}, !prof !2"));
        self.begin(&got);
        let tc = self.t();
        self.line(&format!("{tc} = sub i64 {w}, 1"));
        self.line(&format!("br label %{done}"));
        self.begin(&ask);
        let te = self.cold("ext_tag", "i64", &format!("i64 {v}")).unwrap();
        self.check();
        let ext_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&ob_end);
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        let r = self.t();
        self.line(&format!("{r} = phi i64 [ {ts}, %{sc} ], [ {te}, %{ext_end} ], [ {tg}, %{ob_end} ], [ {tc}, %{got} ]"));
        r
    }
    /// Raise a trap with message `msg` and return.
    fn trap(&mut self, msg: &str) {
        self.tmp += 1;
        let g = format!("@msg.{}.{}", self.fi, self.tmp);
        self.cold("trap", "void", &format!("ptr {g}, i64 {}", msg.len()));
        self.line("ret i64 0");
        MSGS.with(|m| m.borrow_mut().push((g, msg.as_bytes().to_vec())));
    }
    /// A constructor object, its header set and its scalar area zeroed, as `obj::alloc_ctor` makes it: a small one from
    /// the thread's free list when it has a cell (`obj::small_lists`), else from the runtime.
    fn alloc_ctor(&mut self, tag: u32, objs: u32, scalars: u32) -> String {
        let sz = (8 + 8 * objs as u64 + scalars as u64 + 7) & !7;
        if sz > lean_rt::obj::SMALL_BYTES as u64 {
            let f = self.rt_fn(ALLOC_CTOR);
            let o = self.t();
            self.line(&format!("{o} = call i64 {f}(i64 {tag}, i64 {objs}, i64 {scalars})"));
            return o;
        }
        let hp = self.t();
        self.line(&format!("{hp} = getelementptr i8, ptr %ctx, i64 {HEADS}"));
        let heads = self.t();
        self.line(&format!("{heads} = load ptr, ptr {hp}"));
        let list = self.t();
        self.line(&format!("{list} = getelementptr ptr, ptr {heads}, i64 {}", sz / 8));
        let cell = self.t();
        self.line(&format!("{cell} = load ptr, ptr {list}"));
        let none = self.t();
        self.line(&format!("{none} = icmp eq ptr {cell}, null"));
        let (fast, slow, done) = (self.l(), self.l(), self.l());
        self.line(&format!("br i1 {none}, label %{slow}, label %{fast}, !prof !0"));
        self.begin(&fast);
        if lean_rt::native::HEAP_CHECK {
            let f = self.rt_fn(POP_CHECK);
            let w = self.t();
            self.line(&format!("{w} = ptrtoint ptr {cell} to i64"));
            self.line(&format!("call void {f}(i64 {w}, i64 {})", sz / 8));
        }
        let next = self.t();
        self.line(&format!("{next} = load ptr, ptr {cell}"));
        self.line(&format!("store ptr {next}, ptr {list}"));
        let bp = self.t();
        self.line(&format!("{bp} = getelementptr i8, ptr %ctx, i64 {BEATS}"));
        let beats = self.t();
        self.line(&format!("{beats} = load ptr, ptr {bp}"));
        let b = self.t();
        self.line(&format!("{b} = load i64, ptr {beats}"));
        let b1 = self.t();
        self.line(&format!("{b1} = add i64 {b}, 1"));
        self.line(&format!("store i64 {b1}, ptr {beats}"));
        // The header: count 1, byte size, object fields, tag.
        let header = layout::header_word(1, sz as u16, objs as u8, tag as u8);
        self.line(&format!("store i64 {}, ptr {cell}", header as i64));
        for w in (1 + objs as u64)..(sz / 8) {
            let p = self.t();
            self.line(&format!("{p} = getelementptr i64, ptr {cell}, i64 {w}"));
            self.line(&format!("store i64 0, ptr {p}"));
        }
        let o_fast = self.t();
        self.line(&format!("{o_fast} = ptrtoint ptr {cell} to i64"));
        self.line(&format!("br label %{done}"));
        self.begin(&slow);
        let o_slow = self.cold("alloc_ctor", "i64", &format!("i64 {tag}, i64 {objs}, i64 {scalars}")).unwrap();
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        self.phi((&o_fast, &fast), (&o_slow, &slow))
    }

    /// A call of slot `k` on argument words `vs`, through the table.
    fn call_slot(&mut self, k: u32, vs: &[String], tail: bool) -> String {
        self.call_slot_as(k, vs, tail, false)
    }

    /// [`Self::call_slot`] of a callee whose result is an object when `obj` (its trap shows in the result).
    fn call_slot_as(&mut self, k: u32, vs: &[String], tail: bool, obj: bool) -> String {
        if let Some((sym, nparams)) = self.direct.get(&k)
            && *nparams == vs.len()
        {
            let r = self.t();
            let args: Vec<String> = std::iter::once("ptr %ctx".to_string()).chain(vs.iter().map(|v| format!("i64 {v}"))).collect();
            self.line(&format!("{r} = {}call tailcc i64 {sym}({})", if tail { "tail " } else { "" }, args.join(", ")));
            if !tail {
                self.check_result(&r, obj);
            }
            return r;
        }
        // A primitive callee (`lean_rt::native::PRIM_BIT`, set when its stub first ran) is called through the
        // runtime here, without its stub.
        let wp = self.table(SLOT_WORDS * k as usize + 1);
        let w = self.t();
        self.line(&format!("{w} = load i64, ptr {wp}"));
        let bit = self.t();
        self.line(&format!("{bit} = icmp slt i64 {w}, 0"));
        let (prim, code) = (self.l(), self.l());
        self.line(&format!("br i1 {bit}, label %{prim}, label %{code}"));
        self.begin(&prim);
        let fid = self.t();
        self.line(&format!("{fid} = and i64 {w}, {}", !lean_rt::native::PRIM_BIT as i64));
        let fid1 = self.t();
        self.line(&format!("{fid1} = sub i64 {fid}, 1"));
        self.fill_buf(vs);
        let cf = self.rt_fn(CALL);
        let rp = self.t();
        self.line(&format!("{rp} = call i64 {cf}(ptr %ctx, i64 {fid1}, ptr %buf, i64 {})", vs.len()));
        let prim_end = if tail {
            self.line(&format!("ret i64 {rp}"));
            None
        } else {
            self.check_result(&rp, obj);
            let e = self.cur();
            Some(e)
        };
        let join = self.l();
        if prim_end.is_some() {
            self.line(&format!("br label %{join}"));
        }
        self.begin(&code);
        let p = self.table(SLOT_WORDS * k as usize);
        let f = self.t();
        self.line(&format!("{f} = load ptr, ptr {p}"));
        let r = self.t();
        let args: Vec<String> = std::iter::once("ptr %ctx".to_string()).chain(vs.iter().map(|v| format!("i64 {v}"))).collect();
        self.line(&format!("{r} = {}call tailcc i64 {f}({})", if tail { "tail " } else { "" }, args.join(", ")));
        let Some(prim_end) = prim_end else { return r };
        self.check_result(&r, obj);
        let code_end = self.cur();
        self.line(&format!("br label %{join}"));
        self.begin(&join);
        self.phi((&rp, &prim_end), (&r, &code_end))
    }

    /// The value of the nullary function of slot `k`.
    fn constant(&mut self, k: u32) -> String {
        let slot = self.table(SLOT_WORDS * k as usize);
        let rp = self.table(SLOT_WORDS * k as usize + 3);
        let ready = self.t();
        self.line(&format!("{ready} = load i64, ptr {rp}"));
        let c = self.t();
        self.line(&format!("{c} = icmp ne i64 {ready}, 0"));
        let (hit, miss, done) = (self.l(), self.l(), self.l());
        self.line(&format!("br i1 {c}, label %{hit}, label %{miss}"));
        self.begin(&hit);
        let vp = self.table(SLOT_WORDS * k as usize + 2);
        let vh = self.t();
        self.line(&format!("{vh} = load i64, ptr {vp}"));
        self.line(&format!("br label %{done}"));
        self.begin(&miss);
        let vm = self.cold("constant", "i64", &format!("ptr {slot}, ptr @slot.name.{k}")).unwrap();
        self.check();
        let miss_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        self.phi((&vh, &hit), (&vm, &miss_end))
    }

    /// An inline form on argument words `vs`, calling slot `k` where it does not apply.
    fn inline(&mut self, bi: Bi, k: u32, vs: &[String]) -> String {
        let mask = |bits: u8| if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
        let bin = |me: &mut Self, op: &str, bits: u8| {
            let r = me.t();
            me.line(&format!("{r} = {op} i64 {}, {}", vs[0], vs[1]));
            if bits == 64 { r } else {
                let m = me.t();
                me.line(&format!("{m} = and i64 {r}, {}", mask(bits)));
                m
            }
        };
        let cmp = |me: &mut Self, pred: &str| {
            let c = me.t();
            me.line(&format!("{c} = icmp {pred} i64 {}, {}", vs[0], vs[1]));
            let r = me.t();
            me.line(&format!("{r} = zext i1 {c} to i64"));
            r
        };
        match bi {
            Bi::Add(b) => bin(self, "add", b),
            Bi::Sub(b) => bin(self, "sub", b),
            Bi::Mul(b) => bin(self, "mul", b),
            Bi::Land(b) => bin(self, "and", b),
            Bi::Lor(b) => bin(self, "or", b),
            Bi::Xor(b) => bin(self, "xor", b),
            Bi::Shl(b) | Bi::Shr(b) => {
                let s = self.t();
                self.line(&format!("{s} = urem i64 {}, {b}", vs[1]));
                let r = self.t();
                self.line(&format!("{r} = {} i64 {}, {s}", if matches!(bi, Bi::Shl(_)) { "shl" } else { "lshr" }, vs[0]));
                if b == 64 { r } else {
                    let m = self.t();
                    self.line(&format!("{m} = and i64 {r}, {}", mask(b)));
                    m
                }
            }
            Bi::Eq(_) => cmp(self, "eq"),
            Bi::Lt(_) => cmp(self, "ult"),
            Bi::Le(_) => cmp(self, "ule"),
            Bi::Trunc(b) => {
                if b == 64 { vs[0].clone() } else {
                    let m = self.t();
                    self.line(&format!("{m} = and i64 {}, {}", vs[0], mask(b)));
                    m
                }
            }
            Bi::ArraySize | Bi::ArrayUSize => {
                self.checked_array(&vs[1]);
                let n = self.load("i64", &vs[1], layout::ARRAY_SIZE);
                if bi == Bi::ArraySize { self.bx(&n) } else { n }
            }
            Bi::Get { owned, usize } => {
                self.checked_array(&vs[1]);
                let i = if usize { vs[2].clone() } else { self.unbx(&vs[2]) };
                let off = self.t();
                self.line(&format!("{off} = shl i64 {i}, 3"));
                let base = self.at(&vs[1], layout::ARRAY_DATA);
                let p = self.t();
                self.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
                let x = self.t();
                self.line(&format!("{x} = load i64, ptr {p}"));
                if owned { self.inc_n(&x, 1); }
                x
            }
            _ => {
                // Forms with a fallback: the common case in `fast`, else the primitive.
                let (fast, slow, done) = (self.l(), self.l(), self.l());
                // Fast paths read scalars only, so that the primitive's ownership of its arguments does not matter.
                let cond = match bi {
                    Bi::ToNat(_) => {
                        let c = self.t();
                        self.line(&format!("{c} = icmp ule i64 {}, {MAX_SMALL_NAT}", vs[0]));
                        c
                    }
                    _ => {
                        let a = self.t();
                        self.line(&format!("{a} = and i64 {}, {}", vs[0], vs[1]));
                        self.is_scalar(&a)
                    }
                };
                self.line(&format!("br i1 {cond}, label %{fast}, label %{slow}"));
                self.begin(&fast);
                let (x, y) = if matches!(bi, Bi::ToNat(_) | Bi::NatEq) { (String::new(), String::new()) } else {
                    (self.unbx(&vs[0]), self.unbx(&vs[1]))
                };
                // A result that may not be small branches to `slow` too.
                let v = match bi {
                    Bi::NatEq => {
                        let c = self.t();
                        self.line(&format!("{c} = icmp eq i64 {}, {}", vs[0], vs[1]));
                        let r = self.t();
                        self.line(&format!("{r} = zext i1 {c} to i64"));
                        r
                    }
                    Bi::NatLt | Bi::NatLe => {
                        let c = self.t();
                        self.line(&format!("{c} = icmp {} i64 {x}, {y}", if bi == Bi::NatLt { "ult" } else { "ule" }));
                        let r = self.t();
                        self.line(&format!("{r} = zext i1 {c} to i64"));
                        r
                    }
                    Bi::NatSub => {
                        let c = self.t();
                        self.line(&format!("{c} = icmp ugt i64 {x}, {y}"));
                        let d = self.t();
                        self.line(&format!("{d} = sub i64 {x}, {y}"));
                        let r = self.t();
                        self.line(&format!("{r} = select i1 {c}, i64 {d}, i64 0"));
                        self.bx(&r)
                    }
                    Bi::NatDiv | Bi::NatMod => {
                        let z = self.t();
                        self.line(&format!("{z} = icmp eq i64 {y}, 0"));
                        // Divide by 1 where the divisor is 0, so as not to trap; the result is then chosen.
                        let d = self.t();
                        self.line(&format!("{d} = select i1 {z}, i64 1, i64 {y}"));
                        let q = self.t();
                        self.line(&format!("{q} = {} i64 {x}, {d}", if bi == Bi::NatDiv { "udiv" } else { "urem" }));
                        let r = self.t();
                        self.line(&format!("{r} = select i1 {z}, i64 {}, i64 {q}", if bi == Bi::NatDiv { "0".to_string() } else { x.clone() }));
                        self.bx(&r)
                    }
                    Bi::NatAdd | Bi::NatMul => {
                        let r = self.t();
                        let o = self.t();
                        let w = self.t();
                        let op = if bi == Bi::NatAdd { "uadd" } else { "umul" };
                        self.line(&format!("{w} = call {{ i64, i1 }} @llvm.{op}.with.overflow.i64(i64 {x}, i64 {y})"));
                        self.line(&format!("{r} = extractvalue {{ i64, i1 }} {w}, 0"));
                        self.line(&format!("{o} = extractvalue {{ i64, i1 }} {w}, 1"));
                        let big = self.t();
                        self.line(&format!("{big} = icmp ugt i64 {r}, {MAX_SMALL_NAT}"));
                        let bad = self.t();
                        self.line(&format!("{bad} = or i1 {o}, {big}"));
                        let fit = self.l();
                        self.line(&format!("br i1 {bad}, label %{slow}, label %{fit}"));
                        self.begin(&fit);
                        self.bx(&r)
                    }
                    Bi::ToNat(_) => self.bx(&vs[0]),
                    _ => unreachable!("{bi:?}"),
                };
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                self.phi((&v, &fast_end), (&s, &slow_end))
            }
        }
    }

    /// An inline form on objects (or `mixHash`) on argument words `vs`, calling slot `k` where it does not apply.
    fn inline_obj(&mut self, form: Form, k: u32, vs: &[String]) -> String {
        match form {
            Form::Push | Form::Set { .. } => self.checked_array(&vs[1]),
            Form::GetD { .. } => self.checked_array(&vs[2]),
            _ => {}
        }
        match form {
            Form::PtrAddr => return vs[1].clone(),
            Form::BytesSize { string } => {
                // `lean_byte_array_size`, `lean_string_utf8_byte_size`: the size field, a string's without its
                // terminator.
                let n = self.load("i64", &vs[0], if string { layout::STRING_SIZE } else { layout::ARRAY_SIZE });
                let size = if string {
                    let m = self.t();
                    self.line(&format!("{m} = sub i64 {n}, 1"));
                    m
                } else {
                    n
                };
                return self.bx(&size);
            }
            Form::ByteGet { string, usize } => {
                // `lean_byte_array_fget`, `lean_byte_array_uget`, `lean_string_get_byte_fast`: the byte at the index,
                // which the caller's proof keeps within the bytes; a boxed index that is not a small number goes to
                // the runtime.
                let (b, p) = (&vs[0], &vs[1]);
                let data = if string { layout::STRING_DATA } else { layout::ARRAY_DATA };
                if usize {
                    let base = self.at(b, data);
                    let q = self.t();
                    self.line(&format!("{q} = getelementptr i8, ptr {base}, i64 {p}"));
                    let c8 = self.t();
                    self.line(&format!("{c8} = load i8, ptr {q}"));
                    let c = self.t();
                    self.line(&format!("{c} = zext i8 {c8} to i64"));
                    return c;
                }
                let (fast, slow, done) = (self.l(), self.l(), self.l());
                let small = self.is_scalar(p);
                self.line(&format!("br i1 {small}, label %{fast}, label %{slow}"));
                self.begin(&fast);
                let i = self.unbx(p);
                let base = self.at(b, data);
                let q = self.t();
                self.line(&format!("{q} = getelementptr i8, ptr {base}, i64 {i}"));
                let c8 = self.t();
                self.line(&format!("{c8} = load i8, ptr {q}"));
                let c = self.t();
                self.line(&format!("{c} = zext i8 {c8} to i64"));
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let r = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&c, &fast), (&r, &slow_end));
            }
            Form::StrAtEnd => {
                // `lean_string_utf8_at_end`: a position past the bytes; one that is not a small number is.
                let (s, p) = (&vs[0], &vs[1]);
                let small = self.is_scalar(p);
                let i = self.unbx(p);
                let n = self.load("i64", s, layout::STRING_SIZE);
                let len = self.t();
                self.line(&format!("{len} = sub i64 {n}, 1"));
                let past = self.t();
                self.line(&format!("{past} = icmp uge i64 {i}, {len}"));
                let r = self.t();
                self.line(&format!("{r} = select i1 {small}, i1 {past}, i1 true"));
                let v = self.t();
                self.line(&format!("{v} = zext i1 {r} to i64"));
                return v;
            }
            Form::StrNext | Form::StrGet => {
                // `lean_string_utf8_next` and `lean_string_utf8_get` at a small position of an ASCII byte; elsewhere
                // the runtime.
                let (s, p) = (&vs[0], &vs[1]);
                let (inside, byte, slow, done) = (self.l(), self.l(), self.l(), self.l());
                let small = self.is_scalar(p);
                self.line(&format!("br i1 {small}, label %{inside}, label %{slow}"));
                self.begin(&inside);
                let i = self.unbx(p);
                let n = self.load("i64", s, layout::STRING_SIZE);
                let len = self.t();
                self.line(&format!("{len} = sub i64 {n}, 1"));
                let within = self.t();
                self.line(&format!("{within} = icmp ult i64 {i}, {len}"));
                self.line(&format!("br i1 {within}, label %{byte}, label %{slow}"));
                self.begin(&byte);
                let bytes = self.at(s, layout::STRING_DATA);
                let q = self.t();
                self.line(&format!("{q} = getelementptr i8, ptr {bytes}, i64 {i}"));
                let c8 = self.t();
                self.line(&format!("{c8} = load i8, ptr {q}"));
                let c = self.t();
                self.line(&format!("{c} = zext i8 {c8} to i64"));
                let ascii = self.t();
                self.line(&format!("{ascii} = icmp ult i64 {c}, 128"));
                let v = if form == Form::StrNext {
                    let j = self.t();
                    self.line(&format!("{j} = add i64 {i}, 1"));
                    self.bx(&j)
                } else {
                    c.clone()
                };
                self.line(&format!("br i1 {ascii}, label %{done}, label %{slow}"));
                self.begin(&slow);
                let r = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&v, &byte), (&r, &slow_end));
            }
            Form::StrEq => {
                // `lean_string_eq`: the same object, else strings of the same size and bytes.
                let (a, b) = (&vs[0], &vs[1]);
                let (sizes, bytes, done) = (self.l(), self.l(), self.l());
                let entry = self.cur();
                let same = self.t();
                self.line(&format!("{same} = icmp eq i64 {a}, {b}"));
                self.line(&format!("br i1 {same}, label %{done}, label %{sizes}"));
                self.begin(&sizes);
                let na = self.load("i64", a, layout::STRING_SIZE);
                let nb = self.load("i64", b, layout::STRING_SIZE);
                let equal = self.t();
                self.line(&format!("{equal} = icmp eq i64 {na}, {nb}"));
                self.line(&format!("br i1 {equal}, label %{bytes}, label %{done}"));
                self.begin(&bytes);
                let pa = self.at(a, layout::STRING_DATA);
                let pb = self.at(b, layout::STRING_DATA);
                let c = self.t();
                self.line(&format!("{c} = call i32 @memcmp(ptr {pa}, ptr {pb}, i64 {na})"));
                let z = self.t();
                self.line(&format!("{z} = icmp eq i32 {c}, 0"));
                let r = self.t();
                self.line(&format!("{r} = zext i1 {z} to i64"));
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let v = self.t();
                self.line(&format!("{v} = phi i64 [ 1, %{entry} ], [ 0, %{sizes} ], [ {r}, %{bytes} ]"));
                return v;
            }
            Form::NameEq => {
                // `lean_name_eq`: the same object, else two names of the same cached hash compared by the runtime.
                let (a, b) = (&vs[0], &vs[1]);
                let (objects, hashes, call, done) = (self.l(), self.l(), self.l(), self.l());
                let entry = self.cur();
                let same = self.t();
                self.line(&format!("{same} = icmp eq i64 {a}, {b}"));
                self.line(&format!("br i1 {same}, label %{done}, label %{objects}"));
                self.begin(&objects);
                let either = self.t();
                self.line(&format!("{either} = or i64 {a}, {b}"));
                let scalar = self.is_scalar(&either);
                self.line(&format!("br i1 {scalar}, label %{done}, label %{hashes}"));
                self.begin(&hashes);
                let ha = self.load("i64", a, layout::ctor_scalar(2, 0));
                let hb = self.load("i64", b, layout::ctor_scalar(2, 0));
                let equal = self.t();
                self.line(&format!("{equal} = icmp eq i64 {ha}, {hb}"));
                self.line(&format!("br i1 {equal}, label %{call}, label %{done}"));
                self.begin(&call);
                let f = self.rt_fn(NAME_EQ);
                let r = self.t();
                self.line(&format!("{r} = call i64 {f}(i64 {a}, i64 {b})"));
                let call_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let v = self.t();
                self.line(&format!("{v} = phi i64 [ 1, %{entry} ], [ 0, %{objects} ], [ 0, %{hashes} ], [ {r}, %{call_end} ]"));
                return v;
            }
            Form::MixHash => {
                // `lean_uint64_mix_hash`.
                let m = 0xc6a4a7935bd1e995u64;
                let k1 = self.t();
                self.line(&format!("{k1} = mul i64 {}, {}", vs[1], m as i64));
                let k2 = self.t();
                self.line(&format!("{k2} = lshr i64 {k1}, 47"));
                let k3 = self.t();
                self.line(&format!("{k3} = xor i64 {k1}, {k2}"));
                let k4 = self.t();
                self.line(&format!("{k4} = xor i64 {k3}, {}", m as i64));
                let h1 = self.t();
                self.line(&format!("{h1} = xor i64 {}, {k4}", vs[0]));
                let h2 = self.t();
                self.line(&format!("{h2} = mul i64 {h1}, {}", m as i64));
                return h2;
            }
            _ => {}
        }
        let (fast, slow, done) = (self.l(), self.l(), self.l());
        // The condition of the common case, then its value there.
        let cond = match form {
            Form::OfNat(_) => self.is_scalar(&vs[0]),
            Form::GetD { .. } => {
                let s = self.is_scalar(&vs[3]);
                let ok = self.l();
                let r = self.t();
                // Evaluate the bound only for a small index.
                self.line(&format!("br i1 {s}, label %{ok}, label %{slow}"));
                self.begin(&ok);
                let i = self.unbx(&vs[3]);
                let n = self.load("i64", &vs[2], layout::ARRAY_SIZE);
                self.line(&format!("{r} = icmp ult i64 {i}, {n}"));
                r
            }
            Form::Push => {
                let rc = self.load_rc(&vs[1]);
                let e = self.t();
                self.line(&format!("{e} = icmp eq i32 {rc}, 1"));
                let n = self.load("i64", &vs[1], layout::ARRAY_SIZE);
                let cap = self.load("i64", &vs[1], layout::ARRAY_CAPACITY);
                let room = self.t();
                self.line(&format!("{room} = icmp ult i64 {n}, {cap}"));
                let c = self.t();
                self.line(&format!("{c} = and i1 {e}, {room}"));
                c
            }
            Form::Set { usize } => {
                let ok = self.l();
                if !usize {
                    let s = self.is_scalar(&vs[2]);
                    self.line(&format!("br i1 {s}, label %{ok}, label %{slow}"));
                    self.begin(&ok);
                }
                let i = if usize { vs[2].clone() } else { self.unbx(&vs[2]) };
                let rc = self.load_rc(&vs[1]);
                let e = self.t();
                self.line(&format!("{e} = icmp eq i32 {rc}, 1"));
                let n = self.load("i64", &vs[1], layout::ARRAY_SIZE);
                let inb = self.t();
                self.line(&format!("{inb} = icmp ult i64 {i}, {n}"));
                let c = self.t();
                self.line(&format!("{c} = and i1 {e}, {inb}"));
                c
            }
            Form::RefGet | Form::RefTake => {
                let rc = self.load_rc(&vs[2]);
                let local = self.t();
                self.line(&format!("{local} = icmp sgt i32 {rc}, 0"));
                local
            }
            Form::RefPut => {
                // A cell of this thread with a context word, then that word against the host's current context.
                let rc = self.load_rc(&vs[2]);
                let local = self.t();
                self.line(&format!("{local} = icmp sgt i32 {rc}, 0"));
                let other = self.load("i8", &vs[2], layout::OTHER);
                let tracked = self.t();
                self.line(&format!("{tracked} = icmp eq i64 {other}, {}", lean_rt::obj::CELL_CONTEXT_MARK));
                let both = self.t();
                self.line(&format!("{both} = and i1 {local}, {tracked}"));
                let ok = self.l();
                self.line(&format!("br i1 {both}, label %{ok}, label %{slow}"));
                self.begin(&ok);
                let context = self.load("i64", &vs[2], layout::CELL_CONTEXT);
                let cp = self.t();
                self.line(&format!("{cp} = getelementptr i8, ptr %ctx, i64 {CELL_CONTEXT}"));
                let cur_p = self.t();
                self.line(&format!("{cur_p} = load ptr, ptr {cp}"));
                let cur = self.t();
                self.line(&format!("{cur} = load i64, ptr {cur_p}"));
                let same = self.t();
                self.line(&format!("{same} = icmp eq i64 {context}, {cur}"));
                same
            }
            _ => unreachable!("{form:?}"),
        };
        self.line(&format!("br i1 {cond}, label %{fast}, label %{slow}"));
        self.begin(&fast);
        let v = match form {
            Form::OfNat(bits) => {
                let x = self.unbx(&vs[0]);
                if bits == 64 { x } else {
                    let m = self.t();
                    self.line(&format!("{m} = and i64 {x}, {}", (1u64 << bits) - 1));
                    m
                }
            }
            Form::GetD { owned } => {
                let i = self.unbx(&vs[3]);
                let off = self.t();
                self.line(&format!("{off} = shl i64 {i}, 3"));
                let base = self.at(&vs[2], layout::ARRAY_DATA);
                let p = self.t();
                self.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
                let x = self.t();
                self.line(&format!("{x} = load i64, ptr {p}"));
                if owned { self.inc_n(&x, 1); }
                x
            }
            Form::Push => {
                let n = self.load("i64", &vs[1], layout::ARRAY_SIZE);
                let off = self.t();
                self.line(&format!("{off} = shl i64 {n}, 3"));
                let base = self.at(&vs[1], layout::ARRAY_DATA);
                let p = self.t();
                self.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
                self.line(&format!("store i64 {}, ptr {p}", vs[2]));
                let n1 = self.t();
                self.line(&format!("{n1} = add i64 {n}, 1"));
                self.store("i64", &vs[1], layout::ARRAY_SIZE, &n1);
                vs[1].clone()
            }
            Form::Set { usize } => {
                let i = if usize { vs[2].clone() } else { self.unbx(&vs[2]) };
                let off = self.t();
                self.line(&format!("{off} = shl i64 {i}, 3"));
                let base = self.at(&vs[1], layout::ARRAY_DATA);
                let p = self.t();
                self.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
                let old = self.t();
                self.line(&format!("{old} = load i64, ptr {p}"));
                self.dec(&old);
                self.line(&format!("store i64 {}, ptr {p}", vs[3]));
                vs[1].clone()
            }
            Form::RefPut => {
                let p = self.at(&vs[2], layout::CELL_VALUE);
                let old = self.t();
                self.line(&format!("{old} = load i64, ptr {p}"));
                self.line(&format!("store i64 {}, ptr {p}", vs[3]));
                // An emptied cell (`ST.Ref.take`) holds null.
                let some = self.t();
                self.line(&format!("{some} = icmp ne i64 {old}, 0"));
                let (rel, after) = (self.l(), self.l());
                self.line(&format!("br i1 {some}, label %{rel}, label %{after}"));
                self.begin(&rel);
                self.dec(&old);
                self.line(&format!("br label %{after}"));
                self.begin(&after);
                "1".to_string()
            }
            Form::RefGet | Form::RefTake => {
                let p = self.at(&vs[2], layout::CELL_VALUE);
                let v = self.t();
                self.line(&format!("{v} = load i64, ptr {p}"));
                if form == Form::RefTake {
                    self.line(&format!("store i64 0, ptr {p}"));
                } else {
                    self.inc_n(&v, 1);
                }
                v
            }
            _ => unreachable!("{form:?}"),
        };
        let fast_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&slow);
        let s = self.call_slot(k, vs, false);
        let slow_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        self.phi((&v, &fast_end), (&s, &slow_end))
    }

    /// The data field of an expression constructor object (not external).
    fn expr_data(&mut self, o: &str) -> String {
        let n = self.load("i8", o, layout::OTHER);
        let off = self.t();
        self.line(&format!("{off} = shl i64 {n}, 3"));
        let base = self.at(o, layout::ctor_word(0));
        let p = self.t();
        self.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
        let v = self.t();
        self.line(&format!("{v} = load i64, ptr {p}"));
        v
    }

    /// `Name.quickCmp` of the names `a` and `b` (borrowed) as 0, 1 or 2 (`Ordering`), as `name_quick_cmp_raw` gives
    /// it: equal for the same object, else by their hashes (the anonymous name's 1723, another's after its fields), and
    /// only names of equal hashes compared by the runtime.
    fn name_cmp(&mut self, a: &str, b: &str) -> String {
        let hash = |me: &mut Self, n: &str| {
            let s = me.is_scalar(n);
            let (sc, ob, done) = (me.l(), me.l(), me.l());
            me.line(&format!("br i1 {s}, label %{sc}, label %{ob}"));
            me.begin(&sc);
            me.line(&format!("br label %{done}"));
            me.begin(&ob);
            let h = me.load("i64", n, layout::ctor_scalar(2, 0));
            me.line(&format!("br label %{done}"));
            me.begin(&done);
            me.phi(("1723", &sc), (&h, &ob))
        };
        let same = self.t();
        self.line(&format!("{same} = icmp eq i64 {a}, {b}"));
        let (by_hash, same_l, slow, done) = (self.l(), self.l(), self.l(), self.l());
        self.line(&format!("br i1 {same}, label %{same_l}, label %{by_hash}"));
        self.begin(&by_hash);
        let ha = hash(self, a);
        let hb = hash(self, b);
        let lt = self.t();
        self.line(&format!("{lt} = icmp ult i64 {ha}, {hb}"));
        let gt = self.t();
        self.line(&format!("{gt} = icmp ugt i64 {ha}, {hb}"));
        let ord = self.t();
        self.line(&format!("{ord} = select i1 {gt}, i64 2, i64 0"));
        let differ = self.t();
        self.line(&format!("{differ} = or i1 {lt}, {gt}"));
        let hashed = self.cur();
        self.line(&format!("br i1 {differ}, label %{done}, label %{slow}"));
        self.begin(&slow);
        let f = self.rt_fn(NAME_CMP);
        let r = self.t();
        self.line(&format!("{r} = call i64 {f}(i64 {a}, i64 {b})"));
        let slow_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&same_l);
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        let v = self.t();
        self.line(&format!("{v} = phi i64 [ 1, %{same_l} ], [ {ord}, %{hashed} ], [ {r}, %{slow_end} ]"));
        v
    }

    /// With [`CHECKED`], that the operand `a` of an inline array form is an array: never one of the host's externals
    /// of an array type (the environment's extension arrays), which only the host's functions read.
    fn checked_array(&mut self, a: &str) {
        if !CHECKED { return; }
        let tg = self.load("i8", a, layout::TAG);
        let c = self.t();
        self.line(&format!("{c} = icmp eq i64 {tg}, {}", lean_rt::obj::ARRAY));
        let (yes, no) = (self.l(), self.l());
        self.line(&format!("br i1 {c}, label %{yes}, label %{no}"));
        self.begin(&no);
        let msg = format!("an inline array form on a non-array in {}", self.name);
        self.trap(&msg);
        self.begin(&yes);
    }

    fn is_external(&mut self, o: &str) -> String {
        let tg = self.load("i8", o, layout::TAG);
        let c = self.t();
        self.line(&format!("{c} = icmp eq i64 {tg}, {EXTERNAL}"));
        c
    }

    /// A host form (`Bi::for_host`) on argument words `vs`, as the interpreter runs it; external objects go to the
    /// replacement through slot `k`.
    fn inline_host(&mut self, bi: Bi, k: u32, vs: &[String]) -> String {
        let helper = |me: &mut Self, off: u32, args: &[&str]| {
            let f = me.rt_fn(off);
            let r = me.t();
            let a: Vec<String> = args.iter().map(|a| format!("i64 {a}")).collect();
            me.line(&format!("{r} = call i64 {f}({})", a.join(", ")));
            r
        };
        let helper_ctx = |me: &mut Self, off: u32, a: &str, b: &str| {
            let f = me.rt_fn(off);
            let r = me.t();
            me.line(&format!("{r} = call i64 {f}(ptr %ctx, i64 {a}, i64 {b})"));
            me.check();
            r
        };
        match bi {
            Bi::ExprMkAppData => return helper(self, APP_DATA, &[&vs[0], &vs[1]]),
            Bi::NameStr => return helper(self, NAME_NODE, &[&vs[0], &vs[1], "1"]),
            Bi::NameNum => return helper(self, NAME_NODE, &[&vs[0], &vs[1], "2"]),
            Bi::NameCmp => return self.name_cmp(&vs[0], &vs[1]),
            Bi::NameLt => {
                let c = self.name_cmp(&vs[0], &vs[1]);
                let b = self.t();
                self.line(&format!("{b} = icmp eq i64 {c}, 0"));
                let r = self.t();
                self.line(&format!("{r} = zext i1 {b} to i64"));
                return r;
            }
            _ => {}
        }
        let (fast, slow, done) = (self.l(), self.l(), self.l());
        let ext = match bi {
            Bi::ExprData => self.is_external(&vs[0]),
            Bi::ExprApp => {
                let a = self.is_external(&vs[0]);
                let b = self.is_external(&vs[1]);
                let c = self.t();
                self.line(&format!("{c} = or i1 {a}, {b}"));
                c
            }
            _ => unreachable!("{bi:?}"),
        };
        self.line(&format!("br i1 {ext}, label %{slow}, label %{fast}, !prof !1"));
        self.begin(&fast);
        let v = if bi == Bi::ExprData {
            self.expr_data(&vs[0])
        } else {
            let df = self.expr_data(&vs[0]);
            let da = self.expr_data(&vs[1]);
            let d = helper(self, APP_DATA, &[&df, &da]);
            let o = self.alloc_ctor(5, 2, 8);
            self.store("i64", &o, layout::ctor_word(0), &vs[0]);
            self.store("i64", &o, layout::ctor_word(1), &vs[1]);
            self.store("i64", &o, layout::ctor_scalar(2, 0), &d);
            o
        };
        let fast_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&slow);
        // The host's applications of external objects, without the slot's call.
        let s = if bi == Bi::ExprApp { helper_ctx(self, EXPR_APP, &vs[0], &vs[1]) } else { self.call_slot(k, vs, false) };
        let slow_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        self.phi((&v, &fast_end), (&s, &slow_end))
    }

    fn block(&mut self, b: &Block) {
        let n = b.instrs.len();
        // A call whose result the block returns, directly or through a join point that only returns its parameter.
        let returned = match &*b.term {
            Term::Ret(Arg::Var(v)) => Some(*v),
            Term::Jmp(j, args) => {
                let jp = &self.code.jps[*j as usize];
                match (&jp.body.instrs[..], &*jp.body.term) {
                    ([], Term::Ret(Arg::Var(v))) => jp.params.iter().position(|p| p.x == *v).and_then(|i| match args[i] {
                        Arg::Var(a) => Some(a),
                        Arg::Erased => None,
                    }),
                    _ => None,
                }
            }
            _ => None,
        };
        for (i, ins) in b.instrs.iter().enumerate() {
            if let Instr::VDecl(x, _, Expr::Fap(g, ys)) = ins
                && i + 1 == n
                && returned == Some(*x)
                && !ys.is_empty()
                && inline_form(&name_string(self.slots[*g as usize].name), ys.len()).is_none()
            {
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                if *g == self.me {
                    // A call of the function itself in tail position: start over.
                    for (p, v) in self.code.params.clone().iter().zip(&vs) {
                        self.wr(*p, v);
                    }
                    self.line("br label %start");
                } else {
                    let r = self.call_slot(*g, &vs, true);
                    self.line(&format!("ret i64 {r}"));
                }
                return;
            }
            self.instr(ins);
        }
        self.term(&b.term);
    }

    fn instr(&mut self, ins: &Instr) {
        match ins {
            Instr::VDecl(x, ty, e) => {
                let v = self.expr(ty, e);
                self.wr(*x, &v);
            }
            Instr::Set(x, i, y) => {
                let o = self.rd(*x);
                self.live(&o);
                let v = self.arg(y);
                self.store("i64", &o, layout::ctor_word(*i as u64), &v);
            }
            Instr::SetTag(x, c) => {
                let o = self.rd(*x);
                self.live(&o);
                self.store("i8", &o, layout::TAG, &c.to_string());
            }
            Instr::USet(x, i, y) => {
                let o = self.rd(*x);
                self.live(&o);
                let v = self.rd(*y);
                self.store("i64", &o, layout::ctor_word(*i as u64), &v);
            }
            Instr::SSet(x, n, off, y, ty) => {
                let o = self.rd(*x);
                self.live(&o);
                let v = self.rd(*y);
                self.store(scalar_ty(ty), &o, layout::ctor_scalar(*n as u64, *off as u64), &v);
            }
            // Every `inc` and `dec` tests for a scalar, as the interpreter's do: the host can pass a scalar where the IR
            // takes an object (`box(0)` for a closure that is not called).
            Instr::Inc(x, n, _) => {
                let o = self.rd(*x);
                self.inc_n(&o, *n);
            }
            Instr::Dec(x, _, _) => {
                let o = self.rd(*x);
                self.dec(&o);
            }
            Instr::Del(x) => {
                let o = self.rd(*x);
                self.live(&o);
                let s = self.is_scalar(&o);
                let (del, done) = (self.l(), self.l());
                self.line(&format!("br i1 {s}, label %{done}, label %{del}"));
                self.begin(&del);
                let f = self.rt_fn(FREE_CELL);
                self.line(&format!("call void {f}(i64 {o})"));
                self.line(&format!("br label %{done}"));
                self.begin(&done);
            }
        }
    }

    fn ctor_fields(&mut self, o: &str, ys: &[Arg]) {
        for (i, y) in ys.iter().enumerate() {
            let v = self.arg(y);
            self.store("i64", o, layout::ctor_word(i as u64), &v);
        }
    }

    fn expr(&mut self, ty: &Ty, e: &Expr) -> String {
        match e {
            Expr::Ctor(info, ys) => {
                if info.size == 0 && info.usize == 0 && info.ssize == 0 {
                    return (bx(info.cidx as usize) as u64).to_string();
                }
                let o = self.alloc_ctor(info.cidx, info.size, 8 * info.usize + info.ssize);
                self.ctor_fields(&o, &ys[..info.size as usize]);
                o
            }
            Expr::Reset(n, y) => {
                let o = self.rd(*y);
                self.live(&o);
                let rc = self.load_rc(&o);
                let c = self.t();
                self.line(&format!("{c} = icmp eq i32 {rc}, 1"));
                let (excl, shared, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {c}, label %{excl}, label %{shared}"));
                self.begin(&excl);
                for i in 0..*n {
                    let f = self.load("i64", &o, layout::ctor_word(i as u64));
                    self.dec(&f);
                }
                let excl_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&shared);
                self.dec(&o);
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                self.phi((&o, &excl_end), ("1", &shared))
            }
            Expr::Reuse(y, info, upd, ys) => {
                let o = self.rd(*y);
                let s = self.is_scalar(&o);
                let (fresh, keep, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {s}, label %{fresh}, label %{keep}"));
                self.begin(&fresh);
                let n = self.alloc_ctor(info.cidx, info.size, 8 * info.usize + info.ssize);
                self.line(&format!("br label %{done}"));
                self.begin(&keep);
                self.live(&o);
                if *upd {
                    self.store("i8", &o, layout::TAG, &info.cidx.to_string());
                }
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let r = self.phi((&n, &fresh), (&o, &keep));
                self.ctor_fields(&r, &ys[..info.size as usize]);
                r
            }
            Expr::Proj(i, y) => {
                let o = self.rd(*y);
                if self.plain.contains(y) {
                    self.live(&o);
                    return self.load("i64", &o, layout::ctor_word(*i as u64));
                }
                self.proj(&o, *i)
            }
            Expr::UProj(i, y) => {
                let o = self.rd(*y);
                self.live(&o);
                self.load("i64", &o, layout::ctor_word(*i as u64))
            }
            Expr::SProj(n, off, y) => {
                let o = self.rd(*y);
                self.live(&o);
                if self.plain.contains(y) {
                    return self.load(scalar_ty(ty), &o, layout::ctor_scalar(*n as u64, *off as u64));
                }
                let tg = self.load("i8", &o, layout::TAG);
                let c = self.t();
                self.line(&format!("{c} = icmp eq i64 {tg}, {EXTERNAL}"));
                let (ext, own, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {c}, label %{ext}, label %{own}, !prof !0"));
                self.begin(&ext);
                let ve = self.cold("ext_sproj", "i64", &format!("i64 {o}, i64 {n}, i64 {off}")).unwrap();
                self.check();
                let ext_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&own);
                let vo = self.load(scalar_ty(ty), &o, layout::ctor_scalar(*n as u64, *off as u64));
                let own_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                self.phi((&ve, &ext_end), (&vo, &own_end))
            }
            Expr::Fap(g, ys) => {
                if ys.is_empty() {
                    return self.constant(*g);
                }
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                let name = name_string(self.slots[*g as usize].name);
                if let Some(form) = inline_form(&name, ys.len()) {
                    if let Some(rule) = form.rule() && !self.prims.iter().any(|p| p.0 == name) { self.prims.push((name, rule)); }
                    return match form {
                        Form::Bi(bi) => self.inline(bi, *g, &vs),
                        Form::Host(bi) => self.inline_host(bi, *g, &vs),
                        _ => self.inline_obj(form, *g, &vs),
                    };
                }
                self.call_slot_as(*g, &vs, false, ty.is_obj())
            }
            Expr::Pap(g, ys) => {
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                self.fill_buf(&vs);
                let slot = self.table(SLOT_WORDS * *g as usize);
                let f = self.rt_fn(PAP);
                let r = self.t();
                self.line(&format!("{r} = call i64 {f}(ptr %ctx, ptr {slot}, ptr @slot.name.{g}, ptr %buf, i64 {})", vs.len()));
                self.check();
                r
            }
            Expr::Ap(c, ys) => {
                let cl = self.rd(*c);
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                self.fill_buf(&vs);
                let f = self.rt_fn(APPLY);
                let r = self.t();
                self.line(&format!("{r} = call i64 {f}(ptr %ctx, i64 {cl}, ptr %buf, i64 {})", vs.len()));
                self.check();
                r
            }
            Expr::Box(sty, y) => {
                let v = self.rd(*y);
                match sty {
                    Ty::U8 | Ty::U16 | Ty::U32 => self.bx(&v),
                    Ty::U64 | Ty::USize | Ty::Float => {
                        let o = self.alloc_ctor(0, 0, 8);
                        self.store("i64", &o, layout::ctor_scalar(0, 0), &v);
                        o
                    }
                    Ty::Float32 => {
                        let o = self.alloc_ctor(0, 0, 4);
                        self.store("i32", &o, layout::ctor_scalar(0, 0), &v);
                        o
                    }
                    _ => v,
                }
            }
            Expr::Unbox(y) => {
                let o = self.rd(*y);
                self.live(&o);
                match ty {
                    Ty::U8 | Ty::U16 | Ty::U32 => self.unbx(&o),
                    Ty::U64 | Ty::USize | Ty::Float => self.load("i64", &o, layout::ctor_scalar(0, 0)),
                    Ty::Float32 => self.load("i32", &o, layout::ctor_scalar(0, 0)),
                    _ => o,
                }
            }
            Expr::Lit(Lit::Str(s)) => {
                let j = match self.image_offset(s.addr()) {
                    Some(off) => self.lits.get(2, off.to_string()),
                    None => self.lits.get(0, s.as_str().to_string()),
                };
                self.lit(j)
            }
            Expr::Lit(Lit::Num(n)) => {
                if ty.is_obj() {
                    if n.is_scalar() {
                        (n.addr() as u64).to_string()
                    } else {
                        let j = match self.image_offset(n.addr()) {
                            Some(off) => self.lits.get(2, off.to_string()),
                            None => self.lits.get(1, n.big().to_string()),
                        };
                        self.lit(j)
                    }
                } else {
                    n.to_u64_wrapping().to_string()
                }
            }
            Expr::IsShared(y) => {
                let o = self.rd(*y);
                self.live(&o);
                let rc = self.load_rc(&o);
                let c = self.t();
                self.line(&format!("{c} = icmp ne i32 {rc}, 1"));
                let r = self.t();
                self.line(&format!("{r} = zext i1 {c} to i64"));
                r
            }
        }
    }

    /// The offset of a literal object in the module's IR image: the interpreter uses the image's object, and so does
    /// native code, so that what Lean code builds from it is the same, down to what writing it out shares.
    fn image_offset(&self, a: usize) -> Option<usize> {
        (self.image.0 <= a && a < self.image.0 + self.image.1).then(|| a - self.image.0)
    }

    fn lit(&mut self, j: u32) -> String {
        let p = self.table(SLOT_WORDS * self.nslots + j as usize);
        let v = self.t();
        self.line(&format!("{v} = load i64, ptr {p}"));
        v
    }

    fn term(&mut self, t: &Term) {
        match t {
            Term::Ret(a) => {
                let v = self.arg(a);
                self.line(&format!("ret i64 {v}"));
            }
            Term::Jmp(j, ys) => {
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                let ps: Vec<u32> = self.code.jps[*j as usize].params.iter().map(|p| p.x).collect();
                for (p, v) in ps.iter().zip(&vs) {
                    self.wr(*p, v);
                }
                self.line(&format!("br label %jp{j}"));
            }
            Term::Unreachable => {
                let msg = format!("unreachable code in {}", self.name);
                self.trap(&msg);
            }
            Term::Case(tid, x, ty, alts) => {
                let v = self.rd(*x);
                let plain = ty.is_obj() && !HOST_CASED.contains(&name_string(*tid).as_str());
                let tg = if !ty.is_obj() { v.clone() } else if plain { self.plain_tag(&v) } else { self.obj_tag(&v) };
                // The first alternative in order that covers a tag, as the interpreter picks it.
                let mut assigned: Vec<(u32, usize)> = Vec::new();
                let mut default = None;
                for (i, (c, _, _)) in alts.iter().enumerate() {
                    match c {
                        Some(c) if default.is_none() && !assigned.iter().any(|(d, _)| d == c) => assigned.push((*c, i)),
                        None if default.is_none() => default = Some(i),
                        _ => {}
                    }
                }
                let labels: Vec<String> = alts.iter().map(|_| self.l()).collect();
                // Without a default, the last constructor's alternative takes the tags no other covers, as in stock's
                // code: a well-typed value has one of the constructors' tags.
                if default.is_none() {
                    default = assigned.pop().map(|(_, i)| i);
                }
                let dl = labels[default.expect("a case with an alternative")].clone();
                let cases: Vec<String> = assigned.iter().map(|(c, i)| format!("i64 {c}, label %{}", labels[*i])).collect();
                self.line(&format!("switch i64 {tg}, label %{dl} [ {} ]", cases.join(" ")));
                let used: Vec<usize> = assigned.iter().map(|(_, i)| *i).chain(default).collect();
                if plain { self.plain.push(*x); }
                for (i, (_, _, b)) in alts.iter().enumerate() {
                    if !used.contains(&i) { continue; }
                    self.begin(&labels[i]);
                    self.block(b);
                }
                if plain { self.plain.pop(); }
            }
        }
    }
}

/// The types whose values can be host objects: `Expr` and `Level` (handles), the constants map (`SMap`), the module
/// index's `HashMap` (its `DHashMap.Raw` at run time) and `AsyncConsts`; and the impure phase's `obj` and `tobj` of a
/// `case` with only a default, which stand for any type. A `case` on any other type reads its object's tag, and the
/// projections of its alternatives read their fields.
const HOST_CASED: [&str; 8] = ["Lean.Expr", "Lean.Level", "Lean.SMap", "Std.DHashMap.Raw", "Std.HashMap.Raw", "Lean.AsyncConsts", "obj", "tobj"];
thread_local! {
    /// The trap messages of the function being emitted: global name and bytes.
    static MSGS: std::cell::RefCell<Vec<(String, Vec<u8>)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The LLVM symbol of a function's code (named by its Lean name, for profiles) or a slot's stub (`#stub`).
/// The symbol of a function called directly: of a function the library's modules share ([`Layout::exported`]), its
/// name with `%` and `@` escaped (a linker reads `@` in a global symbol's name as its version), else its own.
fn direct_symbol(name: &str, layout: &Layout) -> String {
    if layout.exported.contains_key(name) {
        symbol_of(&name.replace('%', "%25").replace('@', "%40"), "")
    } else {
        symbol_of(name, "")
    }
}

fn symbol_of(name: &str, suffix: &str) -> String {
    format!("@\"{}{suffix}\"", bytes_lit(name.as_bytes()))
}

fn scalar_ty(t: &Ty) -> &'static str {
    match t {
        Ty::U8 => "i8",
        Ty::U16 => "i16",
        Ty::U32 | Ty::Float32 => "i32",
        _ => "i64",
    }
}

/// The runtime's functions called through thunks ([`Fun::cold`]): name, offset in the context, result and parameters
/// after the context (`alloc_ctor` takes none).
const COLD: [(&str, u32, &str, &[&str]); 6] = [
    ("ext_tag", EXT_TAG, "i64", &["i64"]),
    ("ext_proj", EXT_PROJ, "i64", &["i64", "i64"]),
    ("ext_sproj", EXT_SPROJ, "i64", &["i64", "i64", "i64"]),
    ("trap", TRAP, "void", &["ptr", "i64"]),
    ("constant", CONSTANT, "i64", &["ptr", "ptr"]),
    ("alloc_ctor", ALLOC_CTOR, "i64", &["i64", "i64", "i64"]),
];

/// Native code never unwinds: the runtime's functions it calls are `extern "C"`, which abort on a panic, so every
/// function is `nounwind` and has no unwind table.
const PRELUDE: &str = r#"target triple = "x86_64-unknown-linux-gnu"

declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64)
declare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64)
declare i32 @memcmp(ptr, ptr, i64)

!0 = !{!"branch_weights", i32 1, i32 4000}
!1 = !{!"branch_weights", i32 1, i32 4}
!2 = !{!"branch_weights", i32 4000, i32 1}
!3 = !{}

define internal void @lean_inc(i64 %o, i32 %n) alwaysinline nounwind {
  %s = and i64 %o, 1
  %c = icmp ne i64 %s, 0
  br i1 %c, label %done, label %obj
obj:
  %p = inttoptr i64 %o to ptr
  %rc = load atomic i32, ptr %p monotonic, align 4
  %live = icmp sgt i32 %rc, 0
  br i1 %live, label %bump, label %shared, !prof !2
bump:
  %rc1 = add i32 %rc, %n
  store i32 %rc1, ptr %p
  br label %done
shared:
  %mt = icmp slt i32 %rc, 0
  br i1 %mt, label %atomic, label %done, !prof !0
atomic:
  %old = atomicrmw sub ptr %p, i32 %n monotonic
  br label %done
done:
  ret void
}

define internal void @lean_dec(ptr %ctx, i64 %o) alwaysinline nounwind {
  %s = and i64 %o, 1
  %c = icmp ne i64 %s, 0
  br i1 %c, label %done, label %obj
obj:
  %p = inttoptr i64 %o to ptr
  %rc = load atomic i32, ptr %p monotonic, align 4
  %many = icmp sgt i32 %rc, 1
  br i1 %many, label %drop, label %last
drop:
  %rc1 = sub i32 %rc, 1
  store i32 %rc1, ptr %p
  br label %done
last:
  %one = icmp eq i32 %rc, 1
  br i1 %one, label %free, label %shared
shared:
  %mt = icmp slt i32 %rc, 0
  br i1 %mt, label %free, label %done, !prof !0
free:
  %fp = getelementptr i8, ptr %ctx, i64 FREE_OFF
  %f = load ptr, ptr %fp
  call void %f(i64 %o)
  br label %done
done:
  ret void
}
"#;

/// What a module's code is compiled from: its IR image (where it is mapped and its size), whose declarations and
/// literal objects the code refers to by offset, or the declarations of a module the host built, which the code names.
#[derive(Clone, Copy)]
pub enum Source {
    Image(usize, usize),
    Declarations,
}

/// The LLVM IR of a module, `decls` its IR declarations, `name` and `image_hash` its identity, `source` what they are
/// read from, `symbol` its descriptor's symbol.
/// Where a module's functions go in the library: whether each function marks that it ran (a profiling build, for the
/// runtime's report of the functions that ran), and the functions that ran in profiled workloads, placed together
/// (`lean_hot`) so that a run's code fills few pages.
pub struct Layout {
    pub profile: bool,
    pub hot: rustc_hash::FxHashSet<String>,
    /// The functions the runtime does not run from their IR (primitives, host replacements, expansions): calls of
    /// them go through the module's table even when the module declares them.
    pub indirect: rustc_hash::FxHashSet<String>,
    /// In a library of several modules: the functions its modules compile that their native code calls directly
    /// ([`exported`]), with their arities.
    pub exported: FxHashMap<String, usize>,
}

/// The functions of a library of the modules `modules` (each its IR declarations and the region of its image) that
/// calls in all of them reach directly, with their arities: those with IR in their module's image, which the runtime runs
/// from their IR (not in `indirect`), of a name declared once in the library. A function gets native code only from
/// its module's image, and the library is loaded only with all its modules' images, so a caller's code is installed
/// only with its callee's.
pub fn exported(modules: &[(Vec<Ref<'_, IrDecl>>, (usize, usize))], indirect: &FxHashSet<String>) -> FxHashMap<String, usize> {
    let mut declared: FxHashMap<String, (usize, usize)> = FxHashMap::default();
    for (decls, image) in modules {
        for &d in decls {
            if d.addr().checked_sub(image.0).is_none_or(|o| o >= image.1) { continue; }
            let head = decode_head(d);
            if head.ext.is_some() { continue; }
            declared.entry(name_string(head.name())).or_insert((0, head.params.len())).0 += 1;
        }
    }
    declared.into_iter().filter(|(n, (count, _))| *count == 1 && !indirect.contains(n)).map(|(n, (_, arity))| (n, arity)).collect()
}

pub fn emit_module(name: O, image_hash: &[u8; 32], source: Source, decls: &[Ref<'_, IrDecl>], symbol: &str, layout: &Layout) -> String {
    // A module compiled from its declarations has no image: every declaration given is the module's, and literals are
    // made from their bytes.
    let image = match source { Source::Image(begin, size) => (begin, size), Source::Declarations => (0, 0) };
    let mut slots = Slots::default();
    let mut codes = Vec::new();
    for (i, &d) in decls.iter().enumerate() {
        let head = decode_head(d);
        if head.ext.is_some() {
            continue;
        }
        let code = decode_code(&head, &mut slots);
        let me = slots.fun(head.name());
        codes.push((head, code, me, i));
    }
    // Each slot's stub arity, from its full applications.
    fn arities(b: &Block, slots: &mut [Slot]) {
        for i in &b.instrs {
            if let Instr::VDecl(_, _, Expr::Fap(g, ys)) = i
                && !ys.is_empty()
            {
                let s = &mut slots[*g as usize];
                assert!(s.arity.is_none_or(|a| a == ys.len()), "{} applied to {} and {:?} arguments", name_string(s.name), ys.len(), s.arity);
                s.arity = Some(ys.len());
            }
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, b) in alts {
                arities(b, slots);
            }
        }
    }
    for (_, code, _, _) in &codes {
        arities(&code.body, &mut slots.slots);
        for j in &code.jps {
            arities(&j.body, &mut slots.slots);
        }
    }
    let nslots = slots.slots.len();
    // Calls of the module's own functions that the runtime runs from their IR are direct, so that LLVM can inline
    // them: a function gets native code only from its module's image, so a caller's code is installed only with its
    // callee's. A name the module declares twice stays a call through the table.
    let in_image = |d: Ref<'_, IrDecl>| matches!(source, Source::Declarations) || d.addr().checked_sub(image.0).is_some_and(|o| o < image.1);
    let mut declared: FxHashMap<String, usize> = FxHashMap::default();
    for (head, _, _, decl) in &codes {
        if in_image(decls[*decl]) {
            *declared.entry(name_string(head.name())).or_default() += 1;
        }
    }
    let mut direct: FxHashMap<u32, (String, usize)> = codes.iter()
        .filter(|(_, _, _, decl)| in_image(decls[*decl]))
        .filter_map(|(head, _, me, _)| {
            let n = name_string(head.name());
            (declared[&n] == 1 && !layout.indirect.contains(&n)).then(|| (*me, (direct_symbol(&n, layout), head.params.len())))
        })
        .collect();
    // Full applications of the library's other modules' functions are direct calls of their symbols too.
    let mut externs = Vec::new();
    for (k, s) in slots.slots.iter().enumerate() {
        let k = k as u32;
        if direct.contains_key(&k) { continue; }
        let n = name_string(s.name);
        if let Some(&arity) = layout.exported.get(&n) && s.arity == Some(arity) {
            let sym = direct_symbol(&n, layout);
            externs.push((sym.clone(), arity));
            direct.insert(k, (sym, arity));
        }
    }
    let mut lits = Lits { items: Vec::new(), by_text: FxHashMap::default() };
    let mut prims = Vec::new();
    let mut out = String::new();
    out.push_str(&PRELUDE.replace("FREE_OFF", &FREE.to_string()));
    out.push_str("@modidx = internal global i64 0\n\n");
    for (sym, arity) in &externs {
        let _ = writeln!(out, "declare hidden tailcc i64 {sym}(ptr{})", ", i64".repeat(*arity));
    }
    // The module's table: made before its code runs and never moved, so its loads are invariant.
    let _ = writeln!(out, "define internal ptr @lean_table(ptr %ctx) alwaysinline nounwind {{\n  %tabs.p = getelementptr i8, ptr %ctx, i64 {TABLES}\n  %tabs = load ptr, ptr %tabs.p, !invariant.load !3\n  %mi = load i64, ptr @modidx, !invariant.load !3\n  %tab.p = getelementptr ptr, ptr %tabs, i64 %mi\n  %tab = load ptr, ptr %tab.p, !invariant.load !3\n  ret ptr %tab\n}}\n");
    // The runtime's functions native code calls only off its fast paths, through thunks that keep every register but
    // the result: the fast path around such a call keeps its values in registers it need not save.
    for (name, off, ret, params) in COLD {
        let ps: Vec<String> = params.iter().enumerate().map(|(i, t)| format!("{t} %p{i}")).collect();
        // `alloc_ctor` is the one that takes no context.
        let mut args = ps.clone();
        if name != "alloc_ctor" { args.insert(0, "ptr %ctx".into()); }
        let (bind, value) = if ret == "void" { ("", String::new()) } else { ("%r = ", " %r".to_string()) };
        let _ = writeln!(out, "define internal preserve_mostcc {ret} @cold.{name}(ptr %ctx{}{}) cold noinline nounwind {{\n  %fp = getelementptr i8, ptr %ctx, i64 {off}\n  %f = load ptr, ptr %fp\n  {bind}call {ret} %f({})\n  ret {ret}{value}\n}}\n",
            if ps.is_empty() { "" } else { ", " }, ps.join(", "), args.join(", "));
    }
    let mut funs = Vec::new();
    let mut seen = FxHashSet::default();
    for (head, code, me, decl) in &codes {
        // Native code is installed for functions of the module's image only, or by name for a module compiled from its
        // declarations.
        let off = match source {
            Source::Image(..) => match decls[*decl].addr().checked_sub(image.0).filter(|&o| o < image.1) { Some(o) => o, None => continue },
            Source::Declarations => 0,
        };
        let fi = funs.len();
        let fname = name_string(head.name());
        // In a library with a hot list, the functions that ran in the measured workloads are laid out together, and the
        // rest are compiled for size.
        let section = if layout.hot.contains(&fname) { " section \"lean_hot\"" } else if layout.hot.is_empty() { "" } else { " optsize" };
        let mut f = Fun { out: String::from("start:\n"), tmp: 0, label: 0, code, fi, direct: &direct, me: *me, name: fname.clone(), nparams: head.params.len(), nslots, slots: &slots.slots, lits: &mut lits, prims: &mut prims, buf: 0, image, plain: Vec::new(), null: false };
        f.block(&code.body);
        for (j, jp) in code.jps.iter().enumerate() {
            f.begin(&format!("jp{j}"));
            f.block(&jp.body);
        }
        if f.null {
            // A null object result without a trap raised is no Lean value (an emptied `ST.Ref`'s content).
            f.begin("nullres");
            let p = f.t();
            f.line(&format!("{p} = load i64, ptr %ctx"));
            let raised = f.t();
            f.line(&format!("{raised} = icmp ne i64 {p}, 0"));
            let none = f.l();
            f.line(&format!("br i1 {raised}, label %trap, label %{none}"));
            f.begin(&none);
            // One message for the library: the block runs only for a value Lean code cannot make.
            f.trap("a null object result in native code");
        }
        let body = std::mem::take(&mut f.out);
        let buf = f.buf;
        let nparams = f.nparams;
        let params: Vec<String> = (0..nparams).map(|i| format!("i64 %a{i}")).collect();
        // A module's IR can hold two declarations of one name (the last one compiled wins in Lean's map): each gets
        // a symbol of its own, and the runtime installs the one it runs (by the declaration's address).
        let sym_name = if seen.insert(fname.clone()) { fname.clone() } else { format!("{fname}#{fi}") };
        // A function the library's other modules call directly is visible to them.
        let exported = sym_name == fname && layout.exported.contains_key(&fname);
        let sym = if exported { direct_symbol(&fname, layout) } else { symbol_of(&sym_name, "") };
        // A function only its module calls has no symbol, but in a profiling library, whose symbols name it for perf.
        let linkage = if exported { "hidden" } else if layout.profile { "internal" } else { "private" };
        let _ = writeln!(out, "define {linkage} tailcc i64 {sym}(ptr %ctx{}{}) nounwind{section} {{\nentry:", if params.is_empty() { "" } else { ", " }, params.join(", "));
        if layout.profile {
            let _ = writeln!(out, "  %hit = getelementptr i8, ptr @hits, i64 {fi}\n  store i8 1, ptr %hit");
        }
        for v in 0..code.nvars {
            let _ = writeln!(out, "  %v{v} = alloca i64");
        }
        if buf > 0 {
            let _ = writeln!(out, "  %buf = alloca [{buf} x i64]");
        }
        for (i, p) in code.params.iter().enumerate() {
            let _ = writeln!(out, "  store i64 %a{i}, ptr %v{p}");
        }
        if CHECKED {
            // The arguments that are objects are live, as the interpreter checks a call's.
            for (i, prm) in head.params.iter().enumerate() {
                if matches!(prm.ty, Ty::Object | Ty::TObject | Ty::Tagged) {
                    let _ = writeln!(out, "  %live.p{i} = getelementptr i8, ptr %ctx, i64 {LIVE}\n  %live.f{i} = load ptr, ptr %live.p{i}\n  call void %live.f{i}(i64 %a{i})");
                }
            }
        }
        let _ = writeln!(out, "  br label %start");
        out.push_str(&body);
        out.push_str("trap:\n  ret i64 0\n}\n");
        for (g, bytes) in MSGS.with(|m| std::mem::take(&mut *m.borrow_mut())) {
            let _ = writeln!(out, "{g} = private unnamed_addr constant [{} x i8] c\"{}\"", bytes.len(), bytes_lit(&bytes));
        }
        funs.push((sym_name, sym, off, head.params.len(), head.name()));
    }
    // The interpreter's entries, one for each arity: the context, the function's code and a pointer to the arguments.
    let arities: std::collections::BTreeSet<usize> = funs.iter().map(|f| f.3).collect();
    for n in arities {
        let loads: Vec<String> = (0..n).map(|i| format!("  %p{i} = getelementptr i64, ptr %args, i64 {i}\n  %a{i} = load i64, ptr %p{i}")).collect();
        let args: String = (0..n).map(|i| format!(", i64 %a{i}")).collect();
        let _ = writeln!(out, "define private i64 @entry.{n}(ptr %ctx, ptr %f, ptr %args) nounwind {{\n{}\n  %r = call tailcc i64 %f(ptr %ctx{args})\n  ret i64 %r\n}}\n", loads.join("\n"));
    }
    // Stubs: a slot's callee through the runtime. Each slot's stub passes its slot and callee name to the module's
    // stub of its arity.
    let mut arities = std::collections::BTreeSet::new();
    for (k, s) in slots.slots.iter().enumerate() {
        let Some(n) = s.arity else { continue };
        arities.insert(n);
        let params: String = (0..n).map(|i| format!(", i64 %a{i}")).collect();
        let _ = writeln!(out, "define private tailcc i64 {}(ptr %ctx{params}) nounwind {{\n  %r = tail call tailcc i64 @stub.{n}(ptr %ctx{params}, i64 {}, ptr @slot.name.{k})\n  ret i64 %r\n}}\n",
            symbol_of(&name_string(s.name), "#stub"), SLOT_WORDS * k);
    }
    for n in arities {
        let params: String = (0..n).map(|i| format!(", i64 %a{i}")).collect();
        let _ = writeln!(out, "define private tailcc i64 @stub.{n}(ptr %ctx{params}, i64 %k, ptr %name) nounwind {{\n  %buf = alloca [{} x i64]", n.max(1));
        for i in 0..n {
            let _ = writeln!(out, "  %p{i} = getelementptr i64, ptr %buf, i64 {i}\n  store i64 %a{i}, ptr %p{i}");
        }
        let _ = writeln!(out, "  %tab = call ptr @lean_table(ptr %ctx)\n  %slot = getelementptr i64, ptr %tab, i64 %k\n  %ran.p = getelementptr i64, ptr %slot, i64 3\n  %ran = load i64, ptr %ran.p\n  %first = icmp eq i64 %ran, 0\n  br i1 %first, label %mark, label %known\nmark:\n  store i64 1, ptr %ran.p\n  %rp = getelementptr i8, ptr %ctx, i64 {FIRST}\n  %rf = load ptr, ptr %rp\n  %fid0 = call i64 %rf(ptr %ctx, ptr %slot, ptr %name)\n  br label %call\nknown:\n  %fid.p = getelementptr i64, ptr %slot, i64 1\n  %fid.w = load i64, ptr %fid.p\n  %fid.m = and i64 %fid.w, {}\n  %fid1 = sub i64 %fid.m, 1\n  br label %call\ncall:\n  %fid = phi i64 [ %fid0, %mark ], [ %fid1, %known ]\n  %fp = getelementptr i8, ptr %ctx, i64 {CALL}\n  %f = load ptr, ptr %fp\n  %r = call i64 %f(ptr %ctx, i64 %fid, ptr %buf, i64 {n})\n  ret i64 %r\n}}\n", !lean_rt::native::PRIM_BIT as i64);
    }
    // The descriptor.
    // The descriptor's data is grouped by when the runtime reads it, so that each group fills its own pages across
    // the library's modules: at load (`lean_load`), when a module's code first runs (`lean_lazy`), and the
    // descriptors themselves, the only data the dynamic linker relocates (`lean_desc`).
    let cstr = |out: &mut String, id: &str, bytes: &[u8], section: &str| {
        let _ = writeln!(out, "@{id} = private unnamed_addr constant [{} x i8] c\"{}\", section \"{section}\", align 1", bytes.len(), bytes_lit(bytes));
    };
    cstr(&mut out, "mod.name", &encode_raw_name(name), "lean_load");
    cstr(&mut out, "mod.hash", image_hash, "lean_load");
    for (k, s) in slots.slots.iter().enumerate() {
        // A name in the module's image is read there.
        let at = (s.name as usize).wrapping_sub(image.0);
        let bytes = if at < image.1 { encode_image_slot_name(at as u64) } else { encode_slot_name(s.name) };
        cstr(&mut out, &format!("slot.name.{k}"), &bytes, "lean_lazy");
    }
    for (j, (kind, s)) in lits.items.iter().enumerate() {
        if *kind != 2 { cstr(&mut out, &format!("lit.{j}"), s.as_bytes(), "lean_lazy"); }
    }
    for (i, (p, rule)) in prims.iter().enumerate() {
        cstr(&mut out, &format!("prim.{i}"), &encode_name(Obj::<lean_rt::views::Name>::of_str(p).borrow()), "lean_load");
        cstr(&mut out, &format!("prim.rule.{i}"), format!("{rule}\0").as_bytes(), "lean_load");
    }
    // Arrays of self-relative offsets (`lean_rt::native::rel`): the offset of a field is its target's address minus its own.
    let rel = |target: &str, at: String| format!("i64 sub (i64 ptrtoint (ptr {target} to i64), i64 ptrtoint (ptr {at} to i64))");
    let nf = funs.len();
    if matches!(source, Source::Declarations) {
        for (i, f) in funs.iter().enumerate() {
            cstr(&mut out, &format!("fun.name.{i}"), &encode_raw_name(f.4), "lean_load");
        }
    }
    let rel32 = |target: &str, at: String| format!("i32 trunc (i64 sub (i64 ptrtoint (ptr {target} to i64), i64 ptrtoint (ptr {at} to i64)) to i32)");
    let fty = "{ i32, i32, i32, i32, i32 }";
    let fun_entries: Vec<String> = funs.iter().enumerate().map(|(i, (_, sym, decl, nparams, _))| {
        let at = |f: u32| format!("getelementptr ([{nf} x {fty}], ptr @funs, i64 0, i64 {i}, i32 {f})");
        let fname = match source { Source::Image(..) => "i32 0".to_string(), Source::Declarations => rel32(&format!("@fun.name.{i}"), at(4)) };
        let decl = u32::try_from(*decl).expect("a declaration within 4 GiB of its image's start");
        format!("{fty} {{ i32 {decl}, i32 {nparams}, {}, {}, {fname} }}", rel32(sym, at(2)), rel32(&format!("@entry.{nparams}"), at(3)))
    }).collect();
    let _ = writeln!(out, "@funs = private constant [{nf} x {fty}] [{}], section \"lean_load\"", fun_entries.join(", "));
    let stubs: Vec<String> = slots.slots.iter().enumerate().map(|(k, s)| if s.arity.is_some() {
        rel(&symbol_of(&name_string(s.name), "#stub"), format!("getelementptr ([{nslots} x i64], ptr @slot.stubs, i64 0, i64 {k})"))
    } else { "i64 0".into() }).collect();
    let _ = writeln!(out, "@slot.stubs = private constant [{nslots} x i64] [{}], section \"lean_lazy\"", stubs.join(", "));
    let nl = lits.items.len();
    let lty = "{ i64, i64, i64 }";
    let lit_entries: Vec<String> = lits.items.iter().enumerate().map(|(j, (kind, s))| {
        let len = if *kind == 2 { s.clone() } else { s.len().to_string() };
        let bytes = if *kind == 2 { "i64 0".to_string() } else { rel(&format!("@lit.{j}"), format!("getelementptr ([{nl} x {lty}], ptr @lits, i64 0, i64 {j}, i32 1)")) };
        format!("{lty} {{ i64 {kind}, {bytes}, i64 {len} }}")
    }).collect();
    let _ = writeln!(out, "@lits = private constant [{nl} x {lty}] [{}], section \"lean_lazy\"", lit_entries.join(", "));
    let np = prims.len();
    let pty = "{ i64, i64 }";
    let prim_entries: Vec<String> = (0..np).map(|i| {
        let at = |f: u32| format!("getelementptr ([{np} x {pty}], ptr @prims, i64 0, i64 {i}, i32 {f})");
        format!("{pty} {{ {}, {} }}", rel(&format!("@prim.{i}"), at(0)), rel(&format!("@prim.rule.{i}"), at(1)))
    }).collect();
    let _ = writeln!(out, "@prims = private constant [{np} x {pty}] [{}], section \"lean_load\"", prim_entries.join(", "));
    let hits = if layout.profile {
        let _ = writeln!(out, "@hits = internal global [{nf} x i8] zeroinitializer");
        "ptr @hits"
    } else { "ptr null" };
    let _ = writeln!(out, "@{symbol} = constant {{ ptr, ptr, ptr, i64, ptr, i64, ptr, i64, ptr, i64, ptr, ptr }} {{ ptr @modidx, ptr @mod.name, ptr @mod.hash, i64 {}, ptr @funs, i64 {nslots}, ptr @slot.stubs, i64 {}, ptr @lits, i64 {}, ptr @prims, {hits} }}, section \"lean_desc\"",
        funs.len(), lits.items.len(), prims.len());
    out
}

/// The LLVM IR of a library's index of the module descriptors `symbols`.
pub fn emit_index(symbols: &[String]) -> String {
    let mut out = String::from("target triple = \"x86_64-unknown-linux-gnu\"\n");
    for s in symbols {
        let _ = writeln!(out, "@{s} = external constant i8");
    }
    let entries: Vec<String> = symbols.iter().map(|s| format!("ptr @{s}")).collect();
    let _ = writeln!(out, "@modules = private constant [{} x ptr] [{}]", symbols.len(), entries.join(", "));
    let _ = writeln!(out, "@{} = constant {{ i64, i64, ptr }} {{ i64 {}, i64 {}, ptr @modules }}", lean_rt::native::INDEX_SYMBOL, lean_rt::native::VERSION, symbols.len());
    out
}

/// The C definitions of `@[export]` declarations, each `(declaration, symbol)` of `exports` with its IR signature among
/// `decls`: a function of the symbol's name and the C type of each of its parameters (scalars as their fixed-width
/// integers or floating-point types, all else `lean_object *`), as stock's `EmitC` defines it, that calls the declaration
/// with them on the runtime whose call into C runs (`lean_rt::capi::leap_call_export`).
pub fn emit_exports(decls: &[Ref<'_, IrDecl>], exports: &[(O, String)]) -> Result<String, String> {
    let heads: FxHashMap<NameKey, DeclHead> = decls.iter().map(|&d| {
        let h = decode_head(d);
        (NameKey(h.name()), h)
    }).collect();
    let c_ty = |t: Ty| match t {
        Ty::U8 => Ok("i8"), Ty::U16 => Ok("i16"), Ty::U32 => Ok("i32"), Ty::Float => Ok("double"), Ty::Float32 => Ok("float"),
        Ty::U64 | Ty::USize | Ty::Erased | Ty::Object | Ty::TObject | Ty::Tagged | Ty::Void => Ok("i64"),
        Ty::Struct | Ty::Union => Err(format!("{t:?}")),
    };
    let mut out = String::from("declare i64 @leap_call_export(ptr, ptr, i32)\n");
    for (i, (decl, sym)) in exports.iter().enumerate() {
        let what = || format!("@[export {sym}] {}", name_string(*decl));
        let head = heads.get(&NameKey(*decl)).ok_or_else(|| format!("{} has no IR declaration", what()))?;
        let ret = c_ty(head.ret).map_err(|t| format!("{} returns a {t}", what()))?;
        let params = head.params.iter().map(|p| c_ty(p.ty)).collect::<Result<Vec<_>, _>>().map_err(|t| format!("{} takes a {t}", what()))?;
        let name = encode_raw_name(*decl);
        let _ = writeln!(out, "@export.{i} = private unnamed_addr constant [{} x i8] c\"{}\"", name.len(), bytes_lit(&name));
        let ps: Vec<String> = params.iter().enumerate().map(|(j, t)| format!("{t} %a{j}")).collect();
        let _ = writeln!(out, "define {ret} @\"{}\"({}) {{", bytes_lit(sym.as_bytes()), ps.join(", "));
        let n = params.len();
        let _ = writeln!(out, "  %args = alloca [{} x i64]", n.max(1));
        for (j, t) in params.iter().enumerate() {
            let word = match *t {
                "i64" => format!("%a{j}"),
                "double" => { let _ = writeln!(out, "  %w{j} = bitcast double %a{j} to i64"); format!("%w{j}") }
                "float" => {
                    let _ = writeln!(out, "  %b{j} = bitcast float %a{j} to i32\n  %w{j} = zext i32 %b{j} to i64");
                    format!("%w{j}")
                }
                int => { let _ = writeln!(out, "  %w{j} = zext {int} %a{j} to i64"); format!("%w{j}") }
            };
            let _ = writeln!(out, "  %p{j} = getelementptr [{} x i64], ptr %args, i64 0, i64 {j}\n  store i64 {word}, ptr %p{j}", n.max(1));
        }
        let _ = writeln!(out, "  %r = call i64 @leap_call_export(ptr @export.{i}, ptr %args, i32 {n})");
        match ret {
            "i64" => { let _ = writeln!(out, "  ret i64 %r"); }
            "double" => { let _ = writeln!(out, "  %f = bitcast i64 %r to double\n  ret double %f"); }
            "float" => { let _ = writeln!(out, "  %t = trunc i64 %r to i32\n  %f = bitcast i32 %t to float\n  ret float %f"); }
            int => { let _ = writeln!(out, "  %t = trunc i64 %r to {int}\n  ret {int} %t"); }
        }
        out.push_str("}\n");
    }
    Ok(out)
}
