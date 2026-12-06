//! Lean 4.35's IR (`Lean.Compiler.IR.Basic`), decoded from its objects into flat blocks.
//!
//! A body is a block of instructions ending in a terminator (`case`, `ret`, `jmp`, `unreachable`). Join
//! points become numbered blocks of their function, so `jmp` is a jump to a block with parameters.
use crate::obj::*;
use crate::view::{Array, Nat};
use crate::views::{IrAltView, IrArgView, IrDeclView, IrExprView, IrFnBodyView, IrLitValView, IrTypeView, NameView};
use crate::views as lean;

/// An IR instruction borrows its literal on every execution.
unsafe fn lasting_literal(value: O, string: bool) -> O {
    if is_scalar(value) || unsafe { is_persistent(value) } { return value; }
    if unsafe { ref_count(value) } > 0 {
        mark_persistent(value);
        return value;
    }
    if string {
        mk_cached_string(unsafe { str_ref(value) })
    } else {
        let value = crate::prims::num::mk_nat(unsafe { mpz_value(value) });
        mark_persistent(value);
        value
    }
}

/// Runtime storage classes. Aggregate values use object slots; their field types belong to the IR image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Float,
    U8,
    U16,
    U32,
    U64,
    USize,
    Erased,
    Object,
    TObject,
    Float32,
    Struct,
    Union,
    Tagged,
    Void,
}
impl Ty {
    /// Whether values of this type are boxed objects or scalars in a pointer-sized slot.
    pub fn is_obj(&self) -> bool {
        matches!(self, Ty::Object | Ty::TObject | Ty::Tagged | Ty::Struct | Ty::Union)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Arg {
    Var(u32),
    Erased,
}

#[derive(Clone, Debug)]
pub struct CtorInfo {
    pub name: O,
    pub cidx: u32,
    pub size: u32,
    pub usize: u32,
    pub ssize: u32,
}

/// A literal, persistent: an instruction borrows it on every execution.
#[derive(Clone, Copy)]
pub enum Lit {
    Num(Ref<'static, crate::view::Nat>),
    Str(Ref<'static, crate::view::Str>),
}

impl std::fmt::Debug for Lit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Lit::Num(n) => write!(f, "Num({})", n.big()),
            Lit::Str(s) => write!(f, "Str({:?})", s.as_str()),
        }
    }
}

impl Lit {
    /// The string literal `s`.
    pub fn string(s: &str) -> Lit {
        // SAFETY: a persistent string, alive for the process.
        Lit::Str(unsafe { Ref::from_raw(mk_cached_string(s)).cast() })
    }
    /// The natural-number literal `n`.
    pub fn number(n: u64) -> Lit {
        let o = crate::prims::num::mk_nat_u64(n);
        mark_persistent(o);
        // SAFETY: a persistent natural number, alive for the process.
        Lit::Num(unsafe { Ref::from_raw(o).cast() })
    }
    /// The literal's object.
    pub fn object(self) -> Ref<'static> {
        match self {
            Lit::Num(n) => n.erase(),
            Lit::Str(s) => s.erase(),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Expr {
    Ctor(CtorInfo, Vec<Arg>),
    Reset(u32, u32),
    Reuse(u32, CtorInfo, bool, Vec<Arg>),
    Proj(u32, u32),
    UProj(u32, u32),
    SProj(u32, u32, u32),
    Fap(u32, Vec<Arg>),
    Pap(u32, Vec<Arg>),
    Ap(u32, Vec<Arg>),
    Box(Ty, u32),
    Unbox(u32),
    Lit(Lit),
    IsShared(u32),
}

#[derive(Clone, Debug)]
pub enum Instr {
    VDecl(u32, Ty, Expr),
    Set(u32, u32, Arg),
    SetTag(u32, u32),
    USet(u32, u32, u32),
    SSet(u32, u32, u32, u32, Ty),
    Inc(u32, u32, bool),
    Dec(u32, u32, bool),
    Del(u32),
}

#[derive(Clone, Debug)]
pub enum Term {
    /// The inductive type cased on (from an alternative's constructor; else the IR's type name, which the impure phase
    /// can leave as `obj` or `tobj`), the scrutinee and its type, and the alternatives: a constructor index (and
    /// whether the constructor has no fields, so that its value is a scalar) or the default.
    Case(O, u32, Ty, Vec<(Option<u32>, bool, Block)>),
    Ret(Arg),
    Jmp(u32, Vec<Arg>),
    Unreachable,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub instrs: Vec<Instr>,
    pub term: Box<Term>,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub x: u32,
    pub borrow: bool,
    pub ty: Ty,
}

#[derive(Clone, Debug)]
pub struct JoinPoint {
    pub params: Vec<Param>,
    pub body: Block,
}

/// A decoded function body.
#[derive(Clone, Debug)]
pub struct Code {
    pub body: Block,
    pub jps: Vec<JoinPoint>,
    /// One more than the largest variable index.
    pub nvars: u32,
    /// The variables of the parameters, in order.
    pub params: Vec<u32>,
}

/// The parts of a `Decl` object every function needs before its body is decoded.
#[derive(Clone)]
pub struct DeclHead {
    pub params: Vec<Param>,
    pub ret: Ty,
    /// For `extern` declarations, the C symbols of their `standard`/`adhoc` entries.
    pub ext: Option<Vec<String>>,
    parts: Parts,
}

/// A signature's name and body: a name the host gives a declaration of its own (with no body), or the declaration
/// it was read from.
#[derive(Clone)]
enum Parts {
    Given { name: Ref<'static, lean::Name> },
    /// A declaration the signature holds.
    Held(Obj<lean::IrDecl>),
    /// A declaration that outlives the signature: an image's, or its [`Head`]'s source. Reading it writes no
    /// reference count, so a lane decoding the heads it inherited copies none of their pages.
    Lasting(Ref<'static, lean::IrDecl>),
}

impl DeclHead {
    /// The signature of a declaration the host implements, named `name`.
    pub fn new(name: Ref<'static, lean::Name>, params: Vec<Param>, ret: Ty, ext: Option<Vec<String>>) -> Self {
        Self { params, ret, ext, parts: Parts::Given { name } }
    }

    /// The declaration the signature was read from.
    fn decl(&self) -> Option<Ref<'_, lean::IrDecl>> {
        match &self.parts {
            Parts::Given { .. } => None,
            Parts::Held(d) => Some(d.borrow()),
            Parts::Lasting(d) => Some(*d),
        }
    }

    pub fn name(&self) -> O {
        let Parts::Given { name } = self.parts else {
            return match self.decl().expect("a declaration Lean defines").view() {
                IrDeclView::Fdecl(x) => x.f().raw(),
                IrDeclView::Extern(x) => x.f().raw(),
            };
        };
        name.raw()
    }

    /// The body of a declaration Lean defines (none for an `extern` one or one the host implements).
    pub fn body(&self) -> Option<Ref<'_, lean::IrFnBody>> {
        match self.decl()?.view() {
            IrDeclView::Fdecl(x) => Some(x.body()),
            IrDeclView::Extern(_) => None,
        }
    }

    /// Rename the signature of a declaration the host implements.
    pub fn set_name(&mut self, name: Ref<'static, lean::Name>) {
        assert!(matches!(self.parts, Parts::Given { .. }), "renaming a declaration Lean defines");
        self.parts = Parts::Given { name };
    }

    /// The signature as [`DeclHead::unpack`] reads it: the `extern` flag, the result type, the parameters (variable,
    /// type, borrow) and the C symbols, little-endian.
    pub fn pack(&self, out: &mut Vec<u8>) {
        out.extend([self.ext.is_some() as u8, ty_code(self.ret)]);
        out.extend(u16::try_from(self.params.len()).expect("IR parameter count").to_le_bytes());
        for p in &self.params {
            out.extend(p.x.to_le_bytes());
            out.extend([ty_code(p.ty), p.borrow as u8]);
        }
        if let Some(syms) = &self.ext {
            out.extend(u16::try_from(syms.len()).expect("extern symbol count").to_le_bytes());
            for s in syms {
                out.extend(u16::try_from(s.len()).expect("extern symbol length").to_le_bytes());
                out.extend(s.as_bytes());
            }
        }
    }

    /// The signature [`DeclHead::pack`] wrote at `record`, of the image declaration `decl`, whose name and body are
    /// read from it when asked.
    ///
    /// # Safety
    /// `record` points to a whole packed signature in memory that lives for the process.
    pub unsafe fn unpack(record: *const u8, decl: O) -> Self {
        let mut at = record;
        let mut take = |n: usize| unsafe { let s = std::slice::from_raw_parts(at, n); at = at.add(n); s };
        let (ext, ret) = { let b = take(2); (b[0] != 0, ty_of_code(b[1])) };
        let n = u16::from_le_bytes(take(2).try_into().unwrap());
        let params = (0..n).map(|_| {
            let b = take(6);
            Param { x: u32::from_le_bytes(b[..4].try_into().unwrap()), ty: ty_of_code(b[4]), borrow: b[5] != 0 }
        }).collect();
        let ext = ext.then(|| {
            let n = u16::from_le_bytes(take(2).try_into().unwrap());
            (0..n).map(|_| {
                let len = u16::from_le_bytes(take(2).try_into().unwrap()) as usize;
                String::from_utf8(take(len).to_vec()).expect("a packed extern symbol")
            }).collect()
        });
        // SAFETY: the caller's: `decl` is the image declaration the signature was packed from.
        Self { params, ret, ext, parts: Parts::Lasting(unsafe { Ref::from_raw(decl).cast() }) }
    }
}

const TYS: [Ty; 14] = [Ty::Float, Ty::U8, Ty::U16, Ty::U32, Ty::U64, Ty::USize, Ty::Erased, Ty::Object, Ty::TObject,
    Ty::Float32, Ty::Struct, Ty::Union, Ty::Tagged, Ty::Void];

fn ty_code(t: Ty) -> u8 {
    TYS.iter().position(|&u| u == t).expect("an IR type") as u8
}

fn ty_of_code(c: u8) -> Ty {
    TYS[c as usize]
}

/// A declaration signature decoded on first use. Imported declarations stay in their image;
/// generated declarations retain their source object while the interpreter can call them.
pub struct Head {
    // Bit zero distinguishes immutable image sources and the already-decoded signature (the scalar zero).
    source: std::num::NonZeroUsize,
    /// An image declaration's packed signature ([`DeclHead::pack`]), which decoding reads instead of the
    /// declaration (0 for none).
    packed: usize,
    decoded: std::sync::OnceLock<std::sync::Arc<DeclHead>>,
}

impl Head {
    pub unsafe fn new(source: O) -> Self {
        inc(source);
        Self { source: std::num::NonZeroUsize::new(source as usize).unwrap(), packed: 0, decoded: Default::default() }
    }

    /// A validated address in a compacted image, which owns the declaration for the process lifetime.
    pub(crate) unsafe fn from_image(source: O) -> Self {
        debug_assert!(!source.is_null() && !is_scalar(source));
        Self { source: std::num::NonZeroUsize::new(source as usize | 1).unwrap(), packed: 0, decoded: Default::default() }
    }

    /// [`Head::from_image`] with the declaration's signature packed at `packed` ([`DeclHead::unpack`]'s record), so
    /// that decoding it reads no page of the image.
    pub(crate) unsafe fn from_image_packed(source: O, packed: *const u8) -> Self {
        debug_assert!(!source.is_null() && !is_scalar(source));
        Self { source: std::num::NonZeroUsize::new(source as usize | 1).unwrap(), packed: packed as usize, decoded: Default::default() }
    }

    pub fn is_extern(&self) -> bool {
        match self.decoded.get() {
            Some(h) => h.ext.is_some(),
            None if self.packed != 0 => unsafe { *(self.packed as *const u8) != 0 },
            None => unsafe { tag(self.source()) != 0 },
        }
    }

    /// The declaration object the signature is decoded from (the box of 0 for one given decoded).
    pub fn source(&self) -> O {
        let address = self.source.get();
        if address == 1 { bx(0) } else { (address & !1) as O }
    }

    /// Make the declaration backing this signature safe to decode from another runtime.
    pub(crate) fn mark_shared(&self) {
        if self.source.get() & 1 == 0 {
            mark_mt(self.source());
        } else if self.source.get() == 1 {
            let decoded = self.decoded.get().expect("a decoded signature");
            mark_mt(decoded.name());
            if let Some(body) = decoded.body() { mark_mt(body.raw()); }
        }
    }

    pub(crate) fn needs_sharing(&self) -> bool {
        self.source.get() & 1 == 0 || self.source.get() == 1
    }

    /// Decode the signature without storing it in `self.decoded`.
    fn decode_uncached(&self) -> DeclHead {
        if self.packed != 0 {
            unsafe { DeclHead::unpack(self.packed as *const u8, self.source()) }
        } else {
            // SAFETY: the head holds its source declaration for as long as its decoded signature lives.
            decode_lasting(unsafe { Ref::from_raw(self.source()).cast() })
        }
    }

    /// Pack this signature into `out` without retaining a decoded `DeclHead` on `self`.
    pub(crate) fn pack_uncached(&self, out: &mut Vec<u8>) {
        if let Some(h) = self.decoded.get() {
            h.pack(out);
        } else {
            self.decode_uncached().pack(out);
        }
    }

    pub fn extern_symbols(&self) -> Option<&[String]> {
        if self.is_extern() { self.ext.as_deref() } else { None }
    }
}

impl From<DeclHead> for Head {
    fn from(head: DeclHead) -> Self {
        Self { source: std::num::NonZeroUsize::MIN, packed: 0, decoded: std::sync::OnceLock::from(std::sync::Arc::new(head)) }
    }
}

impl Clone for Head {
    fn clone(&self) -> Self {
        if self.source.get() & 1 == 0 { inc(self.source()); }
        Self { source: self.source, packed: self.packed, decoded: self.decoded.clone() }
    }
}

impl std::ops::Deref for Head {
    type Target = DeclHead;
    fn deref(&self) -> &DeclHead {
        self.decoded.get_or_init(|| {
            crate::learned::note_decoded(self.source());
            std::sync::Arc::new(self.decode_uncached())
        })
    }
}

impl std::ops::DerefMut for Head {
    fn deref_mut(&mut self) -> &mut DeclHead {
        let _ = std::ops::Deref::deref(self);
        std::sync::Arc::make_mut(self.decoded.get_mut().expect("decoded signature"))
    }
}

impl Drop for Head {
    fn drop(&mut self) {
        if self.source.get() & 1 == 0 { dec(self.source()); }
    }
}

/// An index or a variable of the IR, a small number.
fn idx(n: Ref<'_, Nat>) -> u32 {
    n.small().and_then(|k| u32::try_from(k).ok()).expect("IR index is not a small number")
}

pub fn decode_ty(t: Ref<'_, lean::IrType>) -> Ty {
    match t.view() {
        IrTypeView::Float => Ty::Float,
        IrTypeView::Uint8 => Ty::U8,
        IrTypeView::Uint16 => Ty::U16,
        IrTypeView::Uint32 => Ty::U32,
        IrTypeView::Uint64 => Ty::U64,
        IrTypeView::Usize => Ty::USize,
        IrTypeView::Erased => Ty::Erased,
        IrTypeView::Object => Ty::Object,
        IrTypeView::Tobject => Ty::TObject,
        IrTypeView::Float32 => Ty::Float32,
        IrTypeView::Struct(_) => Ty::Struct,
        IrTypeView::Union(_) => Ty::Union,
        IrTypeView::Tagged => Ty::Tagged,
        IrTypeView::Void => Ty::Void,
    }
}

fn decode_params(a: Ref<'_, Array<lean::IrParam>>) -> Vec<Param> {
    a.iter().map(|p| Param { x: idx(p.x()), ty: decode_ty(p.ty()), borrow: p.borrow() }).collect()
}

/// The signature of declaration `d`, which holds it.
pub fn decode_head(d: Ref<'_, lean::IrDecl>) -> DeclHead {
    let (params, ret, ext) = signature(d);
    DeclHead { params, ret, ext, parts: Parts::Held(d.to_owned()) }
}

/// The signature of declaration `d`, which outlives it.
fn decode_lasting(d: Ref<'static, lean::IrDecl>) -> DeclHead {
    let (params, ret, ext) = signature(d);
    DeclHead { params, ret, ext, parts: Parts::Lasting(d) }
}

/// The parameters, result type and `extern` symbols of declaration `d`.
fn signature(d: Ref<'_, lean::IrDecl>) -> (Vec<Param>, Ty, Option<Vec<String>>) {
    match d.view() {
        IrDeclView::Fdecl(x) => (decode_params(x.xs()), decode_ty(x.type_()), None),
        // `ExternAttrData` is a structure with the single field `entries : List ExternEntry`; a `standard` entry
        // (constructor 2) names the C symbol.
        IrDeclView::Extern(x) => {
            let syms = x.ext().iter().filter(|e| !e.is_scalar() && e.obj_tag() == 2).map(|e| e.field(1).str().to_string()).collect();
            (decode_params(x.xs()), decode_ty(x.type_()), Some(syms))
        }
    }
}

/// Resolves function names to function ids while decoding.
pub trait Resolve {
    fn fun(&mut self, name: O) -> u32;
}

struct Dec<'a, R: Resolve> {
    r: &'a mut R,
    jps: Vec<Option<JoinPoint>>,
    /// The join points in scope: Lean's index and ours.
    scope: Vec<(u32, u32)>,
    nvars: u32,
}

/// A literal made persistent: an instruction borrows it on every execution.
fn lasting<T>(v: Ref<'_, T>, string: bool) -> Ref<'static, T> {
    // SAFETY: a string or a natural number, as `string` says; `lasting_literal` gives a persistent one.
    unsafe { Ref::from_raw(lasting_literal(v.raw(), string)).cast() }
}

impl<R: Resolve> Dec<'_, R> {
    fn var(&mut self, n: Ref<'_, Nat>) -> u32 {
        let v = idx(n);
        self.nvars = self.nvars.max(v + 1);
        v
    }
    fn arg(&mut self, a: Ref<'_, lean::IrArg>) -> Arg {
        match a.view() {
            IrArgView::Var(v) => Arg::Var(self.var(v.id())),
            IrArgView::Erased => Arg::Erased,
        }
    }
    fn args(&mut self, a: Ref<'_, Array<lean::IrArg>>) -> Vec<Arg> {
        a.iter().map(|x| self.arg(x)).collect()
    }
    fn ctor_info(&mut self, o: Ref<'_, lean::IrCtorInfo>) -> CtorInfo {
        let info = CtorInfo { name: o.name().raw(), cidx: idx(o.cidx()), size: idx(o.size()), usize: idx(o.usize()), ssize: idx(o.ssize()) };
        crate::view::check_layout(&info);
        info
    }
    fn expr(&mut self, e: Ref<'_, lean::IrExpr>) -> Expr {
        match e.view() {
            IrExprView::Ctor(x) => Expr::Ctor(self.ctor_info(x.i()), self.args(x.ys())),
            IrExprView::Reset(x) => Expr::Reset(idx(x.n()), self.var(x.x())),
            IrExprView::Reuse(x) => {
                let v = self.var(x.x());
                let i = self.ctor_info(x.i());
                let ys = self.args(x.ys());
                Expr::Reuse(v, i, x.updt_header(), ys)
            }
            IrExprView::Proj(x) => Expr::Proj(idx(x.i()), self.var(x.x())),
            IrExprView::Uproj(x) => Expr::UProj(idx(x.i()), self.var(x.x())),
            IrExprView::Sproj(x) => Expr::SProj(idx(x.n()), idx(x.offset()), self.var(x.x())),
            IrExprView::Fap(x) => Expr::Fap(self.r.fun(x.c().raw()), self.args(x.ys())),
            IrExprView::Pap(x) => Expr::Pap(self.r.fun(x.c().raw()), self.args(x.ys())),
            IrExprView::Ap(x) => Expr::Ap(self.var(x.x()), self.args(x.ys())),
            IrExprView::Box(x) => Expr::Box(decode_ty(x.ty()), self.var(x.x())),
            IrExprView::Unbox(x) => Expr::Unbox(self.var(x.x())),
            IrExprView::Lit(x) => Expr::Lit(match x.v().view() {
                IrLitValView::Num(n) => Lit::Num(lasting(n.v(), false)),
                IrLitValView::Str(t) => Lit::Str(lasting(t.v(), true)),
            }),
            IrExprView::IsShared(x) => Expr::IsShared(self.var(x.x())),
        }
    }
    fn block(&mut self, mut b: Ref<'_, lean::IrFnBody>) -> Block {
        let mut instrs = Vec::new();
        let depth = self.scope.len();
        let term = loop {
            b = match b.view() {
                IrFnBodyView::Vdecl(x) => {
                    let v = self.var(x.x());
                    instrs.push(Instr::VDecl(v, decode_ty(x.ty()), self.expr(x.e())));
                    x.b()
                }
                IrFnBodyView::Jdecl(x) => {
                    let j = idx(x.j());
                    let params = decode_params(x.xs());
                    for p in &params {
                        self.nvars = self.nvars.max(p.x + 1);
                    }
                    let ours = self.jps.len() as u32;
                    self.jps.push(None);
                    // The join point's body sees the join points declared before it, not itself.
                    let body = self.block(x.v());
                    self.jps[ours as usize] = Some(JoinPoint { params, body });
                    self.scope.push((j, ours));
                    x.b()
                }
                IrFnBodyView::Set(x) => {
                    instrs.push(Instr::Set(self.var(x.x()), idx(x.i()), self.arg(x.y())));
                    x.b()
                }
                IrFnBodyView::SetTag(x) => {
                    instrs.push(Instr::SetTag(self.var(x.x()), idx(x.cidx())));
                    x.b()
                }
                IrFnBodyView::Uset(x) => {
                    instrs.push(Instr::USet(self.var(x.x()), idx(x.i()), self.var(x.y())));
                    x.b()
                }
                IrFnBodyView::Sset(x) => {
                    instrs.push(Instr::SSet(self.var(x.x()), idx(x.i()), idx(x.offset()), self.var(x.y()), decode_ty(x.ty())));
                    x.b()
                }
                IrFnBodyView::Inc(x) => {
                    instrs.push(Instr::Inc(self.var(x.x()), idx(x.n()), x.c()));
                    x.b()
                }
                IrFnBodyView::Dec(x) => {
                    instrs.push(Instr::Dec(self.var(x.x()), idx(x.n()), x.c()));
                    x.b()
                }
                IrFnBodyView::Del(x) => {
                    instrs.push(Instr::Del(self.var(x.x())));
                    x.b()
                }
                IrFnBodyView::Case(x) => {
                    let v = self.var(x.x());
                    let ty = decode_ty(x.x_type());
                    let mut tid = x.tid();
                    let mut alts = Vec::new();
                    for a in x.cs().iter() {
                        match a.view() {
                            IrAltView::Ctor(c) => {
                                let info = c.info();
                                // A constructor's name is its type's, one component longer, and one more for the
                                // implementation of a type with computed fields (`Lean.Expr.const._impl`).
                                fn prefix(n: Ref<'_, lean::Name>) -> Option<(Ref<'_, lean::Name>, bool)> {
                                    match n.view() {
                                        NameView::Str(s) => Some((s.pre(), s.str().bytes() == b"_impl")),
                                        NameView::Num(m) => Some((m.pre(), false)),
                                        NameView::Anonymous => None,
                                    }
                                }
                                if let Some((pre, implemented)) = prefix(info.name()) {
                                    tid = pre;
                                    if implemented && let Some((pre, _)) = prefix(tid) { tid = pre; }
                                }
                                let scalar = [info.size(), info.usize(), info.ssize()].into_iter().all(|k| idx(k) == 0);
                                alts.push((Some(idx(info.cidx())), scalar, self.block(c.b())));
                            }
                            IrAltView::Default(d) => alts.push((None, false, self.block(d.b()))),
                        }
                    }
                    break Term::Case(tid.raw(), v, ty, alts);
                }
                IrFnBodyView::Ret(x) => break Term::Ret(self.arg(x.x())),
                IrFnBodyView::Jmp(x) => {
                    let j = idx(x.j());
                    let ours = self.scope.iter().rev().find(|s| s.0 == j).unwrap_or_else(|| panic!("jump to undeclared block_{j}")).1;
                    break Term::Jmp(ours, self.args(x.ys()));
                }
                IrFnBodyView::Unreachable => break Term::Unreachable,
            };
        };
        self.scope.truncate(depth);
        Block { instrs, term: Box::new(term) }
    }
}

/// The body of `head`, a declaration Lean defines, with its function names resolved by `r`.
pub fn decode_code<R: Resolve>(head: &DeclHead, r: &mut R) -> Code {
    let mut d = Dec { r, jps: Vec::new(), scope: Vec::new(), nvars: 0 };
    for p in &head.params {
        d.nvars = d.nvars.max(p.x + 1);
    }
    let body = d.block(head.body().expect("a declaration Lean defines"));
    let nvars = d.nvars;
    Code { body, jps: d.jps.into_iter().map(|j| j.unwrap()).collect(), nvars, params: head.params.iter().map(|p| p.x).collect() }
}

pub fn ty_string(t: &Ty) -> &'static str {
    match t {
        Ty::Float => "float",
        Ty::U8 => "u8",
        Ty::U16 => "u16",
        Ty::U32 => "u32",
        Ty::U64 => "u64",
        Ty::USize => "usize",
        Ty::Erased => "◾",
        Ty::Object => "obj",
        Ty::TObject => "tobj",
        Ty::Float32 => "float32",
        Ty::Struct => "struct",
        Ty::Union => "union",
        Ty::Tagged => "tagged",
        Ty::Void => "void",
    }
}

pub fn head_string(h: &DeclHead) -> String {
    let mut s = format!("def {}", crate::name::name_string(h.name()));
    for p in &h.params {
        s += &format!(" (x_{} : {}{})", p.x, if p.borrow { "@& " } else { "" }, ty_string(&p.ty));
    }
    s += &format!(" : {}", ty_string(&h.ret));
    s
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_packed_signature_unpacks_to_the_one_packed() {
        let params = vec![Param { x: 0, borrow: true, ty: Ty::Object }, Param { x: 7, borrow: false, ty: Ty::U64 },
            Param { x: 70_000, borrow: false, ty: Ty::Struct }];
        for (ret, ext) in [(Ty::Tagged, None), (Ty::Void, Some(vec!["lean_io_prim".to_string(), String::new()]))] {
            let head = DeclHead::new(Obj::<lean::Name>::anonymous_impl().persist(), params.clone(), ret, ext.clone());
            let mut packed = Vec::new();
            head.pack(&mut packed);
            packed.push(0xff);
            let back = unsafe { DeclHead::unpack(packed.as_ptr(), bx(0)) };
            assert_eq!(back.ret, ret);
            assert_eq!(back.ext, ext);
            assert_eq!(back.params.iter().map(|p| (p.x, p.borrow, p.ty)).collect::<Vec<_>>(),
                params.iter().map(|p| (p.x, p.borrow, p.ty)).collect::<Vec<_>>());
            let head = unsafe { Head::from_image_packed(16 as O, packed.as_ptr()) };
            assert_eq!(head.is_extern(), ext.is_some());
        }
    }

    use super::*;

    #[test]
    fn signatures_decode_on_use_and_keep_generated_sources_alive() {
        unsafe {
            let name = crate::images::mk_name("Deferred.signature");
            let params = crate::prims::array::mk_array(&[]);
            let declaration = alloc_ctor(0, 4, 0);
            for (i, value) in [name, params, bx(7), bx(0)].into_iter().enumerate() {
                ctor_set(declaration, i, value);
            }
            let mut head = Head::new(declaration);
            dec(declaration);
            assert!(head.decoded.get().is_none());
            assert!(!head.is_extern());
            assert!(head.extern_symbols().is_none());
            assert!(head.decoded.get().is_none());
            let mut packed_uncached = Vec::new();
            head.pack_uncached(&mut packed_uncached);
            assert!(head.decoded.get().is_none(), "pack_uncached must not populate decoded cache");
            assert!(head.params.is_empty());
            let mut packed_cached = Vec::new();
            head.pack(&mut packed_cached);
            assert_eq!(packed_uncached, packed_cached);
            assert_eq!(crate::name::name_string(head.name()), "Deferred.signature");
            assert!(head.ret.is_obj());
            let decoded = &**head.decoded.get().unwrap() as *const DeclHead;
            head.ret = Ty::Erased;
            assert_eq!(decoded, &*head as *const DeclHead);
            assert!(!head.ret.is_obj());
            let mut changed = head.clone();
            changed.ret = Ty::Object;
            assert!(changed.ret.is_obj());
            assert!(!head.ret.is_obj());
        }
    }

    #[test]
    fn heap_ir_literals_survive_repeated_owned_uses() {
        unsafe {
            let local = mk_string("local");
            assert_eq!(lasting_literal(local, true), local);
            assert!(is_persistent(local));

            let shared = mk_string(" ");
            mark_mt(shared);
            let literal = lasting_literal(shared, true);
            assert_ne!(literal, shared);
            assert!(is_persistent(literal));
            dec(shared);
            for _ in 0..8 { inc(literal); dec(literal); }
            assert_eq!(str_ref(literal), " ");

            let shared_num = crate::prims::num::mk_nat(num_bigint::BigInt::from(u64::MAX));
            mark_mt(shared_num);
            let number = lasting_literal(shared_num, false);
            assert_ne!(number, shared_num);
            assert!(is_persistent(number));
            dec(shared_num);
            for _ in 0..8 { inc(number); dec(number); }
            assert_eq!(mpz_value(number), num_bigint::BigInt::from(u64::MAX));
        }
    }
}
