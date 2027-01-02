//! Module IR equality, with a bijection after valid folds of stock's duplicate helpers.
#![forbid(unsafe_code)]
use lean_rt::obj::*;
use lean_rt::view::{Bool, Prod};
use lean_rt::views::{
    IrArgView, IrDecl, IrDeclView, IrExpr, IrExprView, IrFnBodyView, ModuleData, Name as LeanName,
    NameView,
};
use rustc_hash::{FxHashMap, FxHashSet};
use super::env::{EXTRA_CONST_NAMES_EXT, environment, ensure_module_cold_entries_by_id, ensure_module_entries_by_id, ensure_module_ir_by_id, est_value_obj, helper_obj, lookup_entry_part};
use super::lend::Lend;
use super::syntax::{lean_name_owned, native_name_ref};
use crate::core::Core;
use crate::name::Name;
use lean_rt::images::Images;
use lean_rt::interp::Rt;

type H<C> = super::MetaHost<C>;

mod name_constants;
pub mod executable;
use name_constants::Constants;

/// A name in the IR, compared and hashed structurally.
#[derive(Clone, Copy)]
pub(super) struct Sym<'a>(Ref<'a, LeanName>);

impl<'a> Sym<'a> {
    /// The name an IR field holds.
    fn of(n: Ref<'a>) -> Self {
        Self(n.downcast().expect("a name"))
    }
    fn view(self) -> NameView<'a> {
        self.0.view()
    }
    /// The name without its last component; none for the anonymous name.
    fn pre(self) -> Option<Self> {
        match self.view() {
            NameView::Anonymous => None,
            NameView::Str(x) => Some(Self(x.pre())),
            NameView::Num(x) => Some(Self(x.pre())),
        }
    }
    /// The last component of a name that ends in a string.
    fn last_str(self) -> Option<&'a str> {
        match self.view() {
            NameView::Str(x) => Some(x.str().as_str()),
            _ => None,
        }
    }
}

impl std::hash::Hash for Sym<'_> {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) { h.write_u64(self.0.hash()) }
}
impl PartialEq for Sym<'_> {
    fn eq(&self, o: &Self) -> bool { self.0.eq(o.0) }
}
impl Eq for Sym<'_> {}

/// The value `m` maps `k` to, at the lifetime both share.
fn mapped<'s, V: Copy>(m: &FxHashMap<Sym<'s>, V>, k: Sym<'s>) -> Option<V> {
    m.get(&k).copied()
}

/// Symbol references occupy specific fields of Lean.Compiler.IR.Basic.
#[derive(Clone, Copy)]
enum Role {
    Data, Decl, Body, Expr, Alts, Alt, DeclInfo, SymbolOption, Symbol, InitEntry,
    CtorInfo, Params, Param, Types, Type, Literal, DefName, DirectCall,
}

impl Role {
    fn is_symbol(self) -> bool {
        matches!(self, Self::Symbol | Self::DefName | Self::DirectCall)
    }

    fn field_of(self, o: Ref<'_>, tag: u8, index: usize, arity: usize) -> Self {
        if matches!(self, Self::Expr)
            && index == 0
            && let Ok(IrExprView::Pap(pap)) = o.downcast::<IrExpr>().map(|e| e.view())
            && !pap.ys().is_empty()
        {
            return Self::DirectCall;
        }
        self.field(tag, index, arity)
    }

    fn field(self, tag: u8, index: usize, arity: usize) -> Self {
        match (self, tag, index) {
            (Self::Decl, _, 0) => Self::DefName,
            (Self::Decl, _, 1) => Self::Params,
            (Self::Decl, _, 2) => Self::Type,
            (Self::Decl, 0, 3) => Self::Body,
            (Self::Decl, 0, 4) => Self::DeclInfo,
            (Self::DeclInfo, _, 0) => Self::SymbolOption,
            (Self::SymbolOption, 1, 0) => Self::Symbol,
            (Self::Body, 0, 1) | (Self::Body, 5, 4) | (Self::Body, 9, 2) => Self::Type,
            (Self::Body, 0, 2) => Self::Expr,
            (Self::Body, 1, 1) => Self::Params,
            (Self::Body, 1, 2) => Self::Body,
            (Self::Body, 9, 0) => Self::Symbol,
            (Self::Body, 9, 3) => Self::Alts,
            (Self::Body, 0..=8, i) if i + 1 == arity => Self::Body,
            (Self::Expr, 0, 0) | (Self::Expr, 2, 1) | (Self::Alt, 0, 0) => Self::CtorInfo,
            (Self::Expr, 6, 0) => Self::DirectCall,
            (Self::Expr, 7, 0) => Self::Symbol,
            (Self::Expr, 9, 0) | (Self::Param, 0, 1) => Self::Type,
            (Self::Expr, 11, 0) => Self::Literal,
            (Self::Type, 10, 0) => Self::SymbolOption,
            (Self::Type, 11, 0) | (Self::CtorInfo, 0, 0) => Self::Symbol,
            (Self::Type, 10 | 11, 1) => Self::Types,
            (Self::Alt, 0, 1) | (Self::Alt, 1, 0) => Self::Body,
            (Self::InitEntry, _, 0 | 1) => Self::Symbol,
            _ => Self::Data,
        }
    }

    fn item(self) -> Self {
        match self {
            Self::Alts => Self::Alt,
            Self::Params => Self::Param,
            Self::Types => Self::Type,
            _ => Self::Data,
        }
    }
}

/// Compare the code including scalar fields, which carry borrow and reference-count flags.
/// Only successful comparisons of plain data are memoized.
fn objects<'a>(
    a: Ref<'a>, b: Ref<'a>, role: Role, name_literal: bool, equal_data: &mut FxHashSet<(usize, usize)>,
    symbol: &mut impl FnMut(Role, Sym<'a>, Sym<'a>) -> bool,
) -> bool {
    if role.is_symbol() {
        return symbol(role, Sym::of(a), Sym::of(b));
    }
    let data = matches!(role, Role::Data);
    let key = (a.addr(), b.addr());
    if a.same(b) && (data || a.is_scalar()) || data && equal_data.contains(&key) {
        return true;
    }
    if a.is_scalar() || b.is_scalar() {
        return false;
    }
    let big = |n: Ref<'_>| n.downcast::<lean_rt::view::Nat>().expect("a number").big();
    let equal = match (a.object_kind(), b.object_kind()) {
        (ObjKind::Ctor(t), ObjKind::Ctor(u)) => {
            let n = a.num_objs();
            if t != u || n != b.num_objs() { return false; }
            // Ignore allocator padding outside the smaller allocation.
            let (x, y) = (a.scalars(), b.scalars());
            let bytes = x.len().min(y.len());
            x[..bytes] == y[..bytes] && (name_literal && matches!(role, Role::Literal)
                || (0..n).all(|i| objects(a.field(i), b.field(i), role.field_of(a, t, i, n), name_literal, equal_data, symbol)))
        }
        (s, t) if s != t => return false,
        (ObjKind::Array, _) => {
            let item = role.item();
            a.array_size() == b.array_size()
                && (0..a.array_size()).all(|i| objects(a.array_get(i), b.array_get(i), item, name_literal, equal_data, symbol))
        }
        (ObjKind::String, _) => a.bytes() == b.bytes(),
        (ObjKind::ScalarArray, _) => a.scalar_array() == b.scalar_array(),
        (ObjKind::BigNum, _) => big(a) == big(b),
        _ => false,
    };
    if equal && data { equal_data.insert(key); }
    equal
}

pub(super) fn same(a: Ref<'_>, b: Ref<'_>) -> bool {
    objects(a, b, Role::Data, false, &mut FxHashSet::default(), &mut |_, _, _| unreachable!())
}

/// ReduceArity uses `Name.append`, which inserts `_redArg` before macro scopes.
/// Recover the declaration name with its full scope suffix intact.
fn without_red_arg(name: Sym<'_>) -> Option<Obj<LeanName>> {
    let mut prefix = name;
    let mut scopes = smallvec::SmallVec::<[Sym<'_>; 12]>::new();
    while let NameView::Num(x) = prefix.view() {
        scopes.push(prefix);
        prefix = Sym(x.pre());
    }
    if !scopes.is_empty() {
        if prefix.last_str() != Some("_hyg") {
            return None;
        }
        loop {
            if matches!(prefix.view(), NameView::Anonymous) { return None; }
            scopes.push(prefix);
            let marker = prefix.last_str() == Some("_@");
            prefix = prefix.pre()?;
            if marker { break; }
        }
    }
    if prefix.last_str() != Some("_redArg") {
        return None;
    }
    let mut base = prefix.pre()?.0.to_owned();
    for node in scopes.into_iter().rev() {
        base = match node.view() {
            NameView::Str(x) => Obj::<LeanName>::str(base, x.str().to_owned()),
            NameView::Num(x) => Obj::<LeanName>::num(base, x.i().to_owned()),
            NameView::Anonymous => unreachable!("a scope's component"),
        };
    }
    Some(base)
}

/// An imported declaration's known renaming applies through the same enclosing name
/// components, including the outer `_boxed` added by `Name.mkStr`.
pub(super) fn same_import<'a>(mut ours: Sym<'a>, mut stock: Sym<'a>, map: &FxHashMap<Sym<'a>, Sym<'a>>) -> bool {
    if map.is_empty() { return ours == stock; }
    loop {
        if let Some(expected) = mapped(map, stock) {
            return expected == ours;
        }
        if ours.0.is_scalar() || stock.0.is_scalar() {
            return ours == stock;
        }
        let num = |n: Sym<'_>| matches!(n.view(), NameView::Num(_));
        if (num(stock) || num(ours))
            && let Some(base) = without_red_arg(stock)
            && let Some(expected) = mapped(map, Sym(base.borrow()))
        {
            return without_red_arg(ours).is_some_and(|name| Sym(name.borrow()) == expected);
        }
        match (ours.view(), stock.view()) {
            (NameView::Str(o), NameView::Str(s)) if o.str().as_str() == s.str().as_str() => {
                (ours, stock) = (Sym(o.pre()), Sym(s.pre()));
            }
            (NameView::Num(o), NameView::Num(s)) if same(o.i().erase(), s.i().erase()) => {
                (ours, stock) = (Sym(o.pre()), Sym(s.pre()));
            }
            _ => return false,
        }
    }
}

pub(super) fn same_init<'a>(a: Ref<'a>, b: Ref<'a>, mut symbol: impl FnMut(Sym<'a>, Sym<'a>) -> bool) -> bool {
    objects(a, b, Role::InitEntry, false, &mut FxHashSet::default(), &mut |_, a, b| symbol(a, b))
}

pub(super) fn decl_name(d: Ref<'_>) -> Sym<'_> {
    match d.downcast::<IrDecl>().expect("an IR declaration").view() {
        IrDeclView::Fdecl(f) => Sym(f.f()),
        IrDeclView::Extern(e) => Sym(e.f()),
    }
}

fn lifted_name(mut name: Sym<'_>) -> Option<Sym<'_>> {
    while let NameView::Str(x) = name.view() {
        let suffix = x.str().as_str();
        if matches!(suffix, "_boxed" | "_redArg") {
            name = Sym(x.pre());
            continue;
        }
        let index = suffix.strip_prefix("_lam_").or_else(|| suffix.strip_prefix("_elam_"))?;
        return (!index.is_empty() && index.bytes().all(|c| c.is_ascii_digit())).then_some(name);
    }
    None
}

fn boxed_base(name: Sym<'_>) -> Option<Sym<'_>> {
    match name.view() {
        NameView::Str(x) if x.str().bytes() == b"_boxed" => Some(Sym(x.pre())),
        _ => None,
    }
}

/// ExplicitBoxing's wrapper calls its own unboxed declaration and returns its result.
/// Argument and result casts and reference-count operations adapt the wrapper's ABI.
fn boxed_forward(d: Ref<'_>) -> Option<Sym<'_>> {
    let callee = boxed_base(decl_name(d))?;
    let IrDeclView::Fdecl(fdecl) = d.downcast::<IrDecl>().ok()?.view() else { return None; };
    let mut body = fdecl.body();
    // The variable holding the call's result, by its index's word.
    let mut result = None;
    loop {
        match body.view() {
            IrFnBodyView::Vdecl(v) => {
                match v.e().view() {
                    IrExprView::Unbox(_) if result.is_none() => {}
                    IrExprView::Fap(fap) if result.is_none() && Sym(fap.c()) == callee => {
                        result = Some(v.x().erase().addr());
                    }
                    IrExprView::Box(b) if result == Some(b.x().erase().addr()) => {
                        result = Some(v.x().erase().addr());
                    }
                    _ => return None,
                }
                body = v.b();
            }
            IrFnBodyView::Inc(v) => body = v.b(),
            IrFnBodyView::Dec(v) => body = v.b(),
            IrFnBodyView::Ret(v) => {
                return match v.x().view() {
                    IrArgView::Var(x) if result == Some(x.id_().erase().addr()) => Some(callee),
                    _ => None,
                };
            }
            _ => return None,
        }
    }
}

/// Compiler-generated closures whose calls are confined to this module. A public
/// signature, a Lean declaration, or linker/initializer metadata fixes the ABI of
/// the corresponding function and its wrappers.
pub(super) fn closure_candidates<'a>(decls: &[Ref<'a>], protected: impl IntoIterator<Item = Sym<'a>>) -> Obj {
    let protected: FxHashSet<_> = protected.into_iter().filter_map(lifted_name).collect();
    let eligible: Vec<_> = decls.iter().copied()
        .filter(|d| matches!(d.downcast::<IrDecl>().map(|d| d.view()), Ok(IrDeclView::Fdecl(_))))
        .map(decl_name)
        .filter(|&name| lifted_name(name).is_some_and(|base| !protected.contains(&base)))
        .map(|name| name.0.to_owned().erase()).collect();
    Obj::array(eligible.into_iter())
}

/// The functions in one image. Functions without a generated name retain that name.
pub(super) struct Symbols<'a> {
    pub decls: Vec<Ref<'a>>,
    aux: Vec<bool>,
    index: FxHashMap<Sym<'a>, usize>,
}

impl<'a> Symbols<'a> {
    pub fn new(decls: Vec<Ref<'a>>, mut is_aux: impl FnMut(Sym<'a>) -> bool) -> Self {
        let index = decls.iter().enumerate().map(|(i, &d)| (decl_name(d), i)).collect();
        let aux = decls.iter().map(|&d| is_aux(decl_name(d))).collect();
        Self { decls, aux, index }
    }

    pub fn find(&self, n: Sym<'_>) -> Option<usize> { mapped(&self.index, n) }

    /// A helper referred to as a value, in a type or in a constructed `Name` retains its identity.
    fn copy_use_sites(&self, candidates: &[Sym<'_>]) -> (Vec<usize>, Vec<usize>) {
        let mut eligible = vec![false; self.decls.len()];
        let mut referenced = vec![false; self.decls.len()];
        for &name in candidates {
            if let Some(i) = self.find(name) {
                // A nullary reference can read a module's cached value, whose identity is observable.
                let has_params = match self.decls[i].downcast::<IrDecl>().expect("an IR declaration").view() {
                    IrDeclView::Fdecl(f) => !f.xs().is_empty(),
                    IrDeclView::Extern(e) => !e.xs().is_empty(),
                };
                eligible[i] = self.aux[i] && has_params;
            }
        }
        let mut names = Constants::new(self);
        let mut data = FxHashSet::default();
        for (i, &decl) in self.decls.iter().enumerate() {
            objects(decl, decl, Role::Decl, false, &mut data, &mut |role, name, _| {
                if !matches!(role, Role::DefName) && let Some(i) = self.find(name) {
                    referenced[i] = true;
                    if !matches!(role, Role::DirectCall) { eligible[i] = false; }
                }
                true
            });
            if let Some(target) = names.name(i).and_then(|name| name.declaration) {
                eligible[target] = false;
            }
        }
        let foldable: Vec<_> = eligible.into_iter().enumerate().filter_map(|(i, eligible)| eligible.then_some(i)).collect();
        let unused_boxes = foldable.iter().copied().filter(|&i| {
            !referenced[i] && boxed_base(decl_name(self.decls[i])).is_some()
        }).collect();
        (foldable, unused_boxes)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Side { Ours, Stock }

/// A fingerprint of canonical code without symbol names, used to reject impossible candidates.
/// Only a decoded Name that refers to a local auxiliary can vary with the symbol pairing.
fn shape(d: Ref<'_>, name_literal: bool) -> u64 {
    use std::hash::{Hash, Hasher};
    fn visit(o: Ref<'_>, role: Role, name_literal: bool, hash: &mut impl Hasher) {
        if role.is_symbol() { return; }
        o.is_scalar().hash(hash);
        if o.is_scalar() {
            o.unbox().hash(hash);
            return;
        }
        o.obj_tag().hash(hash);
        match o.object_kind() {
            ObjKind::Ctor(t) => {
                let n = o.num_objs();
                n.hash(hash);
                if !name_literal || !matches!(role, Role::Literal) {
                    for i in 0..n { visit(o.field(i), role.field_of(o, t, i, n), name_literal, hash); }
                }
            }
            ObjKind::Array => {
                let item = role.item();
                let n = o.array_size();
                n.hash(hash);
                for i in 0..n { visit(o.array_get(i), item, name_literal, hash); }
            }
            ObjKind::String => o.bytes().hash(hash),
            _ => {}
        }
    }
    let mut hash = rustc_hash::FxHasher::default();
    name_literal.hash(&mut hash);
    visit(d, Role::Decl, name_literal, &mut hash);
    hash.finish()
}

struct Match<'a, 'f, Code, Global> {
    ours: &'a Symbols<'a>,
    stock: &'a Symbols<'a>,
    ours_constants: Constants<'a>,
    stock_constants: Constants<'a>,
    forward: Vec<Option<usize>>,
    reverse: Vec<Option<usize>>,
    pairs: Vec<(usize, usize)>,
    names_in_code: Vec<(usize, usize, usize)>,
    foldable: [&'f [usize]; 2],
    unused_stock_boxes: &'f [usize],
    code: Code,
    global: Global,
}

impl<'a, Code, Global> Match<'a, '_, Code, Global>
where
    Code: FnMut(Side, usize) -> Ref<'a>,
    Global: Fn(Sym<'a>, Sym<'a>) -> bool,
{
    fn name(&self, ours: Sym<'a>, stock: Sym<'a>) -> bool {
        match (self.ours.find(ours), self.stock.find(stock)) {
            (Some(a), Some(b)) => self.reverse[b] == Some(a),
            (None, None) => (self.global)(ours, stock),
            _ => false,
        }
    }

    /// Lambda lifting's cache runs before IR canonicalization, so different join
    /// parameter order can produce two copies. Both must match the same function
    /// and each other, with any differing direct callees subject to this rule too.
    fn same_stock_copy(&mut self, ours: usize, primary: usize, copy: usize) -> bool {
        if self.foldable[0].binary_search(&ours).is_err()
            || self.foldable[1].binary_search(&primary).is_err()
            || self.foldable[1].binary_search(&copy).is_err()
        {
            return false;
        }
        let a = (self.code)(Side::Stock, primary);
        let b = (self.code)(Side::Stock, copy);
        objects(a, b, Role::Decl, false, &mut FxHashSet::default(), &mut |role, a, b| {
            matches!(role, Role::DefName) || a == b || matches!(role, Role::DirectCall)
                && [a, b].into_iter().all(|n| self.stock.find(n).is_some_and(|i| self.foldable[1].binary_search(&i).is_ok()))
        })
    }

    fn extend(&mut self, a: usize, b: usize) -> bool {
        let mut pending = vec![(a, b)];
        while let Some((a, b)) = pending.pop() {
            if let Some(used) = self.reverse[b] {
                if used == a { continue; }
                return false;
            }
            if self.forward[a].is_some_and(|primary| !self.same_stock_copy(a, primary, b)) {
                return false;
            }
            if !(self.ours.aux[a] && self.stock.aux[b])
                && decl_name(self.ours.decls[a]) != decl_name(self.stock.decls[b])
            {
                return false;
            }
            let x = (self.code)(Side::Ours, a);
            let y = (self.code)(Side::Stock, b);
            self.forward[a].get_or_insert(b);
            self.reverse[b] = Some(a);
            self.pairs.push((a, b));
            let mut equal = |name_literal| {
                objects(x, y, Role::Decl, name_literal, &mut FxHashSet::default(), &mut |_, x, y| {
                    match (self.ours.find(x), self.stock.find(y)) {
                        (Some(a), Some(b)) => { pending.push((a, b)); true }
                        (None, None) => (self.global)(x, y),
                        _ => false,
                    }
                })
            };
            let ours_name = self.ours_constants.name(a);
            let stock_name = self.stock_constants.name(b);
            let target = |name: Option<&name_constants::NameValue>| name.and_then(|n| n.declaration);
            match (target(ours_name), target(stock_name)) {
                (Some(x), Some(y)) => {
                    if !equal(true) { return false; }
                    // The Name can check a symbol pairing but cannot itself introduce one.
                    self.names_in_code.push((self.pairs.len(), x, y));
                }
                (None, None) => {
                    if let (Some(x), Some(y)) = (ours_name, stock_name) {
                        if !x.value.borrow().eq(y.value.borrow()) { return false; }
                    }
                    if !equal(false) { return false; }
                }
                _ => return false,
            }
        }
        self.names_in_code.iter().all(|&(_, a, b)| {
            self.forward[a].is_none_or(|i| i == b) && self.reverse[b].is_none_or(|i| i == a)
        })
    }

    fn restore(&mut self, checkpoint: usize) {
        self.names_in_code.truncate(self.names_in_code.partition_point(|&(len, _, _)| len <= checkpoint));
        for (a, b) in self.pairs.drain(checkpoint..) {
            if self.forward[a] == Some(b) {
                self.forward[a] = None;
            }
            self.reverse[b] = None;
        }
    }

    fn omitted_stock_wrapper(&self, copy: usize) -> Option<usize> {
        if self.unused_stock_boxes.binary_search(&copy).is_err() { return None; }
        // Compare the stock wrappers in their original ABI order. Capture
        // canonicalization can permute the live wrapper's parameters because it
        // has call sites, while the unused wrapper's positions stay fixed.
        let body = self.stock.decls[copy];
        let callee = self.stock.find(boxed_forward(body)?)?;
        let folded = self.reverse[callee]?;
        for (i, &wrapper) in self.stock.decls.iter().enumerate() {
            let Some(ours) = self.reverse[i] else { continue };
            if self.forward[ours] != Some(i) { continue; }
            let Some(base) = boxed_base(decl_name(wrapper)).and_then(|n| self.stock.find(n)) else { continue };
            if base == callee || self.reverse[base] != Some(folded) { continue; }
            if boxed_forward(wrapper) != Some(decl_name(self.stock.decls[base])) { continue; }
            if objects(wrapper, body, Role::Decl, false, &mut FxHashSet::default(), &mut |role, a, b| {
                matches!(role, Role::DefName | Role::DirectCall) || a == b
            }) {
                return Some(ours);
            }
        }
        None
    }

    fn remaining_stock(&mut self, finish: &mut impl FnMut(&dyn Fn(Sym<'a>, Sym<'a>) -> bool) -> bool) -> bool {
        if self.pairs.len() == self.stock.decls.len() {
            return finish(&|a, b| self.name(a, b));
        }
        // Match the unboxed copies before proving that a spare wrapper only calls one.
        let unmatched = (0..self.stock.decls.len()).filter(|&i| self.reverse[i].is_none());
        let b = unmatched.clone().find(|i| self.unused_stock_boxes.binary_search(i).is_err())
            .or_else(|| unmatched.into_iter().next()).expect("an unmatched stock function");
        if self.foldable[1].binary_search(&b).is_err() {
            return false;
        }
        let checkpoint = self.pairs.len();
        for &a in self.foldable[0] {
            if self.extend(a, b) && self.remaining_stock(finish) {
                return true;
            }
            self.restore(checkpoint);
        }
        if let Some(a) = self.omitted_stock_wrapper(b) {
            // The live wrapper's existing pair remains its only match at any reference.
            self.reverse[b] = Some(a);
            self.pairs.push((a, b));
            if self.remaining_stock(finish) { return true; }
            self.restore(checkpoint);
        }
        false
    }

    /// Retain the originally named declaration when possible, then try other compatible
    /// auxiliaries. Undo that choice if later code or metadata requires a different pairing.
    fn remaining(
        &mut self, from: usize, shapes: &[u64], candidates: &FxHashMap<u64, Vec<usize>>,
        finish: &mut impl FnMut(&dyn Fn(Sym<'a>, Sym<'a>) -> bool) -> bool,
    ) -> bool {
        let Some(a) = (from..self.ours.decls.len()).find(|&i| self.forward[i].is_none()) else {
            return self.remaining_stock(finish);
        };
        let checkpoint = self.pairs.len();
        let group = &candidates[&shapes[a]];
        let same = self.stock.find(decl_name(self.ours.decls[a])).filter(|b| group.contains(b));
        for b in same.into_iter().chain(group.iter().copied().filter(|&b| Some(b) != same)) {
            if self.reverse[b].is_none() && self.extend(a, b) && self.remaining(a + 1, shapes, candidates, finish) {
                return true;
            }
            self.restore(checkpoint);
        }
        false
    }
}

/// The public API and initializer roots fix their descendants before we match disconnected helpers.
pub(super) fn bijection<'a>(
    ours: &'a Symbols<'a>, stock: &'a Symbols<'a>,
    code: impl FnMut(Side, usize) -> Ref<'a>,
    global: impl Fn(Sym<'a>, Sym<'a>) -> bool,
    roots: &[(Sym<'a>, Sym<'a>)],
    finish: impl FnMut(&dyn Fn(Sym<'a>, Sym<'a>) -> bool) -> bool,
) -> Option<Vec<(Sym<'a>, Sym<'a>)>> {
    if ours.decls.len() != stock.decls.len() { return None; }
    match_module(ours, stock, code, global, roots, finish, [&[], &[]], &[])
}

/// Match compiler-generated copies with the larger declaration set on the right.
pub(super) fn fold_duplicates<'a>(
    ours: &'a Symbols<'a>, stock: &'a Symbols<'a>,
    mut code: impl FnMut(Side, usize) -> Ref<'a>,
    global: impl Fn(Sym<'a>, Sym<'a>) -> bool,
    roots: &[(Sym<'a>, Sym<'a>)],
    mut finish: impl FnMut(&dyn Fn(Sym<'a>, Sym<'a>) -> bool) -> bool,
    candidates: [&[Sym<'a>]; 2],
) -> Option<Vec<(Sym<'a>, Sym<'a>)>> {
    if ours.decls.len() <= stock.decls.len() {
        return fold_right_duplicates(ours, stock, code, global, roots, finish, candidates);
    }
    let reversed_roots: Vec<_> = roots.iter().map(|&(a, b)| (b, a)).collect();
    let reversed_code = |side, i| code(match side { Side::Ours => Side::Stock, Side::Stock => Side::Ours }, i);
    let reversed_global = |b, a| global(a, b);
    let reversed_finish = |paired: &dyn Fn(Sym<'a>, Sym<'a>) -> bool| finish(&|a, b| paired(b, a));
    fold_right_duplicates(stock, ours, reversed_code, reversed_global, &reversed_roots, reversed_finish,
        [candidates[1], candidates[0]])
        .map(|pairs| pairs.into_iter().map(|(b, a)| (a, b)).collect())
}

fn fold_right_duplicates<'a>(
    ours: &'a Symbols<'a>, stock: &'a Symbols<'a>,
    code: impl FnMut(Side, usize) -> Ref<'a>,
    global: impl Fn(Sym<'a>, Sym<'a>) -> bool,
    roots: &[(Sym<'a>, Sym<'a>)],
    finish: impl FnMut(&dyn Fn(Sym<'a>, Sym<'a>) -> bool) -> bool,
    candidates: [&[Sym<'a>]; 2],
) -> Option<Vec<(Sym<'a>, Sym<'a>)>> {
    let excess = stock.decls.len().checked_sub(ours.decls.len()).filter(|&n| n != 0)?;
    let (ours_foldable, _) = ours.copy_use_sites(candidates[0]);
    let (stock_foldable, unused_stock_boxes) = stock.copy_use_sites(candidates[1]);
    if ours_foldable.is_empty() || stock_foldable.len() <= excess {
        return None;
    }
    match_module(ours, stock, code, global, roots, finish, [&ours_foldable, &stock_foldable], &unused_stock_boxes)
}

fn match_module<'a, 'f>(
    ours: &'a Symbols<'a>, stock: &'a Symbols<'a>,
    code: impl FnMut(Side, usize) -> Ref<'a>,
    global: impl Fn(Sym<'a>, Sym<'a>) -> bool,
    roots: &[(Sym<'a>, Sym<'a>)],
    mut finish: impl FnMut(&dyn Fn(Sym<'a>, Sym<'a>) -> bool) -> bool,
    foldable: [&'f [usize]; 2],
    unused_stock_boxes: &'f [usize],
) -> Option<Vec<(Sym<'a>, Sym<'a>)>> {
    let mut m = Match {
        ours, stock, forward: vec![None; ours.decls.len()], reverse: vec![None; stock.decls.len()],
        ours_constants: Constants::new(ours),
        stock_constants: Constants::new(stock),
        pairs: Vec::new(), names_in_code: Vec::new(), foldable, unused_stock_boxes, global, code,
    };
    for (a, b) in roots.iter().copied().chain(ours.decls.iter().zip(&ours.aux).filter_map(|(&d, &aux)| {
        (!aux).then(|| { let name = decl_name(d); (name, name) })
    })) {
        match (ours.find(a), stock.find(b)) {
            (Some(a), Some(b)) if m.extend(a, b) => {}
            (None, None) if (m.global)(a, b) => {}
            _ => return None,
        }
    }
    let mut stock_by_shape: FxHashMap<u64, Vec<usize>> = FxHashMap::default();
    for i in (0..stock.decls.len()).filter(|&i| m.reverse[i].is_none()) {
        let paired_name = m.stock_constants.name(i).and_then(|name| name.declaration).is_some();
        stock_by_shape.entry(shape((m.code)(Side::Stock, i), paired_name)).or_default().push(i);
    }
    let mut counts = FxHashMap::default();
    let mut shapes = vec![0; ours.decls.len()];
    for i in 0..ours.decls.len() {
        if m.forward[i].is_some() { continue; }
        let paired_name = m.ours_constants.name(i).and_then(|name| name.declaration).is_some();
        let hash = shape((m.code)(Side::Ours, i), paired_name);
        let group = stock_by_shape.get(&hash)?;
        let count = counts.entry(hash).or_insert(0);
        *count += 1;
        if *count > group.len() { return None; }
        shapes[i] = hash;
    }
    if !m.remaining(0, &shapes, &stock_by_shape, &mut finish) { return None; }
    Some(m.pairs.into_iter().filter_map(|(a, b)| {
        let a = decl_name(ours.decls[a]);
        let b = decl_name(stock.decls[b]);
        (a != b).then_some((a, b))
    }).collect())
}

/// Whether the by-name metadata `metadata` (each extension's entries, ours and stock's) agrees under the symbol
/// pairing `name`: the initializers' entries pairwise, the others as sets.
fn compatible_metadata<'a>(metadata: &[(&str, Vec<Ref<'a>>, Vec<Ref<'a>>)], name: &dyn Fn(Sym<'a>, Sym<'a>) -> bool) -> bool {
    const INIT: &str = "Lean.regularInitAttr";
    const BUILTIN_INIT: &str = "Lean.builtinInitAttr";
    metadata.iter().all(|(ext, a, b)| {
        if matches!(*ext, INIT | BUILTIN_INIT) {
            a.iter().zip(b).all(|(&x, &y)| same_init(x, y, name))
        } else {
            let pair = |p: Ref<'a>| p.downcast::<Prod<LeanName, Any>>().expect("metadata pair");
            a.iter().all(|&x| {
                let x = pair(x);
                b.iter().any(|&y| {
                    let y = pair(y);
                    name(Sym(x.fst()), Sym(y.fst())) && same(x.snd(), y.snd())
                })
            })
        }
    })
}

/// The renamed functions of the pairing `pairs`, from stock's names to ours, sorted.
fn renamed(pairs: Vec<(Sym<'_>, Sym<'_>)>) -> Vec<(String, String)> {
    let mut renamed: Vec<_> = pairs.into_iter().map(|(ours, stock)| (stock.0.to_string(), ours.0.to_string())).collect();
    renamed.sort();
    renamed
}

/// Whether the symbol pairing `name` pairs each name of ours with one of stock's and the other way round.
fn all_paired<'a>(eligible: &[Vec<Sym<'a>>; 2], name: &dyn Fn(Sym<'a>, Sym<'a>) -> bool) -> bool {
    eligible[0].iter().all(|&x| eligible[1].iter().any(|&y| name(x, y)))
        && eligible[1].iter().all(|&y| eligible[0].iter().any(|&x| name(x, y)))
}

/// The module's full difference from the toolchain IR. A successful rename has no
/// differences and records the function pairs, from stock's names to ours.
#[derive(Default, serde::Serialize)]
pub struct IrDifference {
    pub missing: Vec<String>,
    pub extra: Vec<String>,
    pub differ: Vec<String>,
    pub extensions: Vec<String>,
    pub renamed: Vec<(String, String)>,
    /// Canonical code for the first five differing functions.
    pub shown: Vec<(String, String, String)>,
}

impl IrDifference {
    pub fn is_empty(&self) -> bool {
        self.missing.is_empty() && self.extra.is_empty() && self.differ.is_empty() && self.extensions.is_empty()
    }
}

pub fn ir_difference<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, known: &[(Name, Name)],
) -> Result<IrDifference, String> {
    let id = rt.host.exts.artifacts.module_names.ids.get(module).copied()
        .ok_or_else(|| format!("no IR entries of {module}"))?;
    ensure_module_ir_by_id(rt, id);
    let mut ours: FxHashMap<String, Ref<'static>> = rt.host.exts.artifacts.module_ir_entries.get(&id)
        .ok_or_else(|| format!("no IR entries of {module}"))?
        .iter()
        .map(|&(ext_id, arr)| (rt.host.exts.artifacts.ext_names.name(ext_id).to_owned(), arr.get()))
        .collect();
    let olean = rt.host.im.find_olean(module).map_err(|e| format!("{e}"))?
        .ok_or_else(|| format!("stock's .olean of {module} is not on the search path"))?;
    let stock_ir = rt.host.im.find_ir(module).map_err(|e| format!("{e}"))?;
    let stock_root = stock_ir.as_ref().map_or(olean[2].root(), |ir| ir.root());
    let mut stock = Images::index_entries(stock_root.downcast::<ModuleData>().expect("ModuleData").entries().erase());
    const INIT: &str = "Lean.regularInitAttr";
    const BUILTIN_INIT: &str = "Lean.builtinInitAttr";
    const EXPORT: &str = "Lean.exportAttr";
    const EXTERN: &str = "Lean.externAttr";
    // Some code-generation metadata is in the private module data, not in the .ir entries.
    if let Some(id) = rt.host.exts.artifacts.module_names.ids.get(module).copied() {
        ensure_module_entries_by_id(rt, id);
    }
    if stock_ir.is_some() {
        let private = Images::index_entries(olean[2].root().downcast::<ModuleData>().expect("ModuleData").entries().erase());
        for attr in [BUILTIN_INIT, EXPORT, EXTERN] {
            if let Some(&a) = private.get(attr) { stock.insert(attr.to_owned(), a); }
            if let Some(ext_id) = rt.host.exts.artifacts.ext_names.get(attr)
                && let Some(a) = rt.host.exts.artifacts.module_names.ids.get(module)
                    .and_then(|id| rt.host.exts.artifacts.module_entries.get(id))
                    .and_then(|p| lookup_entry_part(&p[2], ext_id))
            {
                ours.insert(attr.to_owned(), a);
            }
        }
    } else if let Some(id) = rt.host.exts.artifacts.module_names.ids.get(module).copied() {
        ensure_module_cold_entries_by_id(rt, id);
        // Legacy module: `Section::Ir` holds `Lean.IR.declMapExt`, while other private entries live in `Section::Entries`/`Section::ColdEntries`.
        if let Some(private) = rt.host.exts.artifacts.module_entries.get(&id).map(|p| &p[2]) {
            for &(ext_id, a) in private.iter() {
                ours.entry(rt.host.exts.artifacts.ext_names.name(ext_id).to_owned()).or_insert(a.get());
            }
        }
        if let Some(private) = rt.host.exts.artifacts.module_cold_entries.get(&id).map(|p| &p[2]) {
            for &(ext_id, a) in private.iter() {
                ours.entry(rt.host.exts.artifacts.ext_names.name(ext_id).to_owned()).or_insert(a.get());
            }
        }
    }
    // The names of the module's code, which stock has in a field of each file (`ModuleData.extraConstNames`) and leap beside the entries: those of
    // the `.ir`, or of a file without one, and those that the `.olean` of a module with an `.ir` shows.
    let extra = lean_rt::region::module_data::EXTRA_CONST_NAMES;
    let mut code_names = vec![(ours.remove(EXTRA_CONST_NAMES_EXT), stock_root.field(extra))];
    if stock_ir.is_some() {
        ensure_module_cold_entries_by_id(rt, id);
        let shown = rt.host.exts.artifacts.ext_names.get(EXTRA_CONST_NAMES_EXT)
            .and_then(|ext_id| lookup_entry_part(&rt.host.exts.artifacts.module_cold_entries.get(&id)?[0], ext_id));
        code_names.push((shown, olean[0].root().field(extra)));
    }
    let code_names: Vec<[Vec<Sym<'static>>; 2]> = code_names.into_iter().map(|(ours, stock)| [ours, Some(stock)].map(|names| {
        names.map_or(Vec::new(), |a| (0..a.array_size()).map(|i| Sym::of(a.array_get(i))).collect())
    })).collect();
    let entries = |m: &FxHashMap<String, Ref<'static>>, k: &str| -> Vec<Ref<'static>> {
        m.get(k).map_or(Vec::new(), |&a| (0..a.array_size()).map(|i| a.array_get(i)).collect())
    };
    let ir = "Lean.IR.declMapExt";
    let [left, right] = [&ours, &stock].map(|m| entries(m, ir));
    let names: FxHashMap<_, _> = right.iter().map(|&d| (decl_name(d), d)).collect();
    let ours_names: FxHashSet<_> = left.iter().map(|&d| decl_name(d)).collect();
    let mut out = IrDifference::default();
    let canon = rt.find_str("Leap.canonIRDecl").expect("Leap.canonIRDecl");
    let canonical = |rt: &mut Rt<H<C>>, d: Ref<'_>| -> Result<Obj, String> {
        rt.call_objs(canon, vec![d.to_owned()]).map_err(|lean_rt::interp::Trap(t)| t)
    };
    for &d in &left {
        let n = decl_name(d);
        let Some(&e) = names.get(&n) else {
            out.extra.push(n.0.to_string());
            continue;
        };
        if same(d, e) { continue; }
        let a = canonical(rt, d)?;
        let b = canonical(rt, e)?;
        if same(a.borrow(), b.borrow()) { continue; }
        let name = n.0.to_string();
        if out.shown.len() < 5 {
            let f = rt.find_str("Lean.IR.declToString").expect("Lean.IR.declToString");
            let mut show = |o: Obj| -> Result<String, String> {
                let s = rt.call_objs(f, vec![o]).map_err(|lean_rt::interp::Trap(t)| t)?;
                Ok(s.borrow().str().to_owned())
            };
            out.shown.push((name.clone(), show(a)?, show(b)?));
        }
        out.differ.push(name);
    }
    out.missing = right.iter().map(|&d| decl_name(d)).filter(|n| !ours_names.contains(n)).map(|n| n.0.to_string()).collect();

    let mut exts: Vec<_> = ours.keys().chain(stock.keys()).filter(|k| k.as_str() != ir).collect();
    exts.sort();
    exts.dedup();
    let mut metadata = Vec::new();
    let mut fixed_difference = false;
    for ext in exts {
        let a = entries(&ours, ext);
        let b = entries(&stock, ext);
        let by_name = matches!(ext.as_str(), INIT | BUILTIN_INIT | EXPORT | EXTERN);
        let equal = a.len() == b.len() && a.iter().zip(&b).all(|(&x, &y)| same(x, y));
        if by_name {
            if !equal { out.extensions.push(ext.clone()); }
            fixed_difference |= a.len() != b.len();
            metadata.push((ext.as_str(), a, b));
            continue;
        }
        if equal { continue; }
        if matches!(ext.as_str(), "Lean.Compiler.LCNF.baseExt" | "Lean.Compiler.LCNF.monoExt" | "Lean.Compiler.LCNF.impureSigExt")
            && a.len() == b.len()
        {
            let mod_name = rt.elab().module;
            let env = environment(rt, mod_name).map_err(|lean_rt::interp::Trap(t)| t)?;
            let f = rt.find_str("Leap.sameLCNFEntries").expect("Leap.sameLCNFEntries");
            let name = rt.elab().n(ext);
            let n = lean_name_owned(&mut rt.host, name).erase();
            let (left, right) = (ours[ext].to_owned(), stock[ext].to_owned());
            let value = helper_obj(rt, f, [env.into_obj(), n, left, right, Obj::scalar(0)]).map_err(|lean_rt::interp::Trap(t)| t)?;
            let same = est_value_obj(rt, value, "LCNF comparison").map_err(|lean_rt::interp::Trap(t)| t)?;
            if same.borrow().downcast::<Bool>().expect("Bool").get() { continue; }
        }
        out.extensions.push(ext.clone());
        fixed_difference = true;
    }
    if code_names.iter().any(|[ours, stock]| ours != stock) { out.extensions.push(EXTRA_CONST_NAMES_EXT.to_owned()); }
    if out.is_empty() || fixed_difference {
        return Ok(out);
    }
    // Renamed functions have their places in the lists by their names.
    let same_code_names = |name: &dyn Fn(_, _) -> bool| code_names.iter().all(|lists| all_paired(lists, name));

    let make_symbols = |rt: &mut Rt<H<C>>, decls| Symbols::new(decls, |key: Sym<'_>| {
        let n = native_name_ref(&mut rt.host, key.0);
        let names = &rt.elab().m.st_ref().names;
        crate::build::equiv::auxiliary(names, n)
    });
    let [left, right] = [left, right].map(|ds| make_symbols(rt, ds));
    let mut roots = Vec::new();
    for (_, a, b) in metadata.iter().filter(|(ext, _, _)| matches!(*ext, INIT | BUILTIN_INIT)) {
        for (&a, &b) in a.iter().zip(b) {
            same_init(a, b, |a, b| { roots.push((a, b)); true });
        }
    }
    let known: Vec<_> = known.iter().map(|&(a, b)| [a, b].map(|n| lean_name_owned(&mut rt.host, n))).collect();
    let mut mappings: FxHashMap<_, _> = known.iter().map(|[a, b]| (Sym(a.borrow()), Sym(b.borrow()))).collect();
    // Imported renames and declaration-derived roots must be injective. Local IR copies are checked
    // from their code and use sites below.
    let mut unique = FxHashSet::default();
    let shared: FxHashSet<_> = mappings.values().copied().filter(|n| !unique.insert(*n)).collect();
    mappings.retain(|_, ours| !shared.contains(ours));
    for (&stock, &ours) in &mappings {
        if left.find(ours).is_some() && right.find(stock).is_some() {
            roots.push((ours, stock));
        }
    }
    let left_code: Vec<std::cell::OnceCell<Obj>> = (0..left.decls.len()).map(|_| Default::default()).collect();
    let right_code: Vec<std::cell::OnceCell<Obj>> = (0..right.decls.len()).map(|_| Default::default()).collect();
    let mut error = None;
    let pairs = bijection(&left, &right, |side, i| {
        let (cache, source) = match side {
            Side::Ours => (&left_code[i], left.decls[i]),
            Side::Stock => (&right_code[i], right.decls[i]),
        };
        if cache.get().is_none() {
            match canonical(rt, source) {
                Ok(d) => { let _ = cache.set(d); }
                Err(e) => error = Some(e),
            }
        }
        cache.get().map_or(source, Obj::borrow)
    }, |a, b| same_import(a, b, &mappings), &roots, |name| compatible_metadata(&metadata, name) && same_code_names(name)).map(renamed);
    if let Some(error) = error { return Err(error); }
    let current = rt.elab().module;
    let module_names: Vec<_> = rt.elab().m.module_constants(current, true).into_iter().map(|n| lean_name_owned(&mut rt.host, n)).collect();
    let pairs = if pairs.is_none() && stock_ir.is_some() {
        let array = |a: Ref<'static>| (0..a.array_size()).map(move |i| a.array_get(i));
        let mut protected = [Vec::new(), Vec::new()];
        // The olean's IR entries include the compiler's public signatures, even
        // when the corresponding bodies live in the separate IR image.
        for level in &olean {
            if let Some(ds) = Images::entries(level.root(), ir) {
                protected[1].extend(array(ds).map(decl_name));
            }
            protected[1].extend(level.root().downcast::<ModuleData>().expect("ModuleData").const_names().iter().map(Sym));
        }
        if let Some(id) = rt.host.exts.artifacts.module_names.ids.get(module).copied() {
            ensure_module_entries_by_id(rt, id);
            if let Some(ext_id) = rt.host.exts.artifacts.ext_names.get(ir)
                && let Some(levels) = rt.host.exts.artifacts.module_entries.get(&id)
            {
                for level in levels {
                    if let Some(ds) = lookup_entry_part(level, ext_id) {
                        protected[0].extend(array(ds).map(decl_name));
                    }
                }
            }
        }
        protected[0].extend(module_names.iter().map(|n| Sym(n.borrow())));
        for (ext, ours, stock) in &metadata {
            for (out, entries) in protected.iter_mut().zip([ours, stock]) {
                for &entry in entries {
                    let entry = entry.downcast::<Prod<LeanName, Any>>().expect("metadata pair");
                    out.push(Sym(entry.fst()));
                    if matches!(*ext, INIT | BUILTIN_INIT) {
                        out.push(Sym::of(entry.snd()));
                    }
                }
            }
        }
        let [ours, stock] = protected;
        let allowed = [closure_candidates(&left.decls, ours), closure_candidates(&right.decls, stock)];
        let [ours_count, stock_count] = allowed.each_ref().map(|a| a.borrow().array_size());
        if ours_count.min(stock_count) > 0 && left.decls.len() - ours_count == right.decls.len() - stock_count {
            let canon = rt.find_str("Leap.canonIRClosures").expect("Leap.canonIRClosures");
            let canonical = |rt: &mut Rt<H<C>>, symbols: &Symbols<'_>, allowed: &Obj| {
                let decls = Obj::array(symbols.decls.iter().map(|&d| d.to_owned()));
                rt.call_objs(canon, vec![decls, allowed.clone()]).map_err(|lean_rt::interp::Trap(t)| t)
            };
            let a = canonical(rt, &left, &allowed[0])?;
            let b = canonical(rt, &right, &allowed[1])?;
            let eligible = allowed.each_ref().map(|names| {
                let names = names.borrow();
                (0..names.array_size()).map(|i| Sym::of(names.array_get(i))).collect::<Vec<_>>()
            });
            let code = |side, i| match side { Side::Ours => a.borrow().array_get(i), Side::Stock => b.borrow().array_get(i) };
            let global = |a, b| same_import(a, b, &mappings);
            let finish = |name: &dyn Fn(_, _) -> bool| compatible_metadata(&metadata, name) && same_code_names(name) && all_paired(&eligible, name);
            if left.decls.len() == right.decls.len() {
                bijection(&left, &right, code, global, &roots, finish).map(renamed)
            } else {
                fold_duplicates(&left, &right, code, global, &roots, finish, [&eligible[0], &eligible[1]]).map(renamed)
            }
        } else {
            None
        }
    } else {
        pairs
    };
    if let Some(renamed) = pairs {
        return Ok(IrDifference { renamed, ..IrDifference::default() });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::view::{Array, Nat, Opt, Str};
    use lean_rt::views::{
        IrArg, IrCtorInfo, IrDecl, IrDeclInfo, IrExpr, IrFnBody, IrLitVal, IrParam, IrType,
    };

    fn name(n: &str) -> Obj<LeanName> {
        Obj::<LeanName>::of_str(n)
    }

    fn decl_info() -> Obj<IrDeclInfo> {
        Obj::<IrDeclInfo>::new(Obj::<Opt<LeanName>>::none(), Obj::<Nat>::small(0), Obj::<Nat>::small(0))
    }

    fn decl(name: Obj<LeanName>, value: Obj<IrExpr>) -> Obj {
        decl_with_params(name, value, Obj::<Array<IrParam>>::array_of(std::iter::empty()))
    }

    fn decl_with_params(name: Obj<LeanName>, value: Obj<IrExpr>, params: Obj<Array<IrParam>>) -> Obj {
        let variable = Obj::<Nat>::small(0);
        let ret = Obj::<IrFnBody>::ret(Obj::<IrArg>::var(variable.clone()));
        let body = Obj::<IrFnBody>::vdecl(variable, Obj::<IrType>::uint64(), value, ret);
        Obj::<IrDecl>::fdecl(name, params, Obj::<IrType>::uint64(), body, decl_info()).erase()
    }

    fn constant(n: Obj<LeanName>, value: usize) -> Obj {
        decl(n, Obj::<IrExpr>::lit(Obj::<IrLitVal>::num_(Obj::<Nat>::small(value))))
    }

    #[test]
    fn a_public_signature_keeps_the_lifted_function_and_its_boxed_wrapper_fixed() {
        let decls = ["make._lam_0", "make._lam_0._boxed", "make._lam_1", "made_by_user"]
            .map(|n| constant(name(n), 0));
        let decls = decls.each_ref().map(|d| d.borrow());
        let allowed = closure_candidates(&decls, [decl_name(decls[1])]);
        let allowed = allowed.borrow();
        assert_eq!(allowed.array_size(), 1);
        assert!(Sym::of(allowed.array_get(0)) == decl_name(decls[2]));
    }

    fn call(n: &str, target: Obj<LeanName>) -> Obj {
        decl(name(n), Obj::<IrExpr>::fap(target, Obj::<Array<IrArg>>::array_of(std::iter::empty())))
    }

    fn compare_copies(a: &[Obj], b: &[Obj]) -> Option<Vec<(String, String)>> {
        fn symbols(decls: &[Obj]) -> Symbols<'_> {
            Symbols::new(decls.iter().map(Obj::borrow).collect(), |name| lifted_name(name).is_some())
        }
        let (a, b) = (symbols(a), symbols(b));
        let allowed = [&a, &b].map(|s| closure_candidates(&s.decls, []));
        let names = allowed.each_ref().map(|a| {
            let a = a.borrow();
            (0..a.array_size()).map(|i| Sym::of(a.array_get(i))).collect::<Vec<_>>()
        });
        fold_duplicates(&a, &b, |side, i| match side { Side::Ours => a.decls[i], Side::Stock => b.decls[i] },
            |x, y| x == y, &[], |_| true, [&names[0], &names[1]])
            .map(|pairs| pairs.into_iter().map(|(a, b)| (a.0.to_string(), b.0.to_string())).collect())
    }

    fn unary_copy(n: &str, value: Obj<IrExpr>) -> Obj {
        let param = Obj::<IrParam>::new(Obj::<Nat>::small(1), false, Obj::<IrType>::uint64());
        decl_with_params(name(n), value, Obj::<Array<IrParam>>::array_of([param].into_iter()))
    }

    fn call_copy(n: &str, target: &str) -> Obj {
        let arg = Obj::<IrArg>::var(Obj::<Nat>::small(1));
        unary_copy(n, Obj::<IrExpr>::fap(name(target), Obj::<Array<IrArg>>::array_of([arg].into_iter())))
    }

    fn copy_body(n: &str, literal: usize) -> Obj {
        unary_copy(n, Obj::<IrExpr>::lit(Obj::<IrLitVal>::num_(Obj::<Nat>::small(literal))))
    }

    fn pap_copy(n: &str) -> Obj {
        decl(name("value"), Obj::<IrExpr>::pap(name(n), Obj::<Array<IrArg>>::array_of(std::iter::empty())))
    }

    #[test]
    fn ir_folds_duplicate_stock_closures_and_their_boxed_wrappers() {
        let a = "f._lam_1";
        let b = "f._lam_2";
        let x = "f._lam_1._boxed";
        let y = "f._lam_2._boxed";
        let ours = [call_copy("left", a), call_copy("right", a), copy_body(a, 8), call_copy(x, a)];
        let stock = [
            call_copy("left", a), call_copy("right", b), copy_body(a, 8), copy_body(b, 8),
            call_copy(x, a), call_copy(y, b),
        ];
        assert_eq!(compare_copies(&ours, &stock), Some(vec![(a.into(), b.into()), (x.into(), y.into())]));
        let mut stock = stock;
        stock[3] = copy_body(b, 9);
        assert!(compare_copies(&ours, &stock).is_none());
    }

    fn capturing_pap_copy(caller: &str, callee: &str) -> Obj {
        let arg = Obj::<IrArg>::var(Obj::<Nat>::small(1));
        unary_copy(caller, Obj::<IrExpr>::pap(name(callee), Obj::<Array<IrArg>>::array_of([arg].into_iter())))
    }

    #[test]
    fn executable_checks_forwarded_captures() {
        let scoped = Obj::<LeanName>::num(Obj::of_str("f._lam_1._@.M._hyg"), Obj::<Nat>::small(2));
        let boxed = lean_rt::name::mk_str(scoped.clone(), "_boxed");
        let eager = "g._elam_2._at_.h.spec_1";
        let a = [
            constant(name("f._lam_0"), 0),
            decl(scoped.clone(), Obj::<IrExpr>::fap(name("f._lam_0"), Obj::<Array<IrArg>>::array_of(std::iter::empty()))),
            decl(boxed.clone(), Obj::<IrExpr>::fap(scoped, Obj::<Array<IrArg>>::array_of(std::iter::empty()))),
        ];
        let b = [
            call(eager, boxed), capturing_pap_copy("anotherHelper", eager),
            call("publicEntry", name("anotherHelper")), call("unrelated", name("publicEntry")),
        ];
        let empty = Obj::array(std::iter::empty());
        let constants = Obj::array([name("publicEntry").erase()].into_iter());
        let mut graph = executable::Forwarders::default();
        graph.module(0, empty.borrow(), a.iter().map(Obj::borrow), |_| [None; 2]);
        graph.module(1, constants.borrow(), b.iter().map(Obj::borrow), |_| [Some("ours"), Some("stock")]);
        let mut affected = FxHashMap::default();
        graph.affected([decl_name(a[0].borrow())].into_iter().collect(), |name, owner, aliases| {
            affected.insert(name, (owner, aliases));
        });
        assert_eq!(affected.len(), 4);
        for d in &a[1..] {
            assert_eq!(affected[&decl_name(d.borrow())], (0, [None; 2]));
        }
        for d in &b[..2] {
            assert_eq!(affected[&decl_name(d.borrow())], (1, [Some("ours"), Some("stock")]));
        }
    }

    #[test]
    fn ir_folds_duplicate_capturing_pap_closures() {
        let a = "f._lam_1";
        let b = "f._lam_2";
        let x = "f._lam_1._boxed";
        let y = "f._lam_2._boxed";
        let ours = [capturing_pap_copy("left", x), capturing_pap_copy("right", x), copy_body(a, 8), call_copy(x, a)];
        let stock = [
            capturing_pap_copy("left", x), capturing_pap_copy("right", y),
            copy_body(a, 8), copy_body(b, 8), call_copy(x, a), call_copy(y, b),
        ];
        assert_eq!(compare_copies(&ours, &stock), Some(vec![(x.into(), y.into()), (a.into(), b.into())]));
    }

    #[test]
    fn ir_does_not_fold_a_first_class_stock_closure() {
        let a = "f._lam_1";
        let b = "f._lam_2";
        let ours = [call_copy("left", a), call_copy("right", a), pap_copy(a), copy_body(a, 8)];
        let stock = [call_copy("left", a), call_copy("right", b), pap_copy(b), copy_body(a, 8), copy_body(b, 8)];
        assert!(compare_copies(&ours, &stock).is_none());
    }

    #[test]
    fn ir_omits_the_unused_boxed_wrapper_of_a_folded_copy() {
        let a = "f._lam_1";
        let b = "f._lam_2";
        let x = "f._lam_1._boxed";
        let y = "f._lam_2._boxed";
        let mut ours = vec![call_copy("left", a), call_copy("right", a), pap_copy(x), copy_body(a, 8), call_copy(x, a)];
        let mut stock = vec![
            call_copy("left", a), call_copy("right", b), pap_copy(x), copy_body(a, 8), copy_body(b, 8),
            call_copy(x, a), call_copy(y, b),
        ];
        assert_eq!(compare_copies(&ours, &stock), Some(vec![(a.into(), b.into()), (x.into(), y.into())]));
        ours.push(call_copy("invokeBoxed", x));
        stock.push(call_copy("invokeBoxed", y));
        assert!(compare_copies(&ours, &stock).is_none());
    }

    #[test]
    fn ir_folds_our_duplicate_closure_and_omits_its_unused_boxed_wrapper() {
        let a = "f._lam_1";
        let b = "f._lam_2";
        let x = "f._lam_1._boxed";
        let y = "f._lam_2._boxed";
        let stock = [call_copy("left", a), call_copy("right", a), pap_copy(x), copy_body(a, 8), call_copy(x, a)];
        let ours = [
            call_copy("left", a), call_copy("right", b), pap_copy(x), copy_body(a, 8), copy_body(b, 8),
            call_copy(x, a), call_copy(y, b),
        ];
        assert_eq!(compare_copies(&ours, &stock), Some(vec![(b.into(), a.into()), (y.into(), x.into())]));
    }

    #[test]
    fn ir_does_not_fold_our_first_class_duplicate_closure() {
        let a = "f._lam_1";
        let b = "f._lam_2";
        let stock = [call_copy("left", a), call_copy("right", a), pap_copy(a), copy_body(a, 8)];
        let ours = [call_copy("left", a), call_copy("right", b), pap_copy(b), copy_body(a, 8), copy_body(b, 8)];
        assert!(compare_copies(&ours, &stock).is_none());
    }

    fn name_constant(n: &str, prefix: &str, suffix: usize, rc: Option<usize>) -> Obj {
        let var = |i| Obj::<IrArg>::var(Obj::<Nat>::small(i));
        let app = |f, args: [Obj<IrArg>; 2]| Obj::<IrExpr>::fap(name(f), Obj::<Array<IrArg>>::array_of(args.into_iter()));
        let store = |i, ty, expr, body| Obj::<IrFnBody>::vdecl(Obj::<Nat>::small(i), ty, expr, body);
        let mut body = store(3, Obj::<IrType>::tobject(), app("Lean.Name.num._override", [var(1), var(2)]), Obj::<IrFnBody>::ret(var(3)));
        if let Some(count) = rc {
            body = Obj::<IrFnBody>::inc(Obj::<Nat>::small(1), Obj::<Nat>::small(count), false, false, body);
        }
        body = store(2, Obj::<IrType>::tagged(), Obj::<IrExpr>::lit(Obj::<IrLitVal>::num_(Obj::<Nat>::small(suffix))), body);
        body = store(1, Obj::<IrType>::tobject(), app("Lean.Name.str._override", [var(4), var(0)]), body);
        let anonymous = Obj::<IrCtorInfo>::new(
            name("Lean.Name.anonymous._impl"),
            Obj::<Nat>::small(0),
            Obj::<Nat>::small(0),
            Obj::<Nat>::small(0),
            Obj::<Nat>::small(0),
        );
        body = store(4, Obj::<IrType>::tagged(), Obj::<IrExpr>::ctor_(anonymous, Obj::<Array<IrArg>>::array_of(std::iter::empty())), body);
        body = store(0, Obj::<IrType>::object(), Obj::<IrExpr>::lit(Obj::<IrLitVal>::str_(Obj::<Str>::string_of(prefix))), body);
        Obj::<IrDecl>::fdecl(
            name(n),
            Obj::<Array<IrParam>>::array_of(std::iter::empty()),
            Obj::<IrType>::tobject(),
            body,
            decl_info(),
        )
        .erase()
    }

    fn numeric_name(prefix: &str, suffix: usize) -> Obj<LeanName> {
        let prefix = Obj::<LeanName>::str(Obj::<LeanName>::anonymous_impl(), Obj::<Str>::string_of(prefix));
        Obj::<LeanName>::num(prefix, Obj::<Nat>::small(suffix))
    }

    fn compare(a: &[Obj], b: &[Obj]) -> Option<Vec<(String, String)>> {
        fn symbols(ds: &[Obj]) -> Symbols<'_> {
            Symbols::new(ds.iter().map(Obj::borrow).collect(), |n| {
                let name = n.0.to_string();
                name.contains("._closed_") || name.starts_with("_aux_")
            })
        }
        let (a, b) = (symbols(a), symbols(b));
        bijection(&a, &b, |side, i| match side { Side::Ours => a.decls[i], Side::Stock => b.decls[i] }, |a, b| a == b, &[], |_| true)
            .map(|pairs| pairs.into_iter().map(|(a, b)| (a.0.to_string(), b.0.to_string())).collect())
    }

    #[test]
    fn ir_auxiliary_rename() {
        let old = name("f._closed_1");
        let new = name("f._closed_3");
        let stock = [call("f", old.clone()), constant(old, 4)];
        let ours = [constant(new.clone(), 4), call("f", new)];
        assert_eq!(compare(&ours, &stock), Some(vec![("f._closed_3".into(), "f._closed_1".into())]));
        assert_eq!(compare(&stock, &ours), Some(vec![("f._closed_1".into(), "f._closed_3".into())]));
        let imported = [name("g.match_1"), name("g.match_2"), name("g.match_1._redArg"), name("g.match_2._redArg")];
        let [old, new, old_wrapper, new_wrapper] = imported.each_ref().map(|n| Sym(n.borrow()));
        let aliases = FxHashMap::from_iter([(old, new)]);
        assert!(same_import(new_wrapper, old_wrapper, &aliases));
        assert!(!same_import(old_wrapper, old_wrapper, &aliases));
    }

    #[test]
    fn ir_auxiliary_body_change() {
        let old = name("f._closed_1");
        let new = name("f._closed_3");
        let stock = [call("f", old.clone()), constant(old, 4)];
        let ours = [call("f", new.clone()), constant(new, 5)];
        assert!(compare(&ours, &stock).is_none());
    }

    #[test]
    fn ir_imported_reduced_arity_with_macro_scopes() {
        let num = |p, n| Obj::<LeanName>::num(p, Obj::<Nat>::small(n));
        let string = |p, s| Obj::<LeanName>::str(p, Obj::<Str>::string_of(s));
        let scoped = |base, context, scope, boxed| {
            let scope_tail = num(num(Obj::<LeanName>::of_str(base), context), 4);
            let scope_tail = string(string(scope_tail, "B"), "_hyg");
            let symbol = num(scope_tail, scope);
            if boxed { string(symbol, "_boxed") } else { symbol }.erase()
        };
        fn key(n: &Obj) -> Sym<'_> { Sym::of(n.borrow()) }
        let old = scoped("f._@.A", 20, 1, false);
        let new = scoped("f._@.A", 32, 2, false);
        let aliases = FxHashMap::from_iter([(key(&old), key(&new))]);
        for boxed in [false, true] {
            let old_wrapper = scoped("f._redArg._@.A", 20, 1, boxed);
            let new_wrapper = scoped("f._redArg._@.A", 32, 2, boxed);
            let equal = |other: &Obj| same_import(key(other), key(&old_wrapper), &aliases);
            assert!(equal(&new_wrapper));
            assert!(!equal(&old_wrapper));
            assert!(!equal(&scoped("f._redArg._@.A", 32, 1, boxed)));
            assert!(!equal(&scoped("f._redArg._@.A", 32, 2, !boxed)));
            assert!(!equal(&scoped("f._other._@.A", 32, 2, boxed)));
            assert!(!equal(&scoped("f._redArg._@.Other", 32, 2, boxed)));
        }
    }

    #[test]
    fn ir_renamed_inductive_constructor() {
        let make = |ctor: &str, index: usize| {
            let info = Obj::<IrCtorInfo>::new(
                name(ctor),
                Obj::<Nat>::small(index),
                Obj::<Nat>::small(0),
                Obj::<Nat>::small(0),
                Obj::<Nat>::small(0),
            );
            decl(name("f"), Obj::<IrExpr>::ctor_(info, Obj::<Array<IrArg>>::array_of(std::iter::empty())))
        };
        let old_ctor = "Packet._hyg.1.mk";
        let new_ctor = "Packet._hyg.2.mk";
        let stock = make(old_ctor, 0);
        let ours = make(new_ctor, 0);
        let changed_tag = make(new_ctor, 1);
        let wrong_ctor = make("Packet._hyg.2.other", 0);
        let old_packet = name("Packet._hyg.1");
        let new_packet = name("Packet._hyg.2");
        let aliases = FxHashMap::from_iter([(Sym(old_packet.borrow()), Sym(new_packet.borrow()))]);
        let equal = |other: &Obj| {
            objects(other.borrow(), stock.borrow(), Role::Decl, false, &mut FxHashSet::default(), &mut |_, a, b| same_import(a, b, &aliases))
        };
        assert!(equal(&ours));
        assert!(!equal(&changed_tag));
        assert!(!equal(&wrong_ctor));
    }

    #[test]
    fn ir_two_stock_symbols_cannot_share_a_target() {
        let a = name("f._closed_1");
        let b = name("f._closed_2");
        let stock = [call("f", a.clone()), call("g", b.clone()), constant(a, 4), constant(b, 4)];
        let a = name("f._closed_3");
        let b = name("f._closed_4");
        let ours = [call("f", a.clone()), call("g", a.clone()), constant(a, 4), constant(b, 4)];
        assert!(compare(&ours, &stock).is_none());
    }

    #[test]
    fn ir_constructed_name_uses_the_existing_pair() {
        let old = numeric_name("_aux_stock", 9);
        let new = numeric_name("_aux_ours", 5);
        let stock = [call("invoke", old.clone()), constant(old, 4), name_constant("readName", "_aux_stock", 9, Some(1))];
        let ours = [call("invoke", new.clone()), constant(new, 4), name_constant("readName", "_aux_ours", 5, Some(1))];
        assert_eq!(compare(&ours, &stock), Some(vec![("_aux_ours.5".into(), "_aux_stock.9".into())]));
        assert_eq!(compare(&stock, &ours), Some(vec![("_aux_stock.9".into(), "_aux_ours.5".into())]));

        // A name for a different paired symbol cannot change that pairing.
        let mut stock = Vec::from(stock);
        let mut ours = Vec::from(ours);
        stock.push(constant(numeric_name("_aux_other", 1), 7));
        ours.push(constant(numeric_name("_aux_other", 2), 7));
        ours[2] = name_constant("readName", "_aux_other", 2, Some(1));
        assert!(compare(&ours, &stock).is_none());

        ours[2] = name_constant("readName", "_aux_ours", 5, Some(2));
        assert!(compare(&ours, &stock).is_none());
    }

    #[test]
    fn ir_unchanged_name_cannot_refer_to_a_renamed_symbol() {
        let a = numeric_name("_aux_name", 1);
        let b = numeric_name("_aux_name", 2);
        let get_name = name_constant("readName", "_aux_name", 1, None);
        let stock = [call("invoke", a.clone()), constant(a.clone(), 4), constant(b.clone(), 7), get_name.clone()];
        let ours = [call("invoke", b.clone()), constant(a, 7), constant(b, 4), get_name];
        assert!(compare(&ours, &stock).is_none());
    }

    #[test]
    fn ir_constructed_name_in_disconnected_helper() {
        let old = numeric_name("_aux_stock", 9);
        let new = numeric_name("_aux_ours", 5);
        let stock = [call("invoke", old.clone()), constant(old, 4), name_constant("f._closed_1", "_aux_stock", 9, None)];
        let ours = [call("invoke", new.clone()), constant(new, 4), name_constant("f._closed_3", "_aux_ours", 5, None)];
        assert_eq!(compare(&ours, &stock), Some(vec![
            ("_aux_ours.5".into(), "_aux_stock.9".into()),
            ("f._closed_3".into(), "f._closed_1".into()),
        ]));
    }

    #[test]
    fn ir_unpaired_names_do_not_create_candidate_permutations() {
        let mut ours: Vec<_> = (0..5).map(|i| name_constant(&format!("f._closed_{i}"), "same", 0, None)).collect();
        let mut stock = ours.clone();
        ours.push(name_constant("f._closed_5", "ours", 0, None));
        stock.push(name_constant("f._closed_5", "stock", 0, None));

        fn symbols(ds: &[Obj]) -> Symbols<'_> { Symbols::new(ds.iter().map(Obj::borrow).collect(), |_| true) }
        let (ours, stock) = (symbols(&ours), symbols(&stock));
        let mut reads = 0;
        let pairs = bijection(&ours, &stock, |side, i| {
            reads += 1;
            match side {
                Side::Ours => ours.decls[i],
                Side::Stock => stock.decls[i],
            }
        }, |a, b| a == b, &[], |_| true);

        assert!(pairs.is_none());
        assert_eq!(reads, ours.decls.len() + stock.decls.len());
    }

    #[test]
    fn ir_keeps_unpaired_names_and_other_literals_exact() {
        let old = [name_constant("readName", "_aux_stock", 9, None)];
        let new = [name_constant("readName", "_aux_ours", 5, None)];
        assert!(compare(&new, &old).is_none());

        // The printed forms match, but the dotted string is a single component.
        let old = [old[0].clone(), constant(name("_aux_stock.9"), 1)];
        let new = [new[0].clone(), constant(name("_aux_ours.5"), 1)];
        assert!(compare(&new, &old).is_none());

        let str_constant = |text| decl(name("readString"), Obj::<IrExpr>::lit(Obj::<IrLitVal>::str_(Obj::<Str>::string_of(text))));
        assert!(compare(&[str_constant("_aux_ours.5")], &[str_constant("_aux_stock.9")]).is_none());
    }
}
