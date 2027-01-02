//! Decode the IR that Lean emits for a closed Name literal.
#![forbid(unsafe_code)]
use super::{Sym, Symbols};
use lean_rt::{
    ir::Ty,
    obj::*,
    view::{Nat, Str},
    views::{
        IrArgView, IrDecl, IrDeclView, IrExpr, IrExprView, IrFnBodyView, IrLitValView, IrType,
        Name as LeanName, NameView,
    },
};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy)]
enum NameConstructor {
    Str,
    Num,
    MkStr(usize),
}

/// The prefix and last component of a name whose last component is a string.
fn string_component(n: Ref<'_, LeanName>) -> Option<(Ref<'_, LeanName>, &str)> {
    match n.view() {
        NameView::Str(x) => Some((x.pre(), x.str().as_str())),
        _ => None,
    }
}

fn name_namespace(n: Ref<'_, LeanName>) -> bool {
    let Some((lean, name)) = string_component(n) else { return false; };
    let Some((root, namespace)) = string_component(lean) else { return false; };
    matches!(root.view(), NameView::Anonymous) && namespace == "Lean" && name == "Name"
}

fn name_constructor(n: Ref<'_, LeanName>) -> Option<NameConstructor> {
    use NameConstructor::*;
    let (prefix, last) = string_component(n)?;
    let (prefix, last, overridden) = if last == "_override" {
        let (prefix, last) = string_component(prefix)?;
        (prefix, last, true)
    } else {
        (prefix, last, false)
    };
    if !name_namespace(prefix) { return None; }
    match (last, overridden) {
        ("str", true) | ("mkStr", false) => Some(Str),
        ("num", true) | ("mkNum", false) => Some(Num),
        ("mkStr1", false) => Some(MkStr(1)),
        ("mkStr2", false) => Some(MkStr(2)),
        ("mkStr3", false) => Some(MkStr(3)),
        ("mkStr4", false) => Some(MkStr(4)),
        ("mkStr5", false) => Some(MkStr(5)),
        ("mkStr6", false) => Some(MkStr(6)),
        ("mkStr7", false) => Some(MkStr(7)),
        ("mkStr8", false) => Some(MkStr(8)),
        _ => None,
    }
}

fn anonymous_constructor(n: Ref<'_, LeanName>) -> bool {
    let Some((prefix, last)) = string_component(n) else { return false; };
    // The lowered implementation of Name carries its computed hash in non-scalar constructors.
    let ctor = if last == "_impl" { prefix } else { n };
    string_component(ctor).is_some_and(|(prefix, last)| name_namespace(prefix) && last == "anonymous")
}

/// The straight-line fragment that constructs closed values: its result variable. Variables are IR's VarIds.
fn closed_body<'a>(
    decl: Ref<'a>,
    mut binding: impl FnMut(Ref<'a, Nat>, Ref<'a, IrType>, Ref<'a, IrExpr>) -> Option<()>,
) -> Option<Ref<'a, Nat>> {
    let IrDeclView::Fdecl(fdecl) = decl.downcast::<IrDecl>().ok()?.view() else { return None; };
    if !fdecl.xs().is_empty() { return None; }
    let mut body = fdecl.body();
    loop {
        body = match body.view() {
            IrFnBodyView::Vdecl(v) => {
                binding(v.x(), v.ty(), v.e())?;
                v.b()
            }
            IrFnBodyView::Inc(v) => v.b(),
            IrFnBodyView::Dec(v) => v.b(),
            IrFnBodyView::Ret(v) => {
                return match v.x().view() {
                    IrArgView::Var(x) => Some(x.id_()),
                    IrArgView::Erased => None,
                };
            }
            _ => return None,
        };
    }
}

#[derive(Clone)]
enum Constant {
    Name(Obj<LeanName>),
    Str(Obj<Str>),
    Nat(Obj<Nat>),
}

pub(super) struct NameValue {
    pub value: Obj<LeanName>,
    pub declaration: Option<usize>,
}

pub(super) struct Constants<'a> {
    symbols: &'a Symbols<'a>,
    cache: FxHashMap<usize, Option<Constant>>,
    names: Vec<Option<Option<NameValue>>>,
}

impl<'a> Constants<'a> {
    pub(super) fn new(symbols: &'a Symbols<'a>) -> Self {
        Self {
            symbols,
            cache: FxHashMap::default(),
            names: (0..symbols.decls.len()).map(|_| None).collect(),
        }
    }

    fn lookup(&mut self, i: usize) -> Option<Constant> {
        if let Some(value) = self.cache.get(&i) { return value.clone(); }
        self.cache.insert(i, None);
        let value = self.decode(self.symbols.decls[i]);
        self.cache.insert(i, value.clone());
        value
    }

    /// Read a closed value without executing any IR. Each binding must feed the return value
    /// through literals, local zero-argument constants or the known Name constructors.
    fn decode(&mut self, decl: Ref<'a>) -> Option<Constant> {
        use Constant::*;
        // Each variable's value, by its VarId's word, and whether a later binding used it.
        let mut values = FxHashMap::<usize, (Constant, bool)>::default();
        let result = closed_body(decl, |var, ty, expr| {
            let value = match expr.view() {
                IrExprView::Ctor(ctor) => {
                    let info = ctor.i();
                    let is_zero = |n: Ref<'_, lean_rt::view::Nat>| n.erase().same(Ref::scalar(0));
                    if !anonymous_constructor(info.name())
                        || !ctor.ys().is_empty()
                        || !is_zero(info.cidx())
                        || !is_zero(info.size())
                        || !is_zero(info.usize())
                        || !is_zero(info.ssize())
                    {
                        return None;
                    }
                    Name(Obj::<LeanName>::anonymous_impl())
                }
                IrExprView::Fap(fap) => {
                    let symbol = fap.c();
                    let args = fap.ys();
                    let len = args.len();
                    let mut arg = |i| {
                        let IrArgView::Var(v) = args.get(i)?.view() else { return None; };
                        let (value, used) = values.get_mut(&v.id_().erase().addr())?;
                        *used = true;
                        Some(value.clone())
                    };
                    match name_constructor(symbol) {
                        Some(NameConstructor::Str) if len == 2 => {
                            let (Name(p), Str(s)) = (arg(0)?, arg(1)?) else { return None; };
                            Name(Obj::<LeanName>::str(p, s))
                        }
                        Some(NameConstructor::Num) if len == 2 => {
                            let (Name(p), Nat(n)) = (arg(0)?, arg(1)?) else { return None; };
                            Name(Obj::<LeanName>::num(p, n))
                        }
                        Some(NameConstructor::MkStr(arity)) if len == arity => {
                            let mut p = Obj::<LeanName>::anonymous_impl();
                            for i in 0..arity {
                                let Str(s) = arg(i)? else { return None; };
                                p = Obj::<LeanName>::str(p, s);
                            }
                            Name(p)
                        }
                        None if len == 0 => self.lookup(self.symbols.find(Sym(symbol))?)?,
                        _ => return None,
                    }
                }
                IrExprView::Lit(lit) => {
                    if !ty.erase().is_scalar() { return None; }
                    match (lit.v().view(), lean_rt::ir::decode_ty(ty)) {
                        (IrLitValView::Num(n), Ty::Object | Ty::TObject | Ty::Tagged) => Nat(n.v().to_owned()),
                        (IrLitValView::Str(s), Ty::Object | Ty::TObject) => Str(s.v().to_owned()),
                        _ => return None,
                    }
                }
                _ => return None,
            };
            values.insert(var.erase().addr(), (value, false));
            Some(())
        })?;
        let (result, _) = values.remove(&result.erase().addr())?;
        values.values().all(|(_, used)| *used).then_some(result)
    }

    pub(super) fn name(&mut self, i: usize) -> Option<&NameValue> {
        if self.names[i].is_none() {
            self.names[i] = Some(self.decode_name(i));
        }
        self.names[i].as_ref().and_then(Option::as_ref)
    }

    fn decode_name(&mut self, i: usize) -> Option<NameValue> {
        if !may_construct_name(self.symbols.decls[i]) { return None; }
        let Constant::Name(value) = self.lookup(i)? else { return None; };
        let declaration = self.symbols.find(Sym(value.borrow())).filter(|&i| self.symbols.aux[i]);
        Some(NameValue { value, declaration })
    }
}

/// A name builder's literal components may vary with its paired declaration.
fn may_construct_name(d: Ref<'_>) -> bool {
    let mut constructs_name = false;
    let closed = closed_body(d, |_, _, e| {
        constructs_name |= matches!(e.view(), IrExprView::Fap(fap) if name_constructor(fap.c()).is_some());
        Some(())
    }).is_some();
    closed && constructs_name
}
