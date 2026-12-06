//! Lean's approximate proposition and proof classifiers, on immutable expression spines.
#![forbid(unsafe_code)]
use super::*;
use super::super::metam::{MetaArgs, MetaFn, With, meta_call};
use lean_rt::calls;
use lean_rt::typed::Erased;
use lean_rt::view::{Array, Bool, IoResult, Prod, StRef};
use lean_rt::views::{ConstantInfoView, LBoolView, NameView, QuickResultView};

type ExprArg = (Obj<lean::Expr>,);
type Arrow = MetaFn<(Obj<lean::Expr>, Obj<Nat>), lean::LBool>;
type Offset = Opt<Prod<lean::Expr, Nat>>;
type CtorApp = Prod<lean::ConstructorVal, Array<lean::Expr>>;
type Io<T> = Obj<IoResult<T>>;

const GRIND: &str = "_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind";
const INFER: &str = "_private.Lean.Meta.InferType.0.Lean.Meta";

/// `getConstInfo` as `classifyResultType` specializes it, which exists only in its IR.
pub(super) struct Functions {
    const_info: MetaFn<(Obj<lean::Name>,), lean::ConstantInfo>,
}

impl Functions {
    pub(super) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Self {
        let id = super::super::fun(rt, &format!("Lean.getConstInfo._at_.{GRIND}.classifyResultType.spec_0"));
        Self { const_info: rt.typed_fn(id) }
    }
}

fn name_parts(name: Ref<lean::Name>) -> Option<(Option<&[u8]>, &[u8])> {
    let NameView::Str(leaf) = name.view() else { return None };
    let parent = match leaf.pre().view() {
        NameView::Anonymous => None,
        NameView::Str(parent) if matches!(parent.pre().view(), NameView::Anonymous) => Some(parent.str().bytes()),
        _ => return None,
    };
    Some((parent, leaf.str().bytes()))
}

fn root_name(name: Ref<lean::Name>, text: &[u8]) -> bool {
    matches!(name_parts(name), Some((None, s)) if s == text)
}

/// The application head and arity, stripping metadata on the spine when the caller uses `match_expr`.
fn head_arity<'a, C: Core, const ANNOTATED: bool>(rt: &mut Rt<H<C>>, mut e: E<'a>) -> R<(ExprView<'a>, usize)> {
    let mut arity = 0;
    loop {
        match e.view(rt)? {
            ExprView::App(a) => { e = a.fn_(rt)?; arity += 1; }
            ExprView::Mdata(m) if ANNOTATED => e = m.expr(rt)?,
            v => return Ok((v, arity)),
        }
    }
}

fn literal_head<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<bool> {
    Ok(match head_arity::<C, true>(rt, e)?.0 {
        ExprView::Lit(_) => true,
        ExprView::Const(v) => matches!(name_parts(v.decl_name(rt)?),
            Some((Some(b"OfNat"), b"ofNat") | (Some(b"Neg"), b"neg"))),
        _ => false,
    })
}

fn offset_head<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<bool> {
    let (head, arity) = head_arity::<C, true>(rt, e)?;
    let ExprView::Const(head) = head else { return Ok(false) };
    Ok(match name_parts(head.decl_name(rt)?) {
        Some((None, b"outParam" | b"semiOutParam" | b"optParam" | b"autoParam")) => true,
        Some((Some(parent), leaf)) => matches!((parent, leaf, arity),
            (b"Nat", b"succ", 1) | (b"Nat", b"add", 2) | (b"Add", b"add", 4) | (b"HAdd", b"hAdd", 6)),
        _ => false,
    })
}

/// `Match.Extension.getMatcherInfo?` first erases macro scopes and requires a final `match_` string.
fn matcher_name(mut name: Ref<lean::Name>) -> bool {
    let mut last = name;
    while let NameView::Num(n) = last.view() { last = n.pre(); }
    if matches!(last.view(), NameView::Str(n) if n.str().bytes() == b"_hyg") {
        loop {
            match name.view() {
                NameView::Anonymous => break,
                NameView::Num(n) => name = n.pre(),
                NameView::Str(n) => {
                    name = n.pre();
                    if n.str().bytes() == b"_@" { break; }
                }
            }
        }
    }
    matches!(name.view(), NameView::Str(n) if n.str().bytes().starts_with(b"match_"))
}

fn matcher<C: Core>(rt: &mut Rt<H<C>>, env: Obj, e: E) -> R<Option<Obj<Opt<lean::MatcherInfo>>>> {
    let (ExprView::Const(head), count) = head_arity::<C, false>(rt, e)? else { return Ok(None) };
    let name = head.decl_name(rt)?;
    if !matcher_name(name) { return Ok(None); }
    let result = calls::get_matcher_info_core(rt, env, name.to_owned())?;
    let Some(info) = result.borrow().get() else { return Ok(None) };
    let enough = info.num_params().small().zip(info.num_discrs().small()).is_some_and(|(params, discrs)| {
        count.checked_sub(params).and_then(|n| n.checked_sub(1))
            .and_then(|n| n.checked_sub(discrs)).is_some_and(|n| n >= info.alt_infos().len())
    });
    Ok(enough.then_some(result))
}

fn constructor<C: Core>(rt: &mut Rt<H<C>>, e: E, state: Ref<StRef<lean::CoreState>>) -> R<Option<(Obj<lean::ConstructorVal>, usize)>> {
    let (ExprView::Const(head), n) = head_arity::<C, false>(rt, e)? else { return Ok(None) };
    let name = head.decl_name(rt)?;
    let env = state.get(rt).env().to_owned();
    let Some(info) = super::super::env::lookup_constant_info(rt, env.borrow(), name)? else { return Ok(None) };
    let ConstantInfoView::CtorInfo(info) = info.borrow().view() else { return Ok(None) };
    let ctor = info.val();
    let arity = ctor.num_params().small().zip(ctor.num_fields().small()).and_then(|(p, f)| p.checked_add(f));
    Ok((arity == Some(n)).then(|| (ctor.to_owned(), n)))
}

trait CtorResult: Sized {
    fn applied<C: Core>(rt: &mut Rt<H<C>>, e: E, ctor: Obj<lean::ConstructorVal>, n: usize) -> R<Obj<Self>>;
    fn successor<C: Core>(rt: &mut Rt<H<C>>, base: E, k: Ref<Nat>, ctor: Obj<lean::ConstructorVal>) -> R<Obj<Self>>;
}

impl CtorResult for lean::ConstructorVal {
    fn applied<C: Core>(_: &mut Rt<H<C>>, _: E, ctor: Obj<Self>, _: usize) -> R<Obj<Self>> { Ok(ctor) }
    fn successor<C: Core>(_: &mut Rt<H<C>>, _: E, _: Ref<Nat>, ctor: Obj<Self>) -> R<Obj<Self>> { Ok(ctor) }
}

impl CtorResult for CtorApp {
    fn applied<C: Core>(rt: &mut Rt<H<C>>, mut e: E, ctor: Obj<lean::ConstructorVal>, n: usize) -> R<Obj<Self>> {
        let mut args = Vec::with_capacity(n);
        while let ExprView::App(a) = e.view(rt)? {
            args.push(a.arg(rt)?.to_owned());
            e = a.fn_(rt)?;
        }
        Ok(Obj::pair(ctor, Obj::array_of(args.into_iter().rev())))
    }
    fn successor<C: Core>(rt: &mut Rt<H<C>>, base: E, k: Ref<Nat>, ctor: Obj<lean::ConstructorVal>) -> R<Obj<Self>> {
        let arg = if k.small() == Some(1) { base.to_owned() } else {
            let prev = match k.small() { Some(k) => Obj::small(k - 1), None => Obj::of_big(k.big() - 1) };
            let prev = calls::mk_nat_lit(rt, prev)?;
            calls::mk_nat_add(rt, base.to_owned(), prev)?
        };
        Ok(Obj::pair(ctor, Obj::array_of(std::iter::once(arg))))
    }
}

fn constructor_result<C: Core, T: CtorResult>(rt: &mut Rt<H<C>>, e: E, state: Ref<StRef<lean::CoreState>>) -> R<Io<Opt<T>>> {
    let Some((ctor, n)) = constructor(rt, e, state)? else { return Ok(io_ok(Obj::none())) };
    Ok(io_ok(Obj::some(T::applied(rt, e, ctor, n)?)))
}

fn constructor_prime<C: Core, T: CtorResult>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: MetaArgs<'_>) -> R<Io<Opt<T>>> {
    let offset = meta_call!(rt, calls::is_offset, ctx, e.clone())?;
    let Some(offset_value) = offset.borrow().ok() else { return Ok(offset.rethrow()); };
    if let Some(offset) = offset_value.get() {
        let k = offset.snd();
        if k.small() == Some(0) { return Ok(io_ok(Obj::none())); }
        let f = fns(rt).classify.const_info;
        let info = rt.call_fn(f, (Obj::<lean::Name>::of_str("Nat.succ"),).meta(ctx))?;
        let Some(info_value) = info.borrow().ok() else { return Ok(info.rethrow()); };
        let ConstantInfoView::CtorInfo(info) = info_value.view() else { return Ok(io_ok(Obj::none())); };
        return Ok(io_ok(Obj::some(T::successor(rt, offset.fst(), k, info.val().to_owned())?)));
    }
    drop(offset);
    let converted = meta_call!(rt, calls::lit_to_ctor, ctx, e.clone())?;
    let Some(value) = converted.borrow().ok() else { return Ok(converted.rethrow()); };
    if let Some((ctor, n)) = constructor(rt, value, ctx.core_state)? {
        return Ok(io_ok(Obj::some(T::applied(rt, value, ctor, n)?)));
    }
    drop(converted);
    let normalized = meta_call!(owned rt, calls::whnf, ctx, e)?;
    // Lean's `try whnf e catch _ => return none`, whose `catch` (`Core.tryCatch`) lets a runtime exception
    // (`maxRecDepth`, heartbeats, an interrupt) through.
    let value = match super::super::frame::ok_or_runtime(rt, normalized.borrow())? {
        Ok(Some(value)) => value,
        Ok(None) => return Ok(io_ok(Obj::none())),
        Err(runtime) => return super::super::boundary::ex_result(rt, runtime.raise()),
    };
    let converted = meta_call!(rt, calls::lit_to_ctor, ctx, value.to_owned())?;
    let Some(value) = converted.borrow().ok() else { return Ok(converted.rethrow()); };
    constructor_result(rt, value, ctx.core_state)
}

fn atom<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, atom: ExprView, n: usize, ctx: MetaArgs<'_>) -> R<Io<lean::LBool>> {
    let ty = match atom {
        ExprView::Const(v) => {
            let name = v.decl_name(rt)?.to_owned();
            let levels = v.us(rt)?.to_owned();
            meta_call!(rt, calls::infer_const_type, ctx, name, levels)?
        }
        ExprView::Fvar(v) => {
            let id = v.fvar_id(rt)?.to_owned();
            meta_call!(rt, calls::infer_fvar_type, ctx, id)?
        }
        ExprView::Mvar(v) => {
            let id = v.mvar_id(rt)?.to_owned();
            meta_call!(rt, calls::infer_mvar_type, ctx, id)?
        }
        _ => unreachable!("an atomic expression"),
    };
    let Some(ty_value) = ty.borrow().ok() else { return Ok(ty.rethrow()); };
    let n = Obj::small(n);
    if PROOF {
        meta_call!(rt, calls::is_arrow_proposition, ctx, ty_value.to_owned(), n.borrow())
    } else {
        meta_call!(rt, calls::is_arrow_prop, ctx, ty_value.to_owned(), n)
    }
}

fn quick<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: MetaArgs<'_>) -> R<Io<lean::LBool>> {
    use lean::LBool;
    let mut cursor = e.borrow();
    loop {
        match cursor.view(rt)? {
            ExprView::Bvar(_) | ExprView::Proj(_) => return Ok(io_ok(Obj::<LBool>::undef())),
            ExprView::Sort(_) | ExprView::Lit(_) => return Ok(io_ok(Obj::<LBool>::false_())),
            ExprView::Lam(v) if PROOF => cursor = v.body(rt)?,
            ExprView::ForallE(v) if !PROOF => cursor = v.body(rt)?,
            ExprView::Lam(_) | ExprView::ForallE(_) => return Ok(io_ok(Obj::<LBool>::false_())),
            ExprView::LetE(v) => cursor = v.body(rt)?,
            ExprView::Mdata(v) => cursor = v.expr(rt)?,
            v @ (ExprView::Const(_) | ExprView::Fvar(_) | ExprView::Mvar(_)) => return atom::<C, PROOF>(rt, v, 0, ctx),
            ExprView::App(_) => {
                let e = if cursor.same(e.borrow()) { e } else { cursor.to_owned() };
                return rt.fallback_fn((e,).meta(ctx));
            }
        }
    }
}

fn quick_app<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, n: Obj<Nat>, ctx: MetaArgs<'_>) -> R<Io<lean::LBool>> {
    use lean::LBool;
    let Some(mut arity) = n.borrow().small() else { return rt.fallback_fn((e, n).meta(ctx)); };
    let mut cursor = e.borrow();
    loop {
        match cursor.view(rt)? {
            ExprView::App(v) if arity < usize::MAX >> 1 => { cursor = v.fn_(rt)?; arity += 1; }
            ExprView::Mdata(v) => cursor = v.expr(rt)?,
            ExprView::LetE(v) => cursor = v.body(rt)?,
            ExprView::Lam(v) if arity != 0 => { cursor = v.body(rt)?; arity -= 1; }
            ExprView::Lam(_) if !PROOF => return Ok(io_ok(Obj::<LBool>::false_())),
            v @ (ExprView::Const(_) | ExprView::Fvar(_) | ExprView::Mvar(_)) => return atom::<C, PROOF>(rt, v, arity, ctx),
            ExprView::Lam(_) | ExprView::App(_) => {
                let e = if cursor.same(e.borrow()) { e } else { cursor.to_owned() };
                return rt.fallback_fn((e, Obj::small(arity)).meta(ctx));
            }
            _ => return Ok(io_ok(Obj::<LBool>::undef())),
        }
    }
}

fn always_zero<C: Core>(rt: &mut Rt<H<C>>, level: Ref<lean::Level>) -> R<bool> {
    Ok(match level.view(rt)? {
        LevelView::Zero => true,
        LevelView::Max(v) => {
            let a = v.field0(rt)?;
            let b = v.field1(rt)?;
            always_zero(rt, a)? && always_zero(rt, b)?
        }
        LevelView::Imax(v) => { let b = v.field1(rt)?; always_zero(rt, b)? }
        _ => false,
    })
}

fn arrow_prop<C: Core>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, n: Obj<Nat>, ctx: MetaArgs<'_>) -> R<Io<lean::LBool>> {
    use lean::LBool;
    let Some(mut arity) = n.borrow().small() else { return rt.fallback_fn((e, n).meta(ctx)); };
    let mut cursor = e.borrow();
    loop {
        match cursor.view(rt)? {
            ExprView::Sort(v) if arity == 0 => {
                let level = v.u(rt)?;
                if matches!(level.view(rt)?, LevelView::Zero) { return Ok(io_ok(Obj::<LBool>::true_())); }
                if level_data_of(rt, level)? & (1 << 32) == 0 {
                    return Ok(io_ok(if always_zero(rt, level)? { Obj::<LBool>::true_() } else { Obj::<LBool>::false_() }));
                }
                let e = if cursor.same(e.borrow()) { e } else { cursor.to_owned() };
                return rt.fallback_fn((e, Obj::small(0)).meta(ctx));
            }
            ExprView::ForallE(_) if arity == 0 => return Ok(io_ok(Obj::<LBool>::false_())),
            ExprView::ForallE(v) => { cursor = v.body(rt)?; arity -= 1; }
            ExprView::LetE(v) => cursor = v.body(rt)?,
            ExprView::Mdata(v) => cursor = v.expr(rt)?,
            _ => return Ok(io_ok(Obj::<LBool>::undef())),
        }
    }
}

fn never_zero<C: Core>(rt: &mut Rt<H<C>>, level: Ref<lean::Level>) -> R<bool> {
    Ok(match level.view(rt)? {
        LevelView::Succ(_) => true,
        LevelView::Max(v) => {
            let a = v.field0(rt)?;
            let b = v.field1(rt)?;
            never_zero(rt, a)? || never_zero(rt, b)?
        }
        LevelView::Imax(v) => { let b = v.field1(rt)?; never_zero(rt, b)? }
        _ => false,
    })
}

fn check_prop<C: Core>(rt: &mut Rt<H<C>>, mut e: E) -> R<Obj<lean::LBool>> {
    use lean::LBool;
    loop {
        match e.view(rt)? {
            ExprView::Sort(v) => {
                let level = v.u(rt)?;
                return Ok(if never_zero(rt, level)? { Obj::<LBool>::false_() }
                    else if matches!(level.view(rt)?, LevelView::Zero) { Obj::<LBool>::true_() }
                    else { Obj::<LBool>::undef() });
            }
            ExprView::App(a) => {
                let head = a.fn_(rt)?;
                let ExprView::Const(head) = head.view(rt)? else { return Ok(Obj::<LBool>::undef()) };
                if !root_name(head.decl_name(rt)?, b"outParam") { return Ok(Obj::<LBool>::undef()); }
                e = a.arg(rt)?;
            }
            _ => return Ok(Obj::<LBool>::undef()),
        }
    }
}

/// `isArrowProposition'` resolves a result bound variable through the peeled binders' types.
fn arrow_proposition<C: Core>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, n: Ref<Nat>, ctx: MetaArgs<'_>) -> R<Io<lean::LBool>> {
    use lean::LBool;
    let Some(mut arity) = n.small() else { return rt.fallback_fn((e, n).meta(ctx)); };
    let mut cursor = e.borrow();
    let mut binders = Vec::new();
    loop {
        match cursor.view(rt)? {
            ExprView::ForallE(v) if arity != 0 => { binders.push(v.binder_type(rt)?); cursor = v.body(rt)?; arity -= 1; }
            ExprView::LetE(v) => { binders.push(v.type_(rt)?); cursor = v.body(rt)?; }
            ExprView::Mdata(v) => cursor = v.expr(rt)?,
            ExprView::Bvar(v) if arity == 0 => {
                let i = v.de_bruijn_index(rt)?.small().and_then(|i| binders.len().checked_sub(i + 1));
                let Some(i) = i else { return Ok(io_ok(Obj::<LBool>::undef())) };
                return Ok(io_ok(check_prop(rt, binders[i])?));
            }
            _ if arity == 0 => {
                let e = if cursor.same(e.borrow()) { e } else { cursor.to_owned() };
                return meta_call!(rt, calls::is_prop_quick, ctx, e);
            }
            _ => return Ok(io_ok(Obj::<LBool>::undef())),
        }
    }
}

fn is_prop<C: Core>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: MetaArgs<'_>) -> R<Io<Any>> {
    let quick = meta_call!(rt, calls::is_prop_quick, ctx, e.clone())?;
    let Some(answer) = quick.borrow().ok() else { return Ok(quick.rethrow()); };
    match answer.view() {
        LBoolView::False => return Ok(io_ok(Obj::bool_of(false).erase())),
        LBoolView::True => return Ok(io_ok(Obj::bool_of(true).erase())),
        LBoolView::Undef => {}
    }
    let ty = meta_call!(owned rt, calls::infer_type, ctx, e)?;
    let Some(value) = ty.borrow().ok() else { return Ok(ty.rethrow()); };
    let normalized = meta_call!(rt, calls::whnf_d, ctx, value.to_owned())?;
    let Some(value) = normalized.borrow().ok() else { return Ok(normalized.rethrow()); };
    if !matches!(value.view(rt)?, ExprView::Sort(_)) { return Ok(io_ok(Obj::bool_of(false).erase())); }
    let answer = meta_call!(rt, calls::is_arrow_prop, ctx, value.to_owned(), Obj::small(0))?;
    let Some(value) = answer.borrow().ok() else { return Ok(answer.rethrow()); };
    Ok(io_ok(Obj::bool_of(matches!(value.view(), LBoolView::True)).erase()))
}

fn is_proof<C: Core>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: MetaArgs<'_>) -> R<Io<Any>> {
    let quick = meta_call!(rt, calls::is_proof_quick, ctx, e.clone())?;
    let Some(answer) = quick.borrow().ok() else { return Ok(quick.rethrow()); };
    match answer.view() {
        LBoolView::False => return Ok(io_ok(Obj::bool_of(false).erase())),
        LBoolView::True => return Ok(io_ok(Obj::bool_of(true).erase())),
        LBoolView::Undef => {}
    }
    let ty = meta_call!(owned rt, calls::infer_type, ctx, e)?;
    let Some(value) = ty.borrow().ok() else { return Ok(ty.rethrow()); };
    let prop = meta_call!(rt, calls::is_prop, ctx, value.to_owned())?;
    let Some(answer) = prop.borrow().ok() else { return Ok(prop.rethrow()); };
    Ok(io_ok(Obj::bool_of(answer.obj_tag() != 0).erase()))
}

fn result_type<C: Core>(rt: &mut Rt<H<C>>, ty: E, ctx: MetaArgs<'_>) -> R<Io<lean::QuickResult>> {
    use lean::QuickResult;
    let (head, _) = head_arity::<C, false>(rt, ty)?;
    if let ExprView::Const(head) = head && root_name(head.decl_name(rt)?, b"Decidable") {
        return Ok(io_ok(Obj::<QuickResult>::decidable()));
    }
    let prop = meta_call!(rt, calls::is_prop_quick, ctx, ty.to_owned())?;
    let Some(value) = prop.borrow().ok() else { return Ok(prop.rethrow()); };
    match value.view() {
        LBoolView::True => return Ok(io_ok(Obj::<QuickResult>::proof())),
        LBoolView::Undef => return Ok(io_ok(Obj::<QuickResult>::undef())),
        LBoolView::False => {}
    }
    if matches!(ty.view(rt)?, ExprView::Sort(_) | ExprView::ForallE(_)) { return Ok(io_ok(Obj::<QuickResult>::no())); }
    let ExprView::Const(head) = head else { return Ok(io_ok(Obj::<QuickResult>::undef())); };
    let name = head.decl_name(rt)?.to_owned();
    let f = fns(rt).classify.const_info;
    let info = rt.call_fn(f, (name,).meta(ctx))?;
    let Some(value) = info.borrow().ok() else { return Ok(info.rethrow()); };
    Ok(io_ok(if matches!(value.view(), ConstantInfoView::InductInfo(_)) { Obj::<QuickResult>::no() } else { Obj::<QuickResult>::undef() }))
}

fn grind_quick<C: Core>(rt: &mut Rt<H<C>>, mut e: E, ctx: MetaArgs<'_>) -> R<Io<lean::QuickResult>> {
    use lean::QuickResult;
    let mut lambda = false;
    let result = loop {
        match e.view(rt)? {
            ExprView::Sort(_) | ExprView::ForallE(_) | ExprView::Lit(_) => return Ok(io_ok(Obj::<QuickResult>::no())),
            ExprView::Bvar(_) | ExprView::Mvar(_) | ExprView::Proj(_) => return Ok(io_ok(Obj::<QuickResult>::undef())),
            ExprView::Mdata(v) => e = v.expr(rt)?,
            ExprView::LetE(v) => e = v.body(rt)?,
            ExprView::Lam(v) => { lambda = true; e = v.body(rt)?; }
            _ => {
                let (head, args) = spine(rt, e)?;
                let typed = match head.view(rt)? {
                    ExprView::Const(v) => {
                        let name = v.decl_name(rt)?.to_owned();
                        let levels = v.us(rt)?.to_owned();
                        let f = fns(rt).classify.const_info;
                        let info = rt.call_fn(f, (name,).meta(ctx))?;
                        let Some(value) = info.borrow().ok() else { return Ok(info.rethrow()); };
                        io_ok(calls::instantiate_type_level_params(rt, value, levels)?)
                    }
                    ExprView::Fvar(v) => {
                        let name = v.fvar_id(rt)?.to_owned();
                        meta_call!(rt, calls::fvar_get_type, ctx, name)?
                    }
                    _ => return Ok(io_ok(Obj::<QuickResult>::undef())),
                };
                let Some(mut ty) = typed.borrow().ok() else { return Ok(typed.rethrow()); };
                let mut i = 0;
                while i < args.len() {
                    match ty.view(rt)? {
                        ExprView::ForallE(v) => { ty = v.body(rt)?; i += 1; }
                        ExprView::Mdata(v) => ty = v.expr(rt)?,
                        _ => return Ok(io_ok(Obj::<QuickResult>::undef())),
                    }
                }
                if i != 0 && let ExprView::Bvar(v) = ty.view(rt)? {
                    let Some(index) = v.de_bruijn_index(rt)?.small().and_then(|k| i.checked_sub(k + 1))
                        else { return Ok(io_ok(Obj::<QuickResult>::undef())) };
                    ty = args[index];
                }
                break result_type(rt, ty, ctx)?;
            }
        }
    };
    if lambda && let Some(value) = result.borrow().ok() && matches!(value.view(), QuickResultView::Decidable) {
        return Ok(io_ok(Obj::<QuickResult>::no()));
    }
    Ok(result)
}

fn grind_proof<C: Core>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: MetaArgs<'_>) -> R<Io<lean::ProofOrDecidableResult>> {
    use lean::ProofOrDecidableResult as Result;
    let quick = grind_quick(rt, e.borrow(), ctx)?;
    let Some(value) = quick.borrow().ok() else { return Ok(quick.rethrow()); };
    let kind = value.view();
    if matches!(kind, QuickResultView::No) { return Ok(io_ok(Obj::<Result>::no())); }
    let typed = meta_call!(owned rt, calls::infer_type, ctx, e)?;
    let Some(ty) = typed.borrow().ok() else { return Ok(typed.rethrow()); };
    if matches!(kind, QuickResultView::Proof) { return Ok(io_ok(Obj::<Result>::proof(ty.to_owned()))); }
    let prop = meta_call!(rt, calls::is_prop, ctx, ty.to_owned())?;
    let Some(value) = prop.borrow().ok() else { return Ok(prop.rethrow()); };
    if value.obj_tag() != 0 { return Ok(io_ok(Obj::<Result>::proof(ty.to_owned()))); }
    let decidable = meta_call!(rt, calls::grind_is_decidable, ctx, ty.to_owned())?;
    let Some(value) = decidable.borrow().ok() else { return Ok(decidable.rethrow()); };
    Ok(io_ok(value.get().map_or_else(Obj::<Result>::no, |p| Obj::<Result>::decidable(p.to_owned()))))
}

lean_rt::prim! {
    fn matcher_app[C: Core](rt: H<C>) for lean_rt::overrides::IsMatcherAppCoreOpt => (env, e) -> Obj<Opt<lean::MatcherInfo>> {
        Ok(matcher(rt, env, e)?.unwrap_or_else(Obj::none))
    }
}

lean_rt::prim! {
    fn is_matcher_app[C: Core](rt: H<C>) for lean_rt::overrides::IsMatcherAppCore => (env, e) -> bool {
        Ok(matcher(rt, env, e)?.is_some())
    }
}

lean_rt::prim! {
    fn lit_to_ctor[C: Core](rt: H<C>) for lean_rt::overrides::LitToCtor => (e, mctx, ms, cctx, cs, w) -> Io<lean::Expr> {
        if expr_flags(rt, e.borrow())? & (3 << 41) == 0 && !literal_head(rt, e.borrow())? { return Ok(io_ok(e)); }
        rt.fallback_fn((e, mctx, ms, cctx, cs, w))
    }
}

lean_rt::prim! {
    fn constructor_app[C: Core](rt: H<C>) for lean_rt::overrides::ConstructorAppOpt => (e, mctx, ms, cctx, cs, w) -> Io<Opt<CtorApp>> {
        let converted = calls::lit_to_ctor(rt, e, mctx, ms, cctx, cs, w)?;
        let Some(value) = converted.borrow().ok() else { return Ok(converted.rethrow()); };
        constructor_result(rt, value, cs)
    }
}

lean_rt::prim! {
    fn offset[C: Core](rt: H<C>) for lean_rt::overrides::IsOffsetOpt => (e, mctx, ms, cctx, cs, w) -> Io<Offset> {
        if offset_head(rt, e.borrow())? { rt.fallback_fn((e, mctx, ms, cctx, cs, w)) }
        else { Ok(io_ok(Obj::none())) }
    }
}

lean_rt::prim! {
    fn constructor_args_prime[C: Core](rt: H<C>) for lean_rt::overrides::ConstructorAppPrimeOpt => (e, mctx, ms, cctx, cs, w) -> Io<Opt<CtorApp>> {
        constructor_prime(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn constructor_info_prime[C: Core](rt: H<C>) for lean_rt::overrides::IsConstructorAppPrimeOpt => (e, mctx, ms, cctx, cs, w) -> Io<Opt<lean::ConstructorVal>> {
        constructor_prime(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn constructor_core[C: Core](rt: H<C>) for lean_rt::overrides::IsConstructorAppCoreOpt => (e, mctx, ms, cctx, cs, w) -> Io<Opt<lean::ConstructorVal>> {
        constructor_result(rt, e, cs)
    }
}

lean_rt::prim! {
    fn constructor_reduced[C: Core](rt: H<C>) for lean_rt::overrides::IsConstructorAppCoreOptRedArg => (e, cs, w) -> Io<Opt<lean::ConstructorVal>> {
        constructor_result(rt, e, cs)
    }
}

lean_rt::prim! {
    fn is_prop_entry[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsProp => (e, mctx, ms, cctx, cs, w) -> Io<Any> {
        is_prop(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn is_proof_entry[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsProof => (e, mctx, ms, cctx, cs, w) -> Io<Any> {
        is_proof(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn prop_quick[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsPropQuick => (e, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        quick::<C, false>(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn proof_quick[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsProofQuick => (e, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        quick::<C, true>(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn prop_quick_app[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsPropQuickApp => (e, n, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        quick_app::<C, false>(rt, e, n, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn proof_quick_app[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsProofQuickApp => (e, n, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        quick_app::<C, true>(rt, e, n, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn arrow_prop_entry[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsArrowProp => (e, n, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        arrow_prop(rt, e, n, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn arrow_proposition_entry[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsArrowProposition => (e, n, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        arrow_proposition(rt, e, n, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn grind_quick_entry[C: Core](rt: H<C>) for lean_rt::overrides::GrindIsProofOrDecidableQuick => (e, mctx, ms, cctx, cs, w) -> Io<lean::QuickResult> {
        grind_quick(rt, e.borrow(), MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn grind_proof_entry[C: Core](rt: H<C>) for lean_rt::overrides::GrindIsProofOrDecidable => (e, mctx, ms, cctx, cs, w) -> Io<lean::ProofOrDecidableResult> {
        grind_proof(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(matcher_app::<C>());
    rt.over_sig(is_matcher_app::<C>());
    rt.over_sig(lit_to_ctor::<C>());
    rt.over_sig(constructor_app::<C>());
    rt.over_sig(offset::<C>());
    rt.over_sig(constructor_args_prime::<C>());
    rt.over_sig(constructor_info_prime::<C>());
    rt.over_sig(constructor_core::<C>());
    rt.over_sig(constructor_reduced::<C>());
    rt.over_sig(is_prop_entry::<C>());
    rt.over_sig(is_proof_entry::<C>());
    rt.over_sig(prop_quick::<C>());
    rt.over_sig(proof_quick::<C>());
    rt.over_sig(prop_quick_app::<C>());
    rt.over_sig(proof_quick_app::<C>());
    rt.over_sig(arrow_prop_entry::<C>());
    rt.over_sig(arrow_proposition_entry::<C>());
    rt.over_sig(grind_quick_entry::<C>());
    rt.over_sig(grind_proof_entry::<C>());
}


#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super as layer;
    use layer::metam::testing::{core_context, core_state, meta_state};
    use lean_rt::typed::{Args, Param};
    use lean_rt::views::ProofOrDecidableResultView;

    fn f<C: Core, A: Args, T: Param>(rt: &mut Rt<H<C>>, name: &str) -> Fun<A, T> {
        let id = layer::fun(rt, name);
        rt.typed_fn(id)
    }

    fn compare<C: Core, A: Args + Clone, T>(
        rt: &mut Rt<H<C>>, f: Fun<A, Io<T>>, ir: &[u32], args: A,
        equal: impl FnOnce(&mut Rt<H<C>>, Ref<T>, Ref<T>) -> bool,
    ) {
        let expected = super::super::testing::lean(rt, f, ir, args.clone());
        let actual = rt.call_fn(f, args);
        match (expected, actual) {
            (Ok(x), Ok(y)) => match (x.borrow().ok(), y.borrow().ok()) {
                (Some(x), Some(y)) => assert!(equal(rt, x, y), "{}", rt.name_of(f.id())),
                (None, None) => {}
                _ => panic!("different results of {}", rt.name_of(f.id())),
            },
            (Err(x), Err(y)) => assert_eq!(x.0, y.0, "{}", rt.name_of(f.id())),
            _ => panic!("different interpreter outcomes for {}", rt.name_of(f.id())),
        }
    }

    fn compare_success<C: Core, A: Args + Clone, T>(
        rt: &mut Rt<H<C>>, f: Fun<A, Io<T>>, ir: &[u32], args: A,
        equal: impl FnOnce(&mut Rt<H<C>>, Ref<T>, Ref<T>) -> bool,
    ) {
        let (x, y) = super::super::testing::lean_and_host(rt, f, ir, args).unwrap();
        let x = x.borrow().ok().unwrap_or_else(|| panic!("Lean threw in {}", rt.name_of(f.id())));
        let y = y.borrow().ok().unwrap_or_else(|| panic!("the host threw in {}", rt.name_of(f.id())));
        assert!(equal(rt, x, y), "{}", rt.name_of(f.id()));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn matcher_queries_follow_environment_versions_and_exact_arity() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            layer::set_imports(&["Lean".into()]);
            let mut layer = layer::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let env = layer::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
            let add: Fun<(Obj, Obj<lean::Name>, Obj<lean::MatcherInfo>), Obj> = f(rt, "Lean.Meta.Match.Extension.addMatcherInfo");
            let default: Fun<(), Obj<lean::MatcherInfo>> = f(rt, "Lean.Meta.Match.instInhabitedMatcherInfo");
            let info = rt.call_fn(default, ()).unwrap();
            let query: Fun<(Obj, E<'static>), Obj<Opt<lean::MatcherInfo>>> = f(rt, "Lean.Meta.isMatcherAppCore?");
            let yes: Fun<(Obj, E<'static>), bool> = f(rt, "Lean.Meta.isMatcherAppCore");
            let arg = mk_bvar(rt, 0).unwrap();
            for text in ["MatcherTest.match_1", "MatcherTest.regular", "MatcherTest.match_1._@.Scopes._hyg.1", "MatcherTest.match_1.1", "MatcherTest.match_1._@.Scopes._hyg.1.2", "MatcherTest.match_1._hyg.1", "MatcherTest.match_"] {
                let name = Obj::<lean::Name>::of_str(text);
                let updated = rt.call_fn(add, (env.clone(), name.clone(), info.clone())).unwrap();
                let mut e = constructors::mk_const(rt, name, Obj::list_of(std::iter::empty())).unwrap();
                for _ in 0..4 {
                    for version in [&env, &updated] {
                        let (x, y) = super::super::testing::lean_and_host(rt, query, &[], (version.clone(), e.borrow())).unwrap();
                        assert_eq!(x.borrow().get().map(Ref::addr), y.borrow().get().map(Ref::addr));
                        let (x, y) = super::super::testing::lean_and_host(rt, yes, &[], (version.clone(), e.borrow())).unwrap();
                        assert_eq!(x, y);
                    }
                    e = mk_app(rt, e, arg.clone()).unwrap();
                }
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn classifiers_match_lean_on_binder_spines_and_universe_shapes() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            layer::set_imports(&["Lean".into()]);
            let mut layer = layer::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.mk(crate::level::LNode::Succ(crate::level::LevelStore::ZERO));
            let type_ = elab.m.st.sort(one);
            let arrow = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, prop, prop);
            let bvar = elab.m.st.bvar(0);
            let identity = elab.m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, prop, bvar);
            let atom_names: Vec<_> = [prop, type_, arrow, prop, prop, prop, prop].into_iter().enumerate().map(|(i, ty)| {
                let text = format!("ClassifierTest.c{i}");
                let name = elab.m.st.names.of(&text);
                let kind = match i {
                    0 | 1 => crate::env::Kind::Axiom,
                    2 => crate::env::Kind::Def { value: identity, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false },
                    _ => crate::env::Kind::Ctor { induct: crate::name::Name::ANON, cidx: 0, nparams: (i as u32 - 3) / 2, nfields: (i as u32 - 3) % 2 },
                };
                elab.m.add_const(crate::env::Const { name, lparams: vec![], ty, kind, unsafe_: false }, crate::modules::Exported::AsIs);
                text
            }).collect();
            let proposition_name = elab.m.st.names.of("ClassifierTest.c0");
            let proposition = elab.m.st.cnst(proposition_name, &[]);
            let decidable_name = elab.m.st.names.of("Decidable");
            let decidable_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, prop, type_);
            let decidable = elab.m.st.cnst(decidable_name, &[]);
            let decision_type = elab.m.st.app(decidable, proposition);
            let mut proof_terms = vec![prop, identity];
            for (text, ty) in [("Decidable", decidable_type), ("ClassifierTest.proof", proposition), ("ClassifierTest.decision", decision_type)] {
                let name = elab.m.st.names.of(text);
                elab.m.add_const(crate::env::Const { name, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
                proof_terms.push(elab.m.st.cnst(name, &[]));
            }
            for (suffix, value) in [("Prop", prop), ("Type", type_)] {
                let alias = elab.m.st.names.of(&format!("ClassifierTest.alias{suffix}"));
                let two = elab.m.st.lv.mk(crate::level::LNode::Succ(one));
                let sort_two = elab.m.st.sort(two);
                let alias_type = if suffix == "Prop" { type_ } else { sort_two };
                elab.m.add_const(crate::env::Const { name: alias, lparams: vec![], ty: alias_type,
                    kind: crate::env::Kind::Def { value, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false }, crate::modules::Exported::AsIs);
                let ty = elab.m.st.cnst(alias, &[]);
                let name = elab.m.st.names.of(&format!("ClassifierTest.typedBy{suffix}"));
                elab.m.add_const(crate::env::Const { name, lparams: vec![], ty,
                    kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
                proof_terms.push(elab.m.st.cnst(name, &[]));
            }
            let consume_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, proposition, type_);
            let consume_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, proposition, consume_type);
            let consume = elab.m.st.names.of("ClassifierTest.consume");
            elab.m.add_const(crate::env::Const { name: consume, lparams: vec![], ty: consume_type, kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
            let consume = elab.m.st.cnst(consume, &[]);
            let repeated_proof = *proof_terms.iter().nth(3).unwrap();
            let repeated_proof = elab.m.st.apps(consume, &[repeated_proof, repeated_proof]);
            let nat = elab.m.st.names.of("Nat");
            let zero = elab.m.st.names.of("Nat.zero");
            let succ = elab.m.st.names.of("Nat.succ");
            elab.m.add_const(crate::env::Const { name: nat, lparams: vec![], ty: type_, unsafe_: false,
                kind: crate::env::Kind::Induct { nparams: 0, nindices: 0, all: vec![nat], ctors: vec![zero, succ],
                    is_rec: true, reflexive: false, nnested: 0 } }, crate::modules::Exported::AsIs);
            let nat_type = elab.m.st.cnst(nat, &[]);
            elab.m.add_const(crate::env::Const { name: zero, lparams: vec![], ty: nat_type, unsafe_: false,
                kind: crate::env::Kind::Ctor { induct: nat, cidx: 0, nparams: 0, nfields: 0 } }, crate::modules::Exported::AsIs);
            let succ_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, nat_type, nat_type);
            elab.m.add_const(crate::env::Const { name: succ, lparams: vec![], ty: succ_type, unsafe_: false,
                kind: crate::env::Kind::Ctor { induct: nat, cidx: 1, nparams: 0, nfields: 1 } }, crate::modules::Exported::AsIs);
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;

            let env = layer::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
            let default_ctx: Fun<(), Obj<lean::MetaContext>> = f(rt, "Lean.Meta.instInhabitedContext");
            let mctx = rt.call_fn(default_ctx, ()).unwrap();
            let ms = meta_state(rt, &[]);
            let cctx = core_context(rt, 1000);
            let cs = core_state(rt, env);
            let ctx = MetaArgs { ctx: mctx.borrow(), state: ms.borrow(), core_ctx: cctx.borrow(), core_state: cs.borrow() };
            let name = Obj::<lean::Name>::of_str("a");
            let zero = Obj::<lean::Level>::zero_impl();
            let one = constructors::mk_level_succ(rt, zero.clone()).unwrap();
            let param = constructors::mk_level_param(name.clone());
            let mut levels = vec![zero, param, one];
            let atoms = levels.clone();
            for imax in [false, true] {
                for a in &atoms {
                    for b in &atoms {
                        levels.push(constructors::mk_level_max(rt, imax, a.clone(), b.clone()).unwrap());
                    }
                }
            }
            let handle = layer::handles::term(&mut rt.host, type_);
            let ExprView::Sort(sort) = handle.borrow().view(rt).unwrap() else { unreachable!("the hosted sort") };
            levels.push(sort.u(rt).unwrap().to_owned());
            let mut pool = vec![mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 1).unwrap()];
            for u in levels { pool.push(constructors::mk_sort(rt, u).unwrap()); }
            for text in atom_names {
                pool.push(constructors::mk_const(rt, Obj::<lean::Name>::of_str(&text), Obj::list_of(std::iter::empty())).unwrap());
            }
            let ty = pool[2].clone();
            for _ in 0..2 {
                for e in pool.clone() {
                    let terms = [
                        mk_app(rt, e.clone(), ty.clone()).unwrap(),
                        mk_binding(rt, LAM, name.clone(), ty.clone(), e.clone(), 0).unwrap(),
                        mk_binding(rt, FORALL, name.clone(), ty.clone(), e.clone(), 0).unwrap(),
                        mk_let(rt, name.clone(), ty.clone(), ty.clone(), e.clone(), false).unwrap(),
                        mk_mdata(rt, Obj::list_of(std::iter::empty()), e.clone()).unwrap(),
                        mk_proj(rt, name.clone(), Obj::small(0), e).unwrap(),
                    ];
                    pool.extend(terms);
                }
            }
            let equal_expr = |rt: &mut Rt<H<Native>>, x: E, y: E| eq(rt, x, y, false).unwrap();
            let equal_ctor = |_: &mut Rt<H<Native>>, x: Ref<Opt<lean::ConstructorVal>>, y: Ref<Opt<lean::ConstructorVal>>| {
                x.get().map(Ref::addr) == y.get().map(Ref::addr)
            };
            let equal_app = |rt: &mut Rt<H<Native>>, x: Ref<Opt<CtorApp>>, y: Ref<Opt<CtorApp>>| {
                match (x.get(), y.get()) {
                    (Some(x), Some(y)) => x.fst().same(y.fst()) && x.snd().len() == y.snd().len()
                        && x.snd().iter().zip(y.snd().iter()).all(|(a, b)| equal_expr(rt, a, b)),
                    (None, None) => true,
                    _ => false,
                }
            };

            let is_prop: MetaFn<ExprArg, Bool> = f(rt, "Lean.Meta.isProp");
            let is_proof: MetaFn<ExprArg, Bool> = f(rt, "Lean.Meta.isProof");
            let proof: MetaFn<ExprArg, lean::ProofOrDecidableResult> = f(rt, &format!("{GRIND}.isProofOrDecidable"));
            let mut mark_terms = Vec::new();
            for e in proof_terms {
                let e = layer::handles::term(&mut rt.host, e);
                for pred in [is_prop, is_proof] {
                    compare_success(rt, pred, &[], (e.clone(),).meta(ctx), |_, x, y| x.get() == y.get());
                }
                compare_success(rt, proof, &[], (e.clone(),).meta(ctx), |rt, x, y| {
                    match (x.view(), y.view()) {
                        (ProofOrDecidableResultView::No, ProofOrDecidableResultView::No) => true,
                        (ProofOrDecidableResultView::Proof(x), ProofOrDecidableResultView::Proof(y)) => eq(rt, x.type_(), y.type_(), true).unwrap(),
                        (ProofOrDecidableResultView::Decidable(x), ProofOrDecidableResultView::Decidable(y)) => eq(rt, x.p(), y.p(), true).unwrap(),
                        _ => false,
                    }
                });
                mark_terms.push(e);
            }
            mark_terms.push(layer::handles::term(&mut rt.host, repeated_proof));
            for term in mark_terms.clone() {
                mark_terms.push(mk_mdata(rt, Obj::list_of(std::iter::empty()), term).unwrap());
            }
            let mark: Fun<super::super::mark::MarkArgs<'static>, Io<lean::Expr>> = f(rt, &format!("{}.visit", super::super::mark::VISIT));
            for e in mark_terms {
                let left = rt.new_ref(super::super::sharing::pointer_empty());
                let right = rt.new_ref(super::super::sharing::pointer_empty());
                let z = || Ref::scalar(0);
                let (grind_state, sym_state) = (rt.new_ref(Obj::scalar(0)), rt.new_ref(Obj::scalar(0)));
                let args = |cache| (e.clone(), cache, z(), z(), grind_state.borrow(), z(), sym_state.borrow(), ctx.ctx, ctx.state, ctx.core_ctx, ctx.core_state, Erased);
                let expected = super::super::testing::lean(rt, mark, &[], args(left.borrow())).unwrap();
                let actual = rt.call_fn(mark, args(right.borrow())).unwrap();
                assert!(eq(rt, expected.borrow().ok().unwrap(), actual.borrow().ok().unwrap(), true).unwrap());
                let (x, y) = (left.borrow().get(rt), right.borrow().get(rt));
                assert!(x.size().eq(y.size()));
                let cached = |map| super::super::sharing::pointer_find(map, e.borrow()).map(Ref::to_owned);
                match (cached(x), cached(y)) {
                    (Some(x), Some(y)) => assert!(eq(rt, x.borrow(), y.borrow(), true).unwrap()),
                    (None, None) => {}
                    _ => panic!("different mark caches"),
                }
                let again = rt.call_fn(mark, args(right.borrow())).unwrap();
                assert!(actual.borrow().ok().unwrap().same(again.borrow().ok().unwrap()));
            }

            let prop_quick: MetaFn<ExprArg, lean::LBool> = f(rt, "Lean.Meta.isPropQuick");
            let proof_quick: MetaFn<ExprArg, lean::LBool> = f(rt, "Lean.Meta.isProofQuick");
            let prop_app: Arrow = f(rt, &format!("{INFER}.isPropQuickApp"));
            let proof_app: Arrow = f(rt, &format!("{INFER}.isProofQuickApp"));
            let arrow_prop: Arrow = f(rt, &format!("{INFER}.isArrowProp"));
            let arrow_proof: MetaFn<(Obj<lean::Expr>, Ref<'static, Nat>), lean::LBool> = f(rt, &format!("{INFER}.isArrowProposition"));
            let grind_quick: MetaFn<ExprArg, lean::QuickResult> = f(rt, &format!("{GRIND}.isProofOrDecidableQuick"));
            let ids = [prop_quick.id(), proof_quick.id(), prop_app.id(), proof_app.id(), arrow_prop.id(), arrow_proof.id(), grind_quick.id()];
            let arities = [Obj::small(0), Obj::small(1), Obj::small(2), Obj::small(3), Obj::small(usize::MAX >> 1), Obj::of_big(u64::MAX.into())];
            for e in &pool {
                let lbool_eq = |_: &mut Rt<H<Native>>, x: Ref<lean::LBool>, y: Ref<lean::LBool>| x.same(y);
                let deps = |id| ids.into_iter().filter(|g| *g != id).collect::<Vec<_>>();
                for f in [prop_quick, proof_quick] {
                    compare_success(rt, f, &deps(f.id()), (e.clone(),).meta(ctx), lbool_eq);
                }
                compare_success(rt, grind_quick, &deps(grind_quick.id()), (e.clone(),).meta(ctx), |_, x, y| x.same(y));
                for n in &arities {
                    for f in [prop_app, proof_app, arrow_prop] {
                        compare_success(rt, f, &deps(f.id()), (e.clone(), n.clone()).meta(ctx), lbool_eq);
                    }
                    compare_success(rt, arrow_proof, &deps(arrow_proof.id()), (e.clone(), n.borrow()).meta(ctx), lbool_eq);
                }
            }

            let whnf: MetaFn<ExprArg, lean::Expr> = f(rt, "_private.Lean.Meta.WHNF.0.Lean.Meta.whnfCore.go");
            for e in &pool {
                if !matches!(e.borrow().view(rt).unwrap(), ExprView::Const(_)) { continue; }
                let app = mk_app(rt, e.clone(), ty.clone()).unwrap();
                compare_success(rt, whnf, &[], (app,).meta(ctx), equal_expr);
            }
            let mut literals = Vec::new();
            let nat_lit: Fun<(Obj<Nat>,), Obj<lean::Expr>> = f(rt, "Lean.mkNatLit");
            for value in [Obj::small(0), Obj::small(1), Obj::small(19), Obj::of_big(u64::MAX.into())] {
                literals.push(rt.call_fn(nat_lit, (value,)).unwrap());
            }
            let n = literals[0].clone();
            for text in ["Nat", "Nat.zero", "Nat.succ", "Nat.add", "outParam", "optParam", "semiOutParam", "autoParam", "OfNat.ofNat", "Neg.neg", "Other.OfNat.ofNat", "OfNat.other", "Int.ofNat", "ClassifierTest.c3", "ClassifierTest.c4", "ClassifierTest.c5", "ClassifierTest.c6"] {
                let mut e = constructors::mk_const(rt, Obj::<lean::Name>::of_str(text), Obj::list_of(std::iter::empty())).unwrap();
                literals.push(e.clone());
                for arg in [&ty, &n, &ty] {
                    e = mk_app(rt, e, arg.clone()).unwrap();
                    literals.push(e.clone());
                }
            }
            literals.push(constructors::mk_fvar(name.clone()));
            literals.push(constructors::mk_mvar(name));
            for e in literals.clone() {
                literals.push(mk_mdata(rt, Obj::list_of(std::iter::empty()), e).unwrap());
            }
            let lit: MetaFn<ExprArg, lean::Expr> = f(rt, "Lean.Meta.litToCtor");
            let offset: MetaFn<ExprArg, Offset> = f(rt, "Lean.Meta.isOffset?");
            let core: MetaFn<(E<'static>,), Opt<lean::ConstructorVal>> = f(rt, "Lean.Meta.isConstructorAppCore?");
            let reduced: Fun<(E<'static>, Ref<'static, StRef<lean::CoreState>>, Erased), Io<Opt<lean::ConstructorVal>>> = f(rt, "Lean.Meta.isConstructorAppCore?._redArg");
            let app: MetaFn<ExprArg, Opt<CtorApp>> = f(rt, "Lean.Meta.constructorApp?");
            let app_prime: MetaFn<ExprArg, Opt<CtorApp>> = f(rt, "Lean.Meta.constructorApp'?");
            let ctor_prime: MetaFn<ExprArg, Opt<lean::ConstructorVal>> = f(rt, "Lean.Meta.isConstructorApp'?");
            for e in pool.iter().chain(&literals) {
                compare_success(rt, lit, &[], (e.clone(),).meta(ctx), equal_expr);
                compare(rt, offset, &[], (e.clone(),).meta(ctx), |rt, x, y| {
                    match (x.get(), y.get()) {
                        (Some(x), Some(y)) => x.snd().eq(y.snd()) && equal_expr(rt, x.fst(), y.fst()),
                        (None, None) => true,
                        _ => false,
                    }
                });
                compare(rt, core, &[], (e.borrow(),).meta(ctx), equal_ctor);
                compare(rt, reduced, &[], (e.borrow(), ctx.core_state, Erased), equal_ctor);
                compare(rt, app, &[], (e.clone(),).meta(ctx), equal_app);
                compare(rt, app_prime, &[], (e.clone(),).meta(ctx), equal_app);
                compare(rt, ctor_prime, &[], (e.clone(),).meta(ctx), equal_ctor);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
