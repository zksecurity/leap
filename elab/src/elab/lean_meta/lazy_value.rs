//! Lazy value roots. An imported theorem's `ConstantInfo`, built before the constant is decoded, holds in its real
//! `TheoremVal` a persistent external object (`K_LAZY_EXPR`) standing for the proof's `Expr`: the artifact node it
//! decodes from. (A definition's or opaque's value is decoded with its `ConstantInfo`: Lean code that unfolds it reads
//! the engine's terms.) It keeps no state of a runtime, so any runtime
//! may read it:
//! - the native engine's use of it ([`term`]: `to_expr` and the term walks) decodes the node into the shared persisted
//!   store, once per process by the module's decode memo;
//! - Lean code's observation of it ([`resolve`]: `case`, `proj`, `sproj`, `Expr.data`, `app`, compaction) reads Lean's
//!   own `Expr` of the value, built once with Lean's constructors and persistent, kept by the root.
//! A fold that never reads a value decodes none.
#![forbid(unsafe_code)]
type H<C> = super::MetaHost<C>;
use super::*;
use crate::expr::Expr;
use lean_rt::containers::{External, ExternalKind, StandIn};
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Obj, Ref};

/// External objects standing for a lazy imported value.
pub(in crate::elab::lean_meta) const K_LAZY_EXPR: usize = 20;

/// The value kinds a root stands for.
pub(in crate::elab::lean_meta) const DEFINITION: usize = 0;
pub(in crate::elab::lean_meta) const OPAQUE: usize = 1;
pub(in crate::elab::lean_meta) const THEOREM: usize = 2;

/// A lazy value: the artifact node of mapped module `source.0` it decodes from, and Lean's own persistent `Expr` of it
/// once something observed it.
pub(in crate::elab::lean_meta) struct LazyValue {
    /// The mapped module's index where the root was made, and the node of the value in its constants section.
    source: (u32, u32),
    /// The artifact of that section: another runtime's environment finds its own mapped module of it by this.
    artifact: crate::artifact::Hash,
    kind: usize,
    built: std::sync::OnceLock<Ref<'static>>,
}

impl ExternalKind for LazyValue {
    const KIND: usize = K_LAZY_EXPR;
}

impl StandIn for LazyValue {
    type For = lean_rt::views::Expr;
}

/// Probe: roots made by value kind; values decoded for native use, and Lean objects built, inside a declaration or not;
/// persisted rows those decodes inserted.
#[derive(Default, Debug, Clone, Copy, serde::Serialize)]
pub(in crate::elab::lean_meta) struct LazyValues {
    pub made: [usize; 3],
    pub decoded: [usize; 3],
    pub decoded_in_declaration: [usize; 3],
    pub built: [usize; 3],
    pub rows: [usize; 3],
}

/// A lazy root for the value at node `node` of mapped module `m`, of kind `kind` ([`DEFINITION`], [`OPAQUE`],
/// [`THEOREM`]): owned.
pub(in crate::elab::lean_meta) fn make<C: Core>(h: &mut H<C>, (m, node): (u32, u32), kind: usize) -> Obj {
    h.exts.lazy_values.made[kind] += 1;
    let artifact = *h.elab_ref().m.env().mapped_module(m).artifact();
    Obj::<External<LazyValue>>::new_persistent(LazyValue { source: (m, node), artifact, kind, built: Default::default() }).to_owned().erase()
}

/// The index of this runtime's mapped module of the root's artifact: the one it was made with when that is still it,
/// else found by the artifact's hash.
fn module<C: Core>(h: &mut H<C>, l: &LazyValue) -> u32 {
    let env = h.elab_ref().m.env();
    let m = l.source.0;
    if (m as usize) < env.mapped_len() && *env.mapped_module(m).artifact() == l.artifact {
        return m;
    }
    (0..env.mapped_len() as u32).find(|&k| *env.mapped_module(k).artifact() == l.artifact)
        .unwrap_or_else(|| panic!("a lazy value of artifact {}, which this process has not loaded", crate::artifact::hex(&l.artifact)))
}

/// The store term of the value lazy root `o` stands for, decoded into the shared persisted store; `None` for another
/// object.
pub(in crate::elab::lean_meta) fn term<C: Core>(h: &mut H<C>, o: Ref) -> Option<Expr> {
    let l = o.external::<LazyValue>()?;
    Some(decode(h, l.get()))
}

fn decode<C: Core>(h: &mut H<C>, l: &LazyValue) -> Expr {
    let (m, node) = (module(h, l), l.source.1);
    let (e, rows, inside) = {
        let meta = &h.elab_ref().m;
        let st = meta.st_ref();
        let (before, inside) = (st.ex.persisted_len(), st.ex.local_len() > 0);
        let e = meta.env().decode_lazy_expr(st, m, node);
        (e, meta.st_ref().ex.persisted_len() - before, inside)
    };
    let stats = &mut h.exts.lazy_values;
    if rows > 0 {
        stats.decoded[l.kind] += 1;
        stats.rows[l.kind] += rows;
        if inside {
            stats.decoded_in_declaration[l.kind] += 1;
        }
    }
    e
}

/// `o`, or, for a lazy value root, Lean's own persistent `Expr` of its value, built on first use and kept by the root.
pub(in crate::elab::lean_meta) fn resolve<'a, C: Core>(rt: &mut Rt<H<C>>, o: Ref<'a>) -> R<Ref<'a>> {
    match o.external::<LazyValue>() {
        Some(l) => built(rt, l.get()),
        None => Ok(o),
    }
}

/// [`resolve`] of an owned object.
pub(in crate::elab::lean_meta) fn resolve_owned<C: Core>(rt: &mut Rt<H<C>>, o: Obj) -> R<Obj> {
    match o.borrow().external::<LazyValue>() {
        Some(l) => Ok(built(rt, l.get())?.to_owned()),
        None => Ok(o),
    }
}

fn built<'a, C: Core>(rt: &mut Rt<H<C>>, l: &'a LazyValue) -> R<Ref<'a>> {
    if let Some(&b) = l.built.get() {
        return Ok(b);
    }
    let e = decode(&mut rt.host, l);
    let mut graph = Some(genuine(rt, e)?);
    // Only the initialization that wins makes its graph persistent: another thread's graph of the same value, built
    // meanwhile, stays owned and is dropped here.
    let b = *l.built.get_or_init(|| graph.take().expect("a graph").persist());
    if graph.is_none() {
        rt.host.exts.lazy_values.built[l.kind] += 1;
    }
    Ok(b)
}

/// Lean's own object of the closed store term `e`, built with Lean's constructors, so its `Expr.data` is Lean's. The
/// graph holds this runtime's cached name and literal objects, which persisting it makes immortal: a persistent
/// object is not therefore an image's.
fn genuine<C: Core>(rt: &mut Rt<H<C>>, e: Expr) -> R<Obj> {
    use crate::expr::E;
    use super::handles::tags;
    use lean_rt::typed::Value;
    let mut exprs: rustc_hash::FxHashMap<u32, Obj> = Default::default();
    let mut levels: rustc_hash::FxHashMap<u32, Obj> = Default::default();
    let mut stack = vec![(e, false)];
    while let Some((x, ready)) = stack.pop() {
        if exprs.contains_key(&x.0) {
            continue;
        }
        let n = rt.elab().m.st_ref().get(x);
        if !ready {
            stack.push((x, true));
            match n {
                E::App(f, a) => stack.extend([(a, false), (f, false)]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([(b, false), (t, false)]),
                E::Let(_, t, v, b, _) => stack.extend([(b, false), (v, false), (t, false)]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push((y, false)),
                _ => {}
            }
            continue;
        }
        let ctor = rt.host.hs.expr_ctor;
        // A child's object, owned for the constructor, which takes it.
        let kid = |exprs: &rustc_hash::FxHashMap<u32, Obj>, k: Expr| Value::Obj(exprs[&k.0].clone());
        let name = |rt: &mut Rt<H<C>>, n| Value::Obj(syntax::lean_name_owned(&mut rt.host, n).erase());
        let o = match n {
            E::BVar(j) => rt.call_values(ctor[tags::BVAR], vec![Value::Obj(Obj::scalar(j as usize))])?,
            E::FVar(_) | E::MVar(_) => return Err(lean_rt::interp::Trap("a variable in an imported value".into())),
            E::Sort(l) => {
                let l = Value::Obj(level(rt, &mut levels, l)?);
                rt.call_values(ctor[tags::SORT], vec![l])?
            }
            E::Const(c, us) => {
                let c = name(rt, c);
                let us = Value::Obj(level_list(rt, &mut levels, us)?.erase());
                rt.call_values(ctor[tags::CONST], vec![c, us])?
            }
            E::App(f, a) => rt.call_values(ctor[tags::APP], vec![kid(&exprs, f), kid(&exprs, a)])?,
            E::Lam(y, bi, t, b) | E::Pi(y, bi, t, b) => {
                let c = ctor[if matches!(n, E::Lam(..)) { tags::LAM } else { tags::FORALL }];
                let y = name(rt, y);
                rt.call_values(c, vec![y, kid(&exprs, t), kid(&exprs, b), Value::Scalar(handles::bi_byte(bi))])?
            }
            E::Let(y, t, v, b, nondep) => {
                let y = name(rt, y);
                rt.call_values(ctor[tags::LET], vec![y, kid(&exprs, t), kid(&exprs, v), kid(&exprs, b), Value::Scalar(nondep as u64)])?
            }
            E::Nat(_) | E::BigNat(_) | E::Str(_) => {
                let l = Value::Obj(handles::literal(&mut rt.host, x, n).erase());
                rt.call_values(ctor[tags::LIT], vec![l])?
            }
            E::MData(kv, y) => {
                let kv = Value::Obj(handles::kvmap(&mut rt.host, kv).erase());
                rt.call_values(ctor[tags::MDATA], vec![kv, kid(&exprs, y)])?
            }
            E::Proj(s, j, y) => {
                let s = name(rt, s);
                let index = Value::Obj(handles::projection_index(&mut rt.host, j).erase());
                rt.call_values(ctor[tags::PROJ], vec![s, index, kid(&exprs, y)])?
            }
        };
        exprs.insert(x.0, o);
    }
    Ok(exprs.remove(&e.0).expect("the root"))
}

fn level<C: Core>(rt: &mut Rt<H<C>>, levels: &mut rustc_hash::FxHashMap<u32, Obj>, l: crate::level::Level) -> R<Obj> {
    use crate::level::LNode;
    use lean_rt::typed::Value;
    if let Some(o) = levels.get(&l.0) {
        return Ok(o.clone());
    }
    let n = rt.elab().m.st_ref().lv.get(l);
    let ctor = rt.host.hs.level_ctor;
    let o = match n {
        LNode::Zero => Obj::scalar(0),
        LNode::Succ(u) => {
            let u = Value::Obj(level(rt, levels, u)?);
            rt.call_values(ctor[1], vec![u])?
        }
        LNode::Max(u, v) | LNode::IMax(u, v) => {
            let (u, v) = (Value::Obj(level(rt, levels, u)?), Value::Obj(level(rt, levels, v)?));
            rt.call_values(ctor[if matches!(n, LNode::Max(..)) { 2 } else { 3 }], vec![u, v])?
        }
        LNode::Param(p) => {
            let p = Value::Obj(syntax::lean_name_owned(&mut rt.host, p).erase());
            rt.call_values(ctor[4], vec![p])?
        }
        LNode::MVar(_) => return Err(lean_rt::interp::Trap("a universe variable in an imported value".into())),
    };
    levels.insert(l.0, o.clone());
    Ok(o)
}

/// The `List Level` of `us`.
fn level_list<C: Core>(rt: &mut Rt<H<C>>, levels: &mut rustc_hash::FxHashMap<u32, Obj>, us: crate::level::Levels) -> R<Obj> {
    let us = rt.elab().m.st_ref().lv.list_get(us).to_vec();
    let items = us.into_iter().map(|u| level(rt, levels, u)).collect::<R<Vec<_>>>()?;
    Ok(items.into_iter().rev().fold(Obj::scalar(0), |tail, u| Obj::ctor(1, [u, tail], 0)))
}
