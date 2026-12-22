//! Lean's inference cache, shared by native inference and the calling MetaM.
#![forbid(unsafe_code)]
use super::{MetaHost, boundary, handles, lend::Lend, phm, terms};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::Meta as Engine;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Obj, Ref};
use lean_rt::view::StRef;
use lean_rt::views as lean;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

type Key = lean::ExprConfigCacheKey;
type Map = lean::PersistentHashMap<Key, lean::Expr>;
type State = StRef<lean::MetaState>;

/// A retained universe metavariable is rigid in the store but an mvar
/// to Lean. The full data word distinguishes it from a level parameter.
pub(super) fn has_mvar<C: Core>(rt: &mut Rt<MetaHost<C>>, expr: Ref<lean::Expr>) -> R<bool> {
    let flags = handles::expr_flags(rt, expr.erase())?;
    if flags & (1 << 43) != 0 && expr.is_external() && rt.host.hs.has_retained_lmvars() {
        return Ok(handles::expr_data(rt, expr.erase())? & (3 << 41) != 0);
    }
    Ok(flags & (3 << 41) != 0)
}

fn hash<C: Core>(rt: &mut Rt<MetaHost<C>>, expr: Ref<lean::Expr>, key: u64) -> R<u64> {
    let h = handles::expr_data(rt, expr.erase())? as u32;
    Ok(lean_rt::name::mix_hash(u64::from(h), key))
}

struct Keys<'a, C: Core>(&'a mut Rt<MetaHost<C>>);

impl<C: Core> phm::Keys<Key> for Keys<'_, C> {
    type Error = Trap;
    fn hash(&mut self, k: Ref<Key>) -> R<u64> {
        hash(self.0, k.expr(), k.config_key())
    }
    fn equal(&mut self, a: Ref<Key>, b: Ref<Key>) -> R<bool> {
        Ok(self.hash(a)? == self.hash(b)?)
    }
}

fn update<C: Core>(
    rt: &mut Rt<MetaHost<C>>, state: Ref<State>,
    f: impl FnOnce(&mut Rt<MetaHost<C>>, Obj<Map>) -> R<Obj<Map>>,
) -> R<()> {
    state.take_with(rt, |rt, s| {
        let s = s.into_mut().try_update_cache(|cache| {
            let cache = cache.into_mut().try_update_infer_type(|map| f(rt, map))?;
            Ok::<_, Trap>(cache.into_obj())
        })?;
        Ok((s.into_obj(), ()))
    })
}

/// A direct Lean insert or eviction replaces one hash bucket. Unpin
/// the map during the update, preserving other native hits on that root.
fn change<C: Core>(
    rt: &mut Rt<MetaHost<C>>, state: Ref<State>, hash: u64,
    f: impl FnOnce(&mut Rt<MetaHost<C>>, Obj<Map>) -> R<Obj<Map>>,
) -> R<()> {
    update(rt, state, |rt, map| {
        let memo = &mut rt.host.hs.inference;
        if !memo.matches(map.borrow()) { return f(rt, map); }
        memo.root = None;
        memo.remove(hash);
        let map = f(rt, map)?;
        rt.host.hs.inference.root = Some(map.clone());
        Ok(map)
    })
}

pub(super) fn find<C: Core>(
    rt: &mut Rt<MetaHost<C>>, state: Ref<State>, expr: Ref<lean::Expr>, key: u64,
) -> R<Option<Obj<lean::Expr>>> {
    let h = hash(rt, expr, key)?;
    Ok(probe(rt, state, expr, key, h)?.map(|(ty, _)| ty))
}

/// With no sharing, each ordinary constructor costs at most one unit in
/// Expr.equalBudgeted. Bound the full walk, including repeated subtrees.
/// Metadata and strings have separate payload charges.
fn fits_budget(st: &crate::env::Store, e: Expr) -> bool {
    fn visit(st: &crate::env::Store, e: Expr, left: &mut usize) -> bool {
        if *left == 0 { return false; }
        *left -= 1;
        match st.get(e) {
            E::App(f, x) | E::Lam(_, _, f, x) | E::Pi(_, _, f, x) =>
                visit(st, f, left) && visit(st, x, left),
            E::Let(_, t, v, b, _) => visit(st, t, left) && visit(st, v, left) && visit(st, b, left),
            E::Proj(_, _, x) => visit(st, x, left),
            E::MData(..) | E::Str(..) => false,
            E::Const(..) | E::Sort(_) | E::BVar(_) | E::FVar(_) | E::MVar(_) | E::Nat(_) | E::BigNat(_) => true,
        }
    }
    visit(st, e, &mut 64)
}

fn probe<C: Core>(
    rt: &mut Rt<MetaHost<C>>, state: Ref<State>, expr: Ref<lean::Expr>, key: u64, h: u64,
) -> R<Option<(Obj<lean::Expr>, bool)>> {
    let st = state.get_owned();
    let map = st.borrow().cache().infer_type();
    let entry = phm::phm_find(map, h, |k| Ok::<_, Trap>(
        k.expr().same(expr) && k.config_key() == key || hash(rt, k.expr(), k.config_key())? == h
    ))?;
    let Some((k, v)) = entry else { return Ok(None) };
    if k.config_key() != key { return Ok(None); }
    if k.expr().same(expr) { return Ok(Some((v.to_owned(), true))); }
    if !rt.host.hs.has_retained_lmvars()
        && let Some(e) = rt.host.hs.converted_expr(expr.erase())
        && rt.host.hs.converted_expr(k.expr().erase()) == Some(e)
        && fits_budget(rt.host.elab_ref().m.st_ref(), e)
    {
        return Ok(Some((v.to_owned(), false)));
    }
    match terms::eq_budgeted(rt, expr, k.expr(), true, 64)? {
        1 => Ok(Some((v.to_owned(), false))),
        2 => {
            let k = k.to_owned();
            drop(st);
            change(rt, state, h, |rt, map| phm::phm_erase(&mut Keys(rt), map, h, k.borrow()))?;
            Ok(None)
        }
        _ => Ok(None),
    }
}

pub(super) fn insert<C: Core>(
    rt: &mut Rt<MetaHost<C>>, state: Ref<State>, expr: Obj<lean::Expr>, key: u64, ty: Obj<lean::Expr>,
) -> R<()> {
    let h = hash(rt, expr.borrow(), key)?;
    let k = Obj::<Key>::new(expr, key);
    change(rt, state, h, |rt, map| phm::phm_insert(&mut Keys(rt), map, h, 1, k, ty))
}

type NativeKey = (Expr, u64);
type Writes = SmallVec<[(NativeKey, Expr, Option<Obj<lean::Expr>>, Option<u64>); 2]>;

pub(crate) enum Lookup {
    Hit(Expr),
    Miss(Option<Obj<lean::Expr>>, Option<u64>),
}

/// A single root pins the keys of native reads and writes. A raw state
/// restore or any Lean-side map change makes that index inapplicable.
#[derive(Default)]
pub(super) struct Memo {
    root: Option<Obj<Map>>,
    entries: FxHashMap<NativeKey, (Expr, Option<usize>)>,
    hashes: FxHashMap<u64, NativeKey>,
}

impl Memo {
    pub(super) fn clear(&mut self) {
        self.root = None;
        self.entries.clear();
        self.hashes.clear();
    }

    pub(super) fn collect(&mut self) {
        if self.root.as_ref().is_some_and(|r| r.borrow().erase().is_sole_reference()) {
            self.clear();
        }
    }

    fn matches(&self, map: Ref<Map>) -> bool {
        self.root.as_ref().is_some_and(|r| r.borrow().same(map))
    }

    fn pin(&mut self, map: Ref<Map>) {
        if !self.matches(map) {
            self.clear();
            self.root = Some(map.to_owned());
        }
    }

    fn remove(&mut self, h: u64) {
        if let Some(old) = self.hashes.remove(&h) {
            self.entries.remove(&old);
        }
    }

    fn extend(&mut self, h: u64, key: NativeKey, ty: Expr, original: Option<usize>) {
        if let Some(old) = self.hashes.insert(h, key) {
            self.entries.remove(&old);
        }
        self.entries.insert(key, (ty, original));
    }
}

/// The native scope of a MetaM inference cache. Nested zeta tracking and
/// nonempty zeta-delta sets start with no entries (Lean's withFreshCache).
/// Allocate their private cell only when they write or call Lean.
#[derive(Default)]
pub(crate) struct Scope {
    state: Option<Obj<State>>,
    writes: Writes,
}

type Input = (Expr, Obj<lean::Expr>);
type Inputs = SmallVec<[Input; 2]>;

pub(crate) struct Bridge {
    caller: Obj<State>,
    module: crate::name::Name,
    module_file: bool,
    inputs: Inputs,
    domains: fn(&Bridge, &Engine, Expr) -> crate::meta::R<Inputs>,
    pub(crate) lookup: fn(&mut Engine, Expr, u64) -> crate::meta::R<Lookup>,
    pub(crate) scope: Scope,
}

impl Bridge {
    pub(crate) fn fresh(&mut self) -> Scope {
        std::mem::take(&mut self.scope)
    }

    pub(crate) fn store(&mut self, e: Expr, key: u64, ty: Expr, input: Option<Obj<lean::Expr>>, hash: Option<u64>) {
        self.scope.writes.push(((e, key), ty, input, hash));
    }

    pub(super) fn input(&mut self, e: Expr, input: Ref<lean::Expr>) {
        if !input.is_external() { self.inputs.push((e, input.to_owned())); }
    }

    /// The budgeted comparison can stop at an identical input, including a
    /// shared head, binder body, domain or projection argument. Two equal
    /// inputs have the same store term, so use this call's objects.
    fn original<'a, C: Core>(
        &'a self, rt: &mut Rt<MetaHost<C>>, engine: &Engine, e: Expr,
    ) -> R<Option<Ref<'a, lean::Expr>>> {
        use lean::ExprView as V;
        let st = &engine.st;
        'roots: for (root, obj) in self.inputs.iter().rev() {
            let (mut n, mut o) = (*root, obj.borrow());
            if n == e { return Ok(Some(o)); }
            while !o.is_external() {
                (n, o) = match (st.get(n), o.view(rt)?) {
                    (E::App(..), V::App(v)) => {
                        let (head, len) = st.app_head(n);
                        if head != e && matches!(st.get(head), E::Const(..) | E::FVar(_)) { break; }
                        o = v.fn_(rt)?;
                        for _ in 1..len {
                            if o.is_external() { continue 'roots; }
                            let V::App(next) = o.view(rt)? else { continue 'roots };
                            o = next.fn_(rt)?;
                        }
                        (head, o)
                    }
                    (E::Lam(_, _, _, body), V::Lam(v)) => (body, v.body(rt)?),
                    (E::Pi(_, _, _, body), V::ForallE(v)) => (body, v.body(rt)?),
                    (E::Let(_, _, _, body, _), V::LetE(v)) => (body, v.body(rt)?),
                    (E::Proj(_, _, x), V::Proj(v)) => (x, v.struct_(rt)?),
                    (E::MData(_, x), V::Mdata(v)) => (x, v.expr(rt)?),
                    _ => break,
                };
                if n == e { return Ok(Some(o)); }
            }
        }
        Ok(None)
    }
}

/// The same store expression can occur in more than one domain and in
/// the body. Keep each occurrence's object until its turn in the fold.
fn domains<C: Core>(b: &Bridge, engine: &Engine, e: Expr) -> crate::meta::R<Inputs> {
    let mut layer = super::Meta::<C>::enter_alone().expect("a loaded meta layer");
    let rt = &mut layer.rt;
    let mut read = || -> R<Inputs> {
        let mut inputs = Inputs::new();
        let Some(mut obj) = b.original(rt, engine, e)? else { return Ok(inputs) };
        let mut t = e;
        while let E::Pi(_, _, d, body) = engine.st.get(t) {
            if obj.is_external() { return Ok(Inputs::new()); }
            let lean::ExprView::ForallE(v) = obj.view(rt)? else { return Ok(Inputs::new()) };
            inputs.push((d, v.binder_type(rt)?.to_owned()));
            obj = v.body(rt)?;
            t = body;
        }
        Ok(inputs)
    };
    read().map_err(crate::meta::Ex::trap)
}

impl Engine {
    pub(crate) fn domain_origins(&self, e: Expr) -> crate::meta::R<Inputs> {
        match &self.infer_bridge {
            Some(b) if !b.inputs.is_empty() => (b.domains)(b, self, e),
            _ => Ok(Inputs::new()),
        }
    }

    pub(crate) fn domain_level(&mut self, d: Expr, origin: Option<Input>) -> crate::meta::R<crate::level::Level> {
        let Some(input) = origin.filter(|(orig, _)| *orig == d) else { return self.get_level(d); };
        self.infer_bridge.as_mut().unwrap().inputs.push(input);
        let result = self.get_level(d);
        self.infer_bridge.as_mut().unwrap().inputs.pop();
        result
    }
}

fn replace_map(s: Obj<lean::MetaState>, map: Obj<Map>) -> (Obj<lean::MetaState>, Obj<Map>) {
    let mut s = s.into_mut();
    let mut old = None;
    s.update_cache(|cache| {
        let mut cache = cache.into_mut();
        old = Some(cache.replace_infer_type(map));
        cache.into_obj()
    });
    (s.into_obj(), old.unwrap())
}

fn active<C: Core>(rt: &mut Rt<MetaHost<C>>) -> Obj<State> {
    let b = rt.elab().m.engine().infer_bridge.as_ref().unwrap();
    if let Some(state) = &b.scope.state { return state.clone(); }
    let empty = Obj::<Map>::entries(Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<_, _, _>>::null())));
    let (s, _) = replace_map(b.caller.borrow().get_owned(), empty);
    let state = rt.new_ref(s);
    rt.elab().m.engine().infer_bridge.as_mut().unwrap().scope.state = Some(state.clone());
    state
}

/// Run a Lean callback with the cache of the active native scope. Even if
/// the callback throws, only the enclosing map is visible on scope exit.
pub(super) fn callback<C: Core, T>(
    rt: &mut Rt<MetaHost<C>>, state: Ref<State>, run: impl FnOnce(&mut Rt<MetaHost<C>>) -> R<T>,
) -> R<T> {
    let Some(b) = rt.elab().m.engine().infer_bridge.as_ref() else { return run(rt) };
    if !b.caller.borrow().same(state) { return run(rt); }
    publish(rt)?;
    let local = active(rt);
    if local.borrow().same(state) { return run(rt); }
    let map = local.borrow().with_value(rt, |s| s.cache().infer_type().to_owned());
    let saved = state.modify(rt, |s| replace_map(s, map))?;
    let result = run(rt);
    let map = state.modify(rt, |s| replace_map(s, saved))?;
    local.borrow().modify(rt, |s| replace_map(s, map))?;
    result
}

/// Flush pending writes of an enclosing native entry before re-entering on the same `Meta.State`,
/// so inner lookups observe outer inserts and write ordering is preserved on hash collisions.
pub(super) fn publish_if_same<C: Core>(rt: &mut Rt<MetaHost<C>>, sref: Ref<State>) -> R<()> {
    if rt.elab().m.engine().infer_bridge.as_ref().is_some_and(|b|
        b.caller.borrow().same(sref) || b.scope.state.as_ref().is_some_and(|s| s.borrow().same(sref))
    ) {
        publish(rt)?;
    }
    Ok(())
}

/// Make outstanding inserts visible when Lean reads the map, at a
/// callback, or when the entry returns.
pub(super) fn publish<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<()> {
    let Some(b) = rt.elab().m.engine().infer_bridge.as_mut() else { return Ok(()) };
    if b.scope.writes.is_empty() { return Ok(()); }
    let writes = std::mem::take(&mut b.scope.writes);
    let state = active(rt);
    update(rt, state.borrow(), |rt, mut map| {
        let memo = &mut rt.host.hs.inference;
        if !memo.matches(map.borrow()) {
            memo.clear();
        }
        // State and Cache have both been unshared. Drop our own pin before
        // inserting so the map can reuse any path no saved state still sees.
        memo.root = None;
        for ((e, key), ty, original, _) in writes {
            let addr = original.as_ref().map(|o| o.borrow().addr());
            let obj = original.unwrap_or_else(|| handles::term(&mut rt.host, e));
            let value = handles::term(&mut rt.host, ty);
            if rt.host.hs.has_retained_lmvars() && (has_mvar(rt, obj.borrow())? || has_mvar(rt, value.borrow())?) {
                continue;
            }
            let h = hash(rt, obj.borrow(), key)?;
            let k = Obj::<Key>::new(obj, key);
            map = phm::phm_insert(&mut Keys(rt), map, h, 1, k, value)?;
            rt.host.hs.inference.extend(h, (e, key), ty, addr);
        }
        rt.host.hs.inference.root = Some(map.clone());
        Ok(map)
    })
}

fn expr_hash_with(
    hs: &mut handles::Handles,
    names: &crate::shared::LaneMap<u32, Ref<'static, lean_rt::views::Name>>,
    st: &crate::env::Store,
    e: Expr,
    key: u64,
    input: Option<Ref<lean::Expr>>,
) -> R<Option<u64>> {
    let data = match input {
        Some(o) if !o.is_external() => o.erase().scalar_field::<u64>(o.erase().num_objs(), 0),
        Some(o) => {
            let Some((kind, slot)) = o.erase().external_word() else { return Ok(None) };
            if kind & 0xff != handles::K_EXPR { return Ok(None); }
            match hs.slot_data(slot) {
                Some(d) => d,
                None => match handles::expr_data_with(hs, names, st, Expr((kind >> 32) as u32))? {
                    Some(d) => d,
                    None => return Ok(None),
                },
            }
        }
        None => match hs.cached_expr_data(e) {
            Some(d) => d,
            None => match handles::expr_data_with(hs, names, st, e)? {
                Some(d) => d,
                None => return Ok(None),
            },
        },
    };
    Ok(Some(lean_rt::name::mix_hash(data as u32 as u64, key)))
}

/// A computed hash and an already converted result suffice when no
/// structural comparison or eviction is needed. An unresolved comparison
/// requires lending the store to Lean's object operations.
fn cached_probe(
    hs: &mut handles::Handles,
    names: &crate::shared::LaneMap<u32, Ref<'static, lean_rt::views::Name>>,
    engine: &Engine,
    map: Ref<Map>,
    e: Expr,
    key: u64,
    h: u64,
    input: Option<Ref<lean::Expr>>,
) -> R<Option<Option<Expr>>> {
    if hs.has_retained_lmvars() { return Ok(None); }
    enum ProbeErr { Unresolved, Trap(Trap) }
    let entry = match phm::phm_find(map, h, |k| {
        let o = k.expr();
        if k.config_key() == key && (input.is_some_and(|q| o.same(q))
            || hs.converted_expr(o.erase()) == Some(e)
                && ((input.is_none() && o.is_external()) || fits_budget(&engine.st, e)))
        {
            return Ok(true);
        }
        let d = if let Some((kind, slot)) = o.erase().external_word() {
            if kind & 0xff != handles::K_EXPR { return Err(ProbeErr::Unresolved); }
            match hs.slot_data(slot) {
                Some(d) => d,
                None => match handles::expr_data_with(hs, names, &engine.st, Expr((kind >> 32) as u32)) {
                    Ok(Some(d)) => d,
                    Ok(None) => return Err(ProbeErr::Unresolved),
                    Err(t) => return Err(ProbeErr::Trap(t)),
                },
            }
        } else {
            o.erase().scalar_field::<u64>(o.erase().num_objs(), 0)
        };
        if lean_rt::name::mix_hash(d as u32 as u64, k.config_key()) == h {
            return if k.config_key() != key { Ok(true) } else { Err(ProbeErr::Unresolved) };
        }
        Ok(false)
    }) {
        Ok(entry) => entry,
        Err(ProbeErr::Unresolved) => return Ok(None),
        Err(ProbeErr::Trap(t)) => return Err(t),
    };
    let Some((k, value)) = entry else { return Ok(Some(None)); };
    if k.config_key() != key { return Ok(Some(None)); }
    let Some(ty) = hs.converted_expr(value.erase()) else { return Ok(None); };
    Ok((!engine.st.ex.has_any_mvar(ty)).then_some(Some(ty)))
}

fn lookup<C: Core>(engine: &mut Engine, e: Expr, key: u64) -> crate::meta::R<Lookup> {
    let b = engine.infer_bridge.as_ref().unwrap();
    let mut layer = super::Meta::<C>::enter_alone().expect("a loaded meta layer");
    let rt = &mut layer.rt;
    let input = b.original(rt, engine, e).map_err(crate::meta::Ex::trap)?;
    let h = expr_hash_with(&mut rt.host.hs, &rt.host.names, &engine.st, e, key, input)
        .map_err(crate::meta::Ex::trap)?;
    let miss = || Lookup::Miss(input.map(|x| x.to_owned()), h);
    if let Some(h) = h && !rt.host.hs.has_retained_lmvars() {
        let mut pending_conflict = false;
        for &((x, k), ty, ref po, wh) in b.scope.writes.iter().rev() {
            let wh = match wh {
                Some(wh) => Some(wh),
                None => expr_hash_with(
                    &mut rt.host.hs, &rt.host.names, &engine.st, x, k, po.as_ref().map(Obj::borrow),
                ).map_err(crate::meta::Ex::trap)?,
            };
            let Some(wh) = wh else {
                pending_conflict = true;
                break;
            };
            if wh == h {
                if k != key {
                    return Ok(miss());
                }
                if x == e && (input.is_some_and(|q| po.as_ref().is_some_and(|o| o.borrow().same(q)))
                    || fits_budget(&engine.st, e))
                {
                    return Ok(Lookup::Hit(engine.fvars_in_context(engine.lctx, ty)));
                }
                pending_conflict = true;
                break;
            }
        }
        if !pending_conflict {
            let Some(state) = &b.scope.state else { return Ok(miss()) };
            let st = state.borrow().get_owned();
            let map = st.borrow().cache().infer_type();
            if rt.host.hs.inference.matches(map) {
                if let Some(&(ty, original)) = rt.host.hs.inference.entries.get(&(e, key))
                    && (input.map(|o| o.addr()) == original || fits_budget(&engine.st, e))
                {
                    // A native value in the cache is a handle to this exact
                    // mvar-free term. As in to_expr_here, interpret its free
                    // variables in the reading context, not the writing one.
                    return Ok(Lookup::Hit(engine.fvars_in_context(engine.lctx, ty)));
                }
            } else if phm::phm_empty(map) {
                return Ok(miss());
            }
            if let Some(hit) = cached_probe(&mut rt.host.hs, &rt.host.names, engine, map, e, key, h, input)
                .map_err(crate::meta::Ex::trap)?
            {
                return Ok(match hit {
                    Some(ty) => Lookup::Hit(engine.fvars_in_context(engine.lctx, ty)),
                    None => miss(),
                });
            }
        }
    }
    let original = input.map(|o| o.to_owned());
    let mut el = rt.host.can_unfold_elabs.borrow_mut().pop().unwrap_or_else(||
        Box::new(crate::elab::Elab::with_kinds(C::vacant(engine), (**rt.host.inference_kinds.as_ref().unwrap()).clone())));
    el.module = b.module;
    el.module_file = b.module_file;
    std::mem::swap(el.m.engine(), engine);
    let result = rt.with_replaced_elab(&mut el, |rt| {
        publish(rt)?;
        let state = active(rt);
        let obj = original.as_ref().cloned().unwrap_or_else(|| handles::term(&mut rt.host, e));
        if rt.host.hs.has_retained_lmvars() && has_mvar(rt, obj.borrow())? {
            return Ok(None);
        }
        let h = hash(rt, obj.borrow(), key)?;
        let Some((hit, same)) = probe(rt, state.borrow(), obj.borrow(), key, h)? else { return Ok(None) };
        let term = handles::to_expr(&mut rt.host, hit.borrow().erase())?;
        // Only this exact key is kept alive by the map. A structural hit on
        // another copy must continue to spend Lean's comparison budget.
        if same && !has_mvar(rt, hit.borrow())? {
            let st = state.borrow().get_owned();
            let memo = &mut rt.host.hs.inference;
            memo.pin(st.borrow().cache().infer_type());
            memo.extend(h, (e, key), term, original.as_ref().map(|o| o.borrow().addr()));
        }
        Ok(Some(boundary::in_context(rt, term)))
    });
    std::mem::swap(el.m.engine(), engine);
    rt.host.can_unfold_elabs.borrow_mut().push(el);
    Ok(match result.map_err(crate::meta::Ex::trap)? {
        None => Lookup::Miss(original, h),
        Some(ty) => Lookup::Hit(ty),
    })
}

pub(super) fn enter<C: Core>(rt: &mut Rt<MetaHost<C>>, sref: Ref<State>) -> Option<Bridge> {
    if rt.host.inference_kinds.is_none() {
        rt.host.inference_kinds = Some(Box::new(rt.elab().k.clone()));
    }
    let el = rt.elab();
    let (module, module_file) = (el.module, el.module_file);
    el.m.engine().infer_bridge.replace(Bridge {
        caller: sref.to_owned(), module, module_file, lookup: lookup::<C>, inputs: Inputs::new(), domains: domains::<C>,
        scope: Scope { state: Some(sref.to_owned()), writes: Writes::new() },
    })
}
