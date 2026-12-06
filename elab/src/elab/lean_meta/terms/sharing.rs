//! Lean's alpha-sharing traversal, retaining its persistent set, pointer cache and admission checks.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::view::Opt;
use lean_rt::views::{AssocList, AssocListMut, AssocListView, StateResult, StateResultView};

pub(super) type PointerMap<V> = lean::HashMapRaw<lean::Expr, V>;
type AlphaSet = lean::PhmNode<lean::Expr, Any>;
type ShareResult<S> = StateResult<<S as ShareState>::Error, S, lean::Expr>;
type ShareArgs<'a, S> = (Obj<lean::Expr>, Ref<'a, lean::AlphaShareContext>, Obj<S>);

const HASH: &str = "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.alphaHash";
const SHARE: &str = "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go";
const INC: &str = "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.shareCommonAlphaInc.go";
const INSERT: &str = "Std.DHashMap.Internal.Raw₀.insert._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_1._redArg";
const FIND: &str = "Std.DHashMap.Internal.Raw₀.Const.get?._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go.spec_1._redArg";
const SET_INSERT: &str = "Lean.PersistentHashMap.insert._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_2._redArg";

pub(super) struct Functions {
    hash: Fun<(E<'static>,), u64>,
    dummy: Fun<(), Obj<lean::Expr>>,
    share: Fun<ShareArgs<'static, lean::AlphaShareState>, Obj<ShareResult<lean::AlphaShareState>>>,
    incremental: Fun<ShareArgs<'static, AlphaSet>, Obj<ShareResult<AlphaSet>>>,
}

impl Functions {
    pub(super) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Self {
        let [hash, dummy, share, incremental] = [HASH, "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.dummy", SHARE, INC]
            .map(|name| super::super::fun(rt, name));
        Self { hash: rt.typed_fn(hash), dummy: rt.typed_fn(dummy), share: rt.typed_fn(share), incremental: rt.typed_fn(incremental) }
    }
}

struct AlphaKeys<'a, C: Core>(&'a mut Rt<H<C>>);

impl<C: Core> super::super::phm::Keys<lean::Expr> for AlphaKeys<'_, C> {
    type Error = lean_rt::interp::Trap;
    fn hash(&mut self, key: E) -> R<u64> { alpha_hash_of(self.0, key) }
    fn equal(&mut self, key: E, other: E) -> R<bool> { super::queries::alpha_eq_of(self.0, key, other) }
}

fn alpha_insert<C: Core>(rt: &mut Rt<H<C>>, set: Obj<AlphaSet>, key: Obj<lean::Expr>, value: Obj) -> R<Obj<AlphaSet>> {
    let hash = alpha_hash_of(rt, key.borrow())?;
    super::super::phm::phm_insert(&mut AlphaKeys(rt), set, hash, 1, key, value)
}

// ExprPtr's hash and Raw₀'s bucket scrambling. The map owns the expression itself.
fn pointer_bucket(key: E, len: usize) -> usize {
    let hash = (key.addr() >> 3) as u64;
    let fold = hash ^ (hash >> 32);
    ((fold ^ (fold >> 16)) as usize) & (len - 1)
}

/// The value for `key`, borrowed from the ExprPtr map.
pub(super) fn pointer_find<'a, V>(map: Ref<'a, PointerMap<V>>, key: E) -> Option<Ref<'a, V>> {
    let buckets = map.buckets();
    let mut bucket = buckets.get(pointer_bucket(key, buckets.len())).expect("the pointer bucket");
    while let AssocListView::Cons(entry) = bucket.view() {
        if entry.key().same(key) { return Some(entry.value()); }
        bucket = entry.tail();
    }
    None
}

pub(super) fn pointer_empty<V>() -> Obj<PointerMap<V>> {
    Obj::<PointerMap<V>>::new(Obj::small(0), Obj::array_of((0..8).map(|_| Obj::<AssocList<lean::Expr, V>>::nil())))
}

/// Raw₀.insert for ExprPtr keys, consuming its map, key and value.
pub(super) fn pointer_insert<V>(map: Obj<PointerMap<V>>, key: Obj<lean::Expr>, value: Obj<V>) -> Obj<PointerMap<V>> {
    type Bucket<V> = AssocList<lean::Expr, V>;
    let found = pointer_find(map.borrow(), key.borrow()).is_some();
    let size = map.borrow().size().to_machine::<usize>().expect("a hash map size fits usize");
    let mut map = map.into_mut();
    let mut buckets = map.replace_buckets(Obj::empty());
    let n = buckets.borrow().len();
    let i = pointer_bucket(key.borrow(), n);
    let bucket = buckets.replace(i, Obj::<Bucket<V>>::nil());
    if found {
        // Keep the prefix and its order, reusing each exclusive list cell.
        let mut prefix = Vec::new();
        let mut rest = bucket;
        loop {
            let AssocListView::Cons(entry) = rest.borrow().view() else { unreachable!("the bucket contains the key") };
            let matching = entry.key().same(key.borrow());
            let AssocListMut::Cons(mut entry) = rest.into_mut() else { unreachable!("a bucket entry") };
            if matching {
                entry.set_key(key);
                entry.set_value(value);
                rest = entry.into_obj();
                break;
            }
            rest = entry.replace_tail(Obj::<Bucket<V>>::nil());
            prefix.push(entry);
        }
        for mut entry in prefix.into_iter().rev() {
            entry.set_tail(rest);
            rest = entry.into_obj();
        }
        buckets.put(i, rest);
    } else {
        buckets.put(i, Obj::<Bucket<V>>::cons(key, value, bucket));
        map.set_size(Obj::small(size + 1));
        if (size + 1) * 4 / 3 > n {
            let mut expanded = Obj::array_of((0..n * 2).map(|_| Obj::<Bucket<V>>::nil()));
            // Raw₀.expand folds buckets in array order and lists head to tail.
            for j in 0..n {
                let mut bucket = buckets.replace(j, Obj::<Bucket<V>>::nil());
                while let AssocListView::Cons(entry) = bucket.borrow().view() {
                    let k = pointer_bucket(entry.key(), n * 2);
                    let AssocListMut::Cons(mut entry) = bucket.into_mut() else { unreachable!("a bucket entry") };
                    bucket = entry.replace_tail(expanded.replace(k, Obj::<Bucket<V>>::nil()));
                    expanded.put(k, entry.into_obj());
                }
            }
            buckets = expanded;
        }
    }
    map.set_buckets(buckets);
    map.into_obj()
}

/// The key of `set` alpha-equivalent to `e`, optionally treating Lean's dummy key as absent.
fn shared_key<'a, C: Core>(rt: &mut Rt<H<C>>, set: Ref<'a, AlphaSet>, hash: u64, e: E, skip_dummy: bool) -> R<Option<E<'a>>> {
    let Some((key, _)) = super::queries::alpha_find(rt, set, hash, e)? else { return Ok(None); };
    if !skip_dummy || !matches!(key.view(rt)?, ExprView::Const(_)) { return Ok(Some(key)); }
    let f = fns(rt).sharing.dummy;
    let dummy = rt.call_fn(f, ())?;
    Ok((!key.same(dummy.borrow())).then_some(key))
}

fn child_hash<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<u64> {
    Ok(if matches!(e.view(rt)?, ExprView::Bvar(_) | ExprView::Fvar(_) | ExprView::Mvar(_) | ExprView::Sort(_) | ExprView::Const(_) | ExprView::Lit(_)) {
        expr_data(rt, e)? as u32 as u64
    } else { (e.addr() >> 3) as u64 })
}

fn alpha_hash_of<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<u64> {
    use lean_rt::name::mix_hash;
    macro_rules! hash {
        ($value:expr) => {{
            let child = $value?;
            child_hash(rt, child)?
        }};
    }
    Ok(match e.view(rt)? {
        ExprView::App(v) => mix_hash(hash!(v.fn_(rt)), hash!(v.arg(rt))),
        ExprView::Lam(v) => mix_hash(hash!(v.binder_type(rt)), hash!(v.body(rt))),
        ExprView::ForallE(v) => mix_hash(hash!(v.binder_type(rt)), hash!(v.body(rt))),
        ExprView::LetE(v) => mix_hash(if v.nondep(rt)? { 17 } else { 19 }, mix_hash(hash!(v.value(rt)), hash!(v.body(rt)))),
        ExprView::Mdata(v) => mix_hash(13, hash!(v.expr(rt))),
        ExprView::Proj(_) => { let f = fns(rt).sharing.hash; return rt.call_fn_ir(f, (e,)); }
        _ => expr_data(rt, e)? as u32 as u64,
    })
}

trait ShareState: Sized + 'static {
    /// The error type of the traversal's monad.
    type Error: 'static;
    const CACHED: bool;
    fn set(state: Ref<Self>) -> Ref<AlphaSet>;
    fn cached<'a>(state: Ref<'a, Self>, key: E) -> Option<E<'a>>;
    fn insert<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, key: Obj<lean::Expr>) -> R<Obj<Self>>;
    fn go<C: Core>(rt: &Rt<H<C>>) -> Fun<ShareArgs<'static, Self>, Obj<ShareResult<Self>>>;
    fn save<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, e: Obj<lean::Expr>, r: Obj<lean::Expr>) -> R<(Obj<lean::Expr>, Obj<Self>)>;
    /// The state after `e`'s traversal found the key `form`, as `save` leaves it for a key already in the set.
    fn found(state: Obj<Self>, e: Obj<lean::Expr>, form: Obj<lean::Expr>) -> Obj<Self>;
}

impl ShareState for lean::AlphaShareState {
    type Error = Any;
    const CACHED: bool = true;
    fn set(state: Ref<Self>) -> Ref<AlphaSet> { state.set() }
    fn cached<'a>(state: Ref<'a, Self>, key: E) -> Option<E<'a>> { pointer_find(state.map(), key) }
    fn insert<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, key: Obj<lean::Expr>) -> R<Obj<Self>> {
        let state = state.into_mut().try_update_set(|set| alpha_insert(rt, set, key, Obj::scalar(0)))?;
        Ok(state.into_obj())
    }
    fn go<C: Core>(rt: &Rt<H<C>>) -> Fun<ShareArgs<'static, Self>, Obj<ShareResult<Self>>> { fns(rt).sharing.share }
    fn save<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, e: Obj<lean::Expr>, r: Obj<lean::Expr>) -> R<(Obj<lean::Expr>, Obj<Self>)> {
        let hash = alpha_hash_of(rt, r.borrow())?;
        let prev = shared_key(rt, state.borrow().set(), hash, r.borrow(), true)?;
        let fresh = prev.is_none();
        let canonical = match prev { Some(term) => term.to_owned(), None => r };
        let mut state = state.into_mut();
        if fresh {
            state = state.try_update_set(|set| alpha_insert(rt, set, canonical.clone(), Obj::scalar(0)))?;
        }
        state.update_map(|map| {
            let map = pointer_insert(map, e, canonical.clone());
            if fresh { pointer_insert(map, canonical.clone(), canonical.clone()) } else { map }
        });
        Ok((canonical, state.into_obj()))
    }
    fn found(state: Obj<Self>, e: Obj<lean::Expr>, form: Obj<lean::Expr>) -> Obj<Self> {
        let mut state = state.into_mut();
        state.update_map(|map| pointer_insert(map, e, form));
        state.into_obj()
    }
}

impl ShareState for AlphaSet {
    /// `AlphaShareCommon.Cache`.
    type Error = lean::HashMapRaw<lean::Expr, Any>;
    const CACHED: bool = false;
    fn set(state: Ref<Self>) -> Ref<AlphaSet> { state }
    fn cached<'a>(_: Ref<'a, Self>, _: E) -> Option<E<'a>> { None }
    fn insert<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, key: Obj<lean::Expr>) -> R<Obj<Self>> {
        alpha_insert(rt, state, key, Obj::scalar(0))
    }
    fn go<C: Core>(rt: &Rt<H<C>>) -> Fun<ShareArgs<'static, Self>, Obj<ShareResult<Self>>> { fns(rt).sharing.incremental }
    fn save<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, _e: Obj<lean::Expr>, r: Obj<lean::Expr>) -> R<(Obj<lean::Expr>, Obj<Self>)> {
        let hash = alpha_hash_of(rt, r.borrow())?;
        if let Some(prev) = shared_key(rt, state.borrow(), hash, r.borrow(), true)?.map(Ref::to_owned) {
            Ok((prev, state))
        } else {
            let state = alpha_insert(rt, state, r.clone(), Obj::scalar(0))?;
            Ok((r, state))
        }
    }
    fn found(state: Obj<Self>, _e: Obj<lean::Expr>, _form: Obj<lean::Expr>) -> Obj<Self> { state }
}

type VisitResult<S> = Result<(Obj<lean::Expr>, Obj<S>), Obj<ShareResult<S>>>;

fn visit<C: Core, S: ShareState>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: Ref<lean::AlphaShareContext>, mut state: Obj<S>) -> R<VisitResult<S>> {
    let term = e.borrow();
    let view = term.view(rt)?;
    let composite = matches!(view, ExprView::App(_) | ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::LetE(_) | ExprView::Mdata(_) | ExprView::Proj(_));
    if composite && let Some(term) = S::cached(state.borrow(), term) {
        return Ok(Ok((term.to_owned(), state)));
    }
    let hash = alpha_hash_of(rt, term)?;
    if let Some(term) = shared_key(rt, S::set(state.borrow()), hash, term, !S::CACHED || composite)? {
        return Ok(Ok((term.to_owned(), state)));
    }
    // A term handle's children are handles, never the set's keys, so Lean's traversal rebuilds it on every visit.
    // When the form it rebuilt to before is a key of this set, the traversal ends there again: each subterm finds the
    // key it found then, which inserts nothing and, without projection checks, throws nothing.
    let handle = composite && term.is_external() && !ctx.check_proj();
    if handle && let Some(form) = rt.host.hs.alpha_shared(term).map(Ref::to_owned) && is_key(rt, S::set(state.borrow()), form.borrow())? {
        let state = S::found(state, e, form.clone());
        return Ok(Ok((form, state)));
    }
    macro_rules! child {
        ($old:expr) => {{
            let old = $old?;
            match visit(rt, old.to_owned(), ctx, state)? {
                Ok((term, next)) => { state = next; (old, term) }
                Err(error) => return Ok(Err(error)),
            }
        }};
    }
    let rebuilt = match view {
        ExprView::App(v) => {
            let (old_fn, f) = child!(v.fn_(rt));
            let (old_arg, a) = child!(v.arg(rt));
            if old_fn.same(f.borrow()) && old_arg.same(a.borrow()) { None } else { Some(mk_app(rt, f, a)?) }
        }
        ExprView::Lam(v) => {
            let (old_ty, ty) = child!(v.binder_type(rt));
            let (old_body, body) = child!(v.body(rt));
            if old_ty.same(ty.borrow()) && old_body.same(body.borrow()) { None } else {
                let name = v.binder_name(rt)?.to_owned();
                let info = v.binder_info(rt)?;
                Some(mk_binding(rt, LAM, name, ty, body, info)?)
            }
        }
        ExprView::ForallE(v) => {
            let (old_ty, ty) = child!(v.binder_type(rt));
            let (old_body, body) = child!(v.body(rt));
            if old_ty.same(ty.borrow()) && old_body.same(body.borrow()) { None } else {
                let name = v.binder_name(rt)?.to_owned();
                let info = v.binder_info(rt)?;
                Some(mk_binding(rt, FORALL, name, ty, body, info)?)
            }
        }
        ExprView::LetE(v) => {
            let (old_ty, ty) = child!(v.type_(rt));
            let (old_value, value) = child!(v.value(rt));
            let (old_body, body) = child!(v.body(rt));
            if old_ty.same(ty.borrow()) && old_value.same(value.borrow()) && old_body.same(body.borrow()) { None } else {
                let name = v.decl_name(rt)?.to_owned();
                let nondep = v.nondep(rt)?;
                Some(mk_let(rt, name, ty, value, body, nondep)?)
            }
        }
        ExprView::Mdata(v) => {
            let (old, body) = child!(v.expr(rt));
            if old.same(body.borrow()) { None } else { let data = v.data(rt)?.to_owned(); Some(mk_mdata(rt, data, body)?) }
        }
        ExprView::Const(_) | ExprView::Proj(_) => {
            // Lean's admission checks may throw and return the state already accumulated.
            let f = S::go(rt);
            let out = rt.call_fn_ir(f, (e, ctx, state))?;
            return Ok(match out.borrow().view() {
                StateResultView::Ok(v) => Ok((v.field0().to_owned(), v.field1().to_owned())),
                StateResultView::Error(_) => Err(out),
            });
        }
        _ => {
            let state = S::insert(rt, state, e.clone())?;
            return Ok(Ok((e, state)));
        }
    };
    let rebuilt = rebuilt.unwrap_or_else(|| e.clone());
    let (form, state) = S::save(rt, state, e.clone(), rebuilt)?;
    if handle && !form.borrow().same(e.borrow()) {
        rt.host.hs.set_alpha_shared(e.erase(), form.clone());
    }
    Ok(Ok((form, state)))
}

/// Whether `e` is itself a key of `set`.
fn is_key<C: Core>(rt: &mut Rt<H<C>>, set: Ref<AlphaSet>, e: E) -> R<bool> {
    let hash = alpha_hash_of(rt, e)?;
    Ok(super::queries::alpha_find(rt, set, hash, e)?.is_some_and(|(key, _)| key.same(e)))
}

fn run<C: Core, S: ShareState>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: Ref<lean::AlphaShareContext>, state: Obj<S>) -> R<Obj<ShareResult<S>>> {
    Ok(match visit(rt, e, ctx, state)? {
        Ok((e, state)) => Obj::<ShareResult<_>>::ok(e, state),
        Err(error) => error,
    })
}

lean_rt::prim! {
    fn set_insert[C: Core](rt: H<C>) for lean_rt::overrides::PersistentHashMapInsertAtredArg => (set, key, value) -> Obj<AlphaSet> {
        alpha_insert(rt, set, key, value)
    }
}

lean_rt::prim! {
    fn map_insert[C: Core](_rt: H<C>) for lean_rt::overrides::DHashMapRawInsertAtredArg => (map, key, value) -> Obj<PointerMap<Any>> {
        Ok(pointer_insert(map, key, value))
    }
}

lean_rt::prim! {
    fn map_get[C: Core](_rt: H<C>) for lean_rt::overrides::DHashMapRawConstGetAtredArg => (map, key) -> Obj<Opt<Any>> {
        Ok(pointer_find(map, key).map_or_else(Obj::none, |value| Obj::some(value.to_owned())))
    }
}

lean_rt::prim! {
    fn alpha_hash[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymAlphaHash => (e) -> u64 {
        alpha_hash_of(rt, e)
    }
}

lean_rt::prim! {
    fn save[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymSaveredArg => (e, r, state) -> Obj<ShareResult<lean::AlphaShareState>> {
        let (value, state) = lean::AlphaShareState::save(rt, state, e, r)?;
        Ok(Obj::<ShareResult<_>>::ok(value, state))
    }
}

lean_rt::prim! {
    fn save_incremental[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymSaveIncredArg => (e, state) -> Obj<ShareResult<AlphaSet>> {
        let (value, state) = AlphaSet::save(rt, state, e.clone(), e)?;
        Ok(Obj::<ShareResult<_>>::ok(value, state))
    }
}

lean_rt::prim! {
    fn save_incremental_full[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymSaveInc => (e, _ctx, state) -> Obj<ShareResult<AlphaSet>> {
        let (value, state) = AlphaSet::save(rt, state, e.clone(), e)?;
        Ok(Obj::<ShareResult<_>>::ok(value, state))
    }
}

lean_rt::prim! {
    fn share[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymGo => (e, ctx, state) -> Obj<ShareResult<lean::AlphaShareState>> {
        run(rt, e, ctx, state)
    }
}

lean_rt::prim! {
    fn share_incremental[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymShareCommonAlphaIncGo => (e, ctx, state) -> Obj<ShareResult<AlphaSet>> {
        run(rt, e, ctx, state)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(alpha_hash::<C>());
    rt.over_sig(map_get::<C>());
    rt.over_sig(map_insert::<C>());
    rt.over_sig(save::<C>());
    rt.over_sig(share::<C>());
    rt.over_sig(share_incremental::<C>());
    rt.over_sig(save_incremental::<C>());
    rt.over_sig(save_incremental_full::<C>());
    rt.over_sig(set_insert::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::lean_meta::{fun, metam::testing::empty_map};
    use lean_rt::views::{PhmEntryView, PhmNodeView};

    fn same_nodes(a: Ref<AlphaSet>, b: Ref<AlphaSet>) {
        match (a.view(), b.view()) {
            (PhmNodeView::Entries(a), PhmNodeView::Entries(b)) => {
                assert_eq!(a.es().len(), b.es().len());
                for (a, b) in a.es().iter().zip(b.es().iter()) {
                    match (a.view(), b.view()) {
                        (PhmEntryView::Null, PhmEntryView::Null) => {}
                        (PhmEntryView::Ref(a), PhmEntryView::Ref(b)) => same_nodes(a.node(), b.node()),
                        (PhmEntryView::Entry(a), PhmEntryView::Entry(b)) => {
                            assert!(a.key().same(b.key()) && a.val().same(b.val()));
                        }
                        _ => panic!("different hash map entries"),
                    }
                }
            }
            (PhmNodeView::Collision(a), PhmNodeView::Collision(b)) => {
                assert_eq!(a.ks().len(), b.ks().len());
                assert_eq!(a.vs().len(), b.vs().len());
                assert!(a.ks().iter().zip(b.ks().iter()).all(|(a, b)| a.same(b)));
                assert!(a.vs().iter().zip(b.vs().iter()).all(|(a, b)| a.same(b)));
            }
            _ => panic!("different hash map nodes"),
        }
    }

    fn same_pointer_maps(a: Ref<PointerMap<Any>>, b: Ref<PointerMap<Any>>) {
        assert!(a.size().eq(b.size()));
        assert_eq!(a.buckets().len(), b.buckets().len());
        for (mut a, mut b) in a.buckets().iter().zip(b.buckets().iter()) {
            loop {
                match (a.view(), b.view()) {
                    (AssocListView::Nil, AssocListView::Nil) => break,
                    (AssocListView::Cons(x), AssocListView::Cons(y)) => {
                        assert!(x.key().same(y.key()) && x.value().same(y.value()));
                        (a, b) = (x.tail(), y.tail());
                    }
                    _ => panic!("different pointer map buckets"),
                }
            }
        }
    }

    fn same_states<C: Core, S: ShareState>(rt: &mut Rt<H<C>>, x: Obj<ShareResult<S>>, y: Obj<ShareResult<S>>) -> [Obj<S>; 2] {
        let states = match (x.borrow().view(), y.borrow().view()) {
            (StateResultView::Ok(x), StateResultView::Ok(y)) => {
                assert!(eq(rt, x.field0(), y.field0(), true).unwrap());
                [x.field1().to_owned(), y.field1().to_owned()]
            }
            (StateResultView::Error(x), StateResultView::Error(y)) => [x.field1().to_owned(), y.field1().to_owned()],
            _ => panic!("different alpha-sharing results"),
        };
        let (mut a, mut b) = (Vec::new(), Vec::new());
        super::super::super::phm::phm_all(S::set(states[0].borrow()), &mut a);
        super::super::super::phm::phm_all(S::set(states[1].borrow()), &mut b);
        assert_eq!(a.len(), b.len());
        for (e, _) in a {
            assert!(b.iter().any(|&(r, _)| eq(rt, e, r, true).unwrap()));
        }
        states
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn alpha_sharing_preserves_lean_state_and_partial_failures() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let name = Obj::<lean::Name>::of_str("x");
            let sort = constructors::mk_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap();
            let constant = constructors::mk_const(rt, name.clone(), Obj::list_of(std::iter::empty())).unwrap();
            let mut pool = vec![mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 1).unwrap(), sort.clone(), constant];
            // Different metadata on the same body exercises alpha hash collisions.
            for i in 0..8 {
                let data = Obj::<lean::DataValue>::of_nat(Obj::small(i));
                let metadata = Obj::<lean::KVMap>::cons(Obj::pair(name.clone(), data), Obj::list_of(std::iter::empty()));
                pool.push(mk_mdata(rt, metadata, sort.clone()).unwrap());
            }
            for _ in 0..2 {
                for e in pool.clone() {
                    let terms = [
                        mk_app(rt, e.clone(), e.clone()).unwrap(),
                        mk_binding(rt, LAM, name.clone(), sort.clone(), e.clone(), 0).unwrap(),
                        mk_binding(rt, FORALL, name.clone(), sort.clone(), e.clone(), 0).unwrap(),
                        mk_let(rt, name.clone(), sort.clone(), sort.clone(), e.clone(), false).unwrap(),
                        mk_mdata(rt, Obj::list_of(std::iter::empty()), e.clone()).unwrap(),
                        mk_proj(rt, name.clone(), Obj::small(0), e).unwrap(),
                    ];
                    pool.extend(terms);
                }
            }
            let f: Fun<(Obj<PointerMap<Any>>, Obj<lean::Expr>, Obj), Obj<PointerMap<Any>>> = {
                let id = fun(rt, INSERT);
                rt.typed_fn(id)
            };
            let mut maps = [pointer_empty(), pointer_empty()];
            let mut versions = Vec::new();
            for (i, key) in pool.iter().chain(pool.iter().rev()).enumerate() {
                let [base, cand] = maps;
                let expected = rt.call_fn_ir(f, (base, key.clone(), Obj::scalar(i))).unwrap();
                let actual = pointer_insert(cand, key.clone(), Obj::scalar(i));
                same_pointer_maps(expected.borrow(), actual.borrow());
                assert_eq!(pointer_find(actual.borrow(), key.borrow()).map(Ref::unbox), Some(i));
                maps = [expected, actual];
                if i % 17 == 0 { versions.push(maps.clone()); }
            }
            for [a, b] in versions { same_pointer_maps(a.borrow(), b.borrow()); }

            let f: Fun<(Obj<AlphaSet>, Obj<lean::Expr>, Obj), Obj<AlphaSet>> = {
                let id = fun(rt, SET_INSERT);
                rt.typed_fn(id)
            };
            let mut maps = [empty_map(), empty_map()];
            let mut versions = Vec::new();
            for (i, key) in pool.iter().chain(pool.iter().rev()).enumerate() {
                let [base, cand] = maps;
                let expected = rt.call_fn_ir(f, (base, key.clone(), Obj::scalar(i))).unwrap();
                let actual = alpha_insert(rt, cand, key.clone(), Obj::scalar(i)).unwrap();
                same_nodes(expected.borrow(), actual.borrow());
                maps = [expected, actual];
                if i % 17 == 0 { versions.push(maps.clone()); }
            }
            for [a, b] in versions { same_nodes(a.borrow(), b.borrow()); }

            let (hash, share, incremental) = {
                let f = &fns(rt).sharing;
                (f.hash, f.share, f.incremental)
            };
            for reject_proj in [false, true] {
                let ctx = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, reject_proj);
                let make_state = || Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                let mut shared = [make_state(), make_state()];
                let mut inc = [empty_map(), empty_map()];
                for e in pool.iter().chain(pool.iter().rev()) {
                    let expected_hash = rt.call_fn_ir(hash, (e.borrow(),)).unwrap();
                    assert_eq!(rt.call_fn(hash, (e.borrow(),)).unwrap(), expected_hash);

                    let [base, cand] = shared;
                    let expected = super::super::testing::lean(rt, share, &[], (e.clone(), ctx.borrow(), base)).unwrap();
                    let actual = rt.call_fn(share, (e.clone(), ctx.borrow(), cand)).unwrap();
                    shared = same_states(rt, expected, actual);

                    let [base, cand] = inc;
                    let expected = super::super::testing::lean(rt, incremental, &[], (e.clone(), ctx.borrow(), base)).unwrap();
                    let actual = rt.call_fn(incremental, (e.clone(), ctx.borrow(), cand)).unwrap();
                    inc = same_states(rt, expected, actual);
                }
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
