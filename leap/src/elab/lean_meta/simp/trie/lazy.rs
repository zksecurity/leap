//! Lazy subtrees of a simp theorem or instance trie's root. An import fold alters the root map at each entry's first
//! key as Lean's `insertKeyValue` does, but the value it stores for the key is a persistent external object
//! ([`LazyTrie`], kind `K_LAZY_TRIE` for simp theorems or `K_LAZY_INST_TRIE` for instances) standing in for that key's
//! subtree: the subtree it continues and the entries to insert into it, in fold order. The subtree is built, by the
//! same insertion, when something reads the object's fields through the host's projection protocol. A module whose Lean
//! code never looks under a key never builds it.
//!
//! A fold appends to the objects it made itself until its state is kept (a checkpoint or the fold's end, [`seal`]);
//! after that, an object stands for a fixed prefix of its entries, and a later fold that adds under the key makes a new
//! object continuing the list. So does an insertion outside a fold under a key whose subtree is not built yet (a
//! module's own theorems/instances, attributes Lean code adds), its object sealed at once; under a built one it inserts
//! into the built subtree. Everything an object refers to is persistent, so reference counts, `reset` and the object
//! walkers never reach into it, and its subtree, once built, lives as long as the process.
use super::{create, insert, InstanceEntry, SimpTheorem, Value};
use super::super::H;
use crate::core::Core;
use lean_rt::containers::{External, ExternalKind, StandIn};
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::Array;
use lean_rt::views::{self as lean, DiscrKey, DiscrTrie};
use smallvec::SmallVec;
use std::cell::{Cell, RefCell};
use std::ops::Range;
use std::rc::Rc;

/// External objects standing for a lazy subtree of a simp theorem trie's root.
pub(in crate::elab::lean_meta) const K_LAZY_TRIE: usize = 19;
/// External objects standing for a lazy subtree of an instance trie's root.
pub(in crate::elab::lean_meta) const K_LAZY_INST_TRIE: usize = 21;

pub(super) trait LazyValue: Value + Sized {
    const KIND: usize;
    fn push_open(tries: &mut LazyTries, o: Ref<'static, External<LazyTrie<Self>>>);
}

impl LazyValue for SimpTheorem {
    const KIND: usize = K_LAZY_TRIE;
    fn push_open(tries: &mut LazyTries, o: Ref<'static, External<LazyTrie<Self>>>) {
        tries.open_simp.push(o);
    }
}

impl LazyValue for InstanceEntry {
    const KIND: usize = K_LAZY_INST_TRIE;
    fn push_open(tries: &mut LazyTries, o: Ref<'static, External<LazyTrie<Self>>>) {
        tries.open_inst.push(o);
    }
}

type SimpTrie = DiscrTrie<lean::MetaSimpTheorem>;
type Entry<T> = (Ref<'static, Array<DiscrKey>>, Ref<'static, T>);
type Lazy<'a, V> = Ref<'a, External<LazyTrie<V>>>;

/// Entries to insert under one root key, in fold order, shared by the objects standing for its prefixes; with the
/// subtrees built so far, by the number of entries they hold.
struct Pending<T> {
    prefix: Option<(Rc<RefCell<Pending<T>>>, usize)>,
    tail: Vec<Entry<T>>,
    built: Vec<(usize, Ref<'static, DiscrTrie<T>>)>,
}

impl<T> Pending<T> {
    fn prefix_len(&self) -> usize {
        self.prefix.as_ref().map_or(0, |(_, len)| *len)
    }

    /// Append in place at the tip. A shorter version branches at its own length, sharing
    /// the first `len` entries even if the original list grows again.
    fn append(list: &mut Rc<RefCell<Self>>, len: usize, entry: Entry<T>) {
        let mut p = list.borrow_mut();
        if p.prefix_len() + p.tail.len() == len {
            p.tail.push(entry);
            return;
        }
        let built = p.built.iter().filter(|(n, _)| *n <= len).copied().collect();
        drop(p);
        *list = Rc::new(RefCell::new(Self { prefix: Some((list.clone(), len)), tail: vec![entry], built }));
    }

    /// Snapshot just the contributing ranges, newest first. Entries never change once
    /// appended. Borrow a tail only to read a pair, so the fold can reenter the runtime.
    fn entries(list: Rc<RefCell<Self>>, range: Range<usize>) -> impl Iterator<Item = Entry<T>> {
        let mut parts = SmallVec::<[(Rc<RefCell<Self>>, Range<usize>); 3]>::new();
        let mut end = range.end;
        let mut current = list;
        while end > range.start {
            let p = current.borrow();
            let offset = p.prefix_len();
            if end > offset {
                parts.push((current.clone(), range.start.saturating_sub(offset)..end - offset));
                end = offset;
            }
            if end <= range.start { break; }
            let prev = p.prefix.as_ref().expect("pending prefix").0.clone();
            drop(p);
            current = prev;
        }
        parts.into_iter().rev().flat_map(|(part, indices)| indices.map(move |i| part.borrow().tail[i]))
    }
}

/// A lazy subtree: the first `len` entries of `pending` inserted into `base`.
pub(super) struct LazyTrie<V: LazyValue> {
    base: Option<Ref<'static, DiscrTrie<V::Lean>>>,
    pending: RefCell<Rc<RefCell<Pending<V::Lean>>>>,
    len: Cell<usize>,
    /// Whether the running fold may still append to this object.
    open: Cell<bool>,
    built: Cell<Option<Ref<'static, DiscrTrie<V::Lean>>>>,
    /// Check mode only: the subtree as the eager fold builds it.
    eager: Cell<Option<Ref<'static, DiscrTrie<V::Lean>>>>,
}

impl<V: LazyValue> ExternalKind for LazyTrie<V> {
    const KIND: usize = V::KIND;
}

impl<V: LazyValue> StandIn for LazyTrie<V> {
    type For = DiscrTrie<V::Lean>;
}

/// The state of the import fold that makes lazy subtrees, and their counts.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct LazyTries {
    open_simp: Vec<Lazy<'static, SimpTheorem>>,
    open_inst: Vec<Lazy<'static, InstanceEntry>>,
    /// Whether the call running is an import fold's `addEntry`, whose root alterations defer.
    pub(in crate::elab::lean_meta) folding: bool,
    made: usize,
    forced: usize,
    /// Check mode (`LEAP_SIMP_VIEW=check`): each object also keeps the eager subtree, and is built and compared with
    /// it once its entries are fixed.
    check: Option<bool>,
}

impl LazyTries {
    /// Lazy subtrees made and built.
    pub(in crate::elab::lean_meta) fn counts(&self) -> (usize, usize) { (self.made, self.forced) }

    fn make<V: LazyValue>(&mut self, lazy: LazyTrie<V>) -> Lazy<'static, V> {
        let open = lazy.open.get();
        let o = Obj::<External<LazyTrie<V>>>::new_persistent(lazy);
        if open { V::push_open(self, o); }
        self.made += 1;
        o
    }
}

#[inline(always)]
fn persist_ref<T>(r: Ref<T>) -> Ref<'static, T> {
    if r.is_persistent() {
        r.lasting()
    } else {
        r.to_owned().persist()
    }
}

/// Fast path during an import fold: if `child` is already an open lazy subtree (not in check mode), append
/// `(keys, value)` directly in place without touching the enclosing HAMT node.
#[inline]
pub(super) fn try_append_open<V: LazyValue>(
    child: Ref<DiscrTrie<V::Lean>>,
    keys: Ref<Array<DiscrKey>>,
    value: Ref<V::Lean>,
) -> bool {
    let Some(l) = child.external::<LazyTrie<V>>() else { return false };
    let t = l.get();
    if !t.open.get() { return false; }
    t.append((persist_ref(keys), persist_ref(value)));
    true
}

/// Whether inserting under a root value defers: always in an import fold, else into a lazy subtree not built yet.
pub(super) fn defers<V: LazyValue>(lazy: &LazyTries, child: Option<Ref<DiscrTrie<V::Lean>>>) -> bool {
    lazy.folding || child.and_then(|c| c.external::<LazyTrie<V>>()).is_some_and(|l| l.get().built.get().is_none())
}

/// The root value under the entry's first key after a deferred insertion of it ([`defers`]) into `child`, the value
/// there before (none when the key is new): a lazy subtree with the entry appended, open to further appends only in
/// an import fold.
pub(super) fn defer<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, child: Option<Obj<DiscrTrie<V::Lean>>>, keys: Ref<Array<DiscrKey>>, value: Ref<V::Lean>) -> R<Obj<DiscrTrie<V::Lean>>> {
    let check = checking(rt);
    let lazy_child = child.as_ref().and_then(|c| c.borrow().external::<LazyTrie<V>>());
    let eager = if check {
        let before = match lazy_child {
            Some(l) => l.get().eager.get(),
            None => child.as_ref().map(|c| c.clone().persist()),
        };
        let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
        let built = match before {
            Some(b) => insert::<C, V>(rt, keys, value, 1, b.to_owned()),
            None => Ok(create::<C, V>(rt, keys, value, 1)),
        };
        rt.host.exts.lazy_tries.folding = folding;
        Some(built?.persist())
    } else { None };
    let entry = (persist_ref(keys), persist_ref(value));
    let open = rt.host.exts.lazy_tries.folding;
    let next = match lazy_child {
        Some(l) => {
            let t = l.get();
            let len = t.len.get();
            if t.open.get() && open {
                t.append(entry);
                t.eager.set(eager);
                None
            } else {
                let mut pending = t.pending.borrow().clone();
                Pending::append(&mut pending, len, entry);
                Some(LazyTrie { base: t.base, pending: RefCell::new(pending), len: Cell::new(len + 1), open: Cell::new(open), built: Cell::new(None), eager: Cell::new(eager) })
            }
        }
        None => {
            let pending = Rc::new(RefCell::new(Pending { prefix: None, tail: vec![entry], built: Vec::new() }));
            let base = child.as_ref().map(|c| c.clone().persist());
            Some(LazyTrie { base, pending: RefCell::new(pending), len: Cell::new(1), open: Cell::new(open), built: Cell::new(None), eager: Cell::new(eager) })
        }
    };
    let Some(next) = next else {
        return Ok(child.expect("the lazy subtree appended to"));
    };
    let made = rt.host.exts.lazy_tries.make(next);
    if !open && check {
        compare::<C, V>(rt, made)?;
    }
    Ok(made.stand_in().to_owned())
}

/// Fast-path append into an already-open `LazyTrie` during an import fold (`!checking`),
/// avoiding any `PersistentHashMap` / `PhmNode` / `PhmEntry` mutation along the root path.
pub(super) fn append_open<V: LazyValue>(l: Lazy<'_, V>, keys: Ref<Array<DiscrKey>>, value: Ref<V::Lean>) {
    let t = l.get();
    debug_assert!(t.open.get());
    t.append((keys.to_owned().persist(), value.to_owned().persist()));
}

#[inline]
pub(super) fn is_open<V: LazyValue>(child: Ref<DiscrTrie<V::Lean>>) -> Option<Lazy<'_, V>> {
    let l = child.external::<LazyTrie<V>>()?;
    l.get().open.get().then_some(l)
}

pub(super) fn checking<C: Core>(rt: &mut Rt<H<C>>) -> bool {
    *rt.host.exts.lazy_tries.check.get_or_insert_with(|| std::env::var("LEAP_SIMP_VIEW").is_ok_and(|v| v == "check"))
}

impl<V: LazyValue> LazyTrie<V> {
    #[inline]
    fn append(&self, entry: Entry<V::Lean>) {
        let len = self.len.get();
        Pending::append(&mut self.pending.borrow_mut(), len, entry);
        self.len.set(len + 1);
    }
}

/// The fold's state is kept: the objects it made stand for what they hold now.
pub(in crate::elab::lean_meta) fn seal<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    let sealed_simp: Vec<Lazy<'static, SimpTheorem>> = rt.host.exts.lazy_tries.open_simp.drain(..).collect();
    let sealed_inst: Vec<Lazy<'static, InstanceEntry>> = rt.host.exts.lazy_tries.open_inst.drain(..).collect();
    for l in &sealed_simp { l.get().open.set(false); }
    for l in &sealed_inst { l.get().open.set(false); }
    if checking(rt) {
        for l in sealed_simp { compare::<C, SimpTheorem>(rt, l)?; }
        for l in sealed_inst { compare::<C, InstanceEntry>(rt, l)?; }
    }
    Ok(())
}

/// Check mode: build `l`'s entries beside it and compare the subtree with the eager one.
fn compare<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, l: Lazy<'static, V>) -> R<()> {
    let t = l.get();
    let (len, eager) = (t.len.get(), t.eager.get().expect("check mode's eager subtree"));
    // A fresh object for the same entries, which the check builds without building `l`.
    let probe = LazyTrie::<V> { base: t.base, pending: RefCell::new(t.pending.borrow().clone()), len: Cell::new(len), open: Cell::new(false), built: Cell::new(None), eager: Cell::new(None) };
    let probe = rt.host.exts.lazy_tries.make(probe);
    let built = force::<C, V>(rt, probe)?;
    if let Some(diff) = differ(built, eager) {
        return lean_rt::interp::trap(format!("a lazy trie subtree of {len} entries differs from the eager fold: {diff}"));
    }
    Ok(())
}

/// Where two trie subtrees differ: constructor, values by identity and in order, children by key and in order.
fn differ<T>(a: Ref<DiscrTrie<T>>, b: Ref<DiscrTrie<T>>) -> Option<String> {
    match (a.try_concrete().expect("a concrete trie node"), b.try_concrete().expect("a concrete trie node")) {
        (lean_rt::containers::ConcreteDiscrTrie::Chain { key: ka, child: ca }, lean_rt::containers::ConcreteDiscrTrie::Chain { key: kb, child: cb }) => {
            if !super::map::same_key(ka, kb) { return Some("chain key".into()); }
            differ(ca, cb).map(|d| format!("chain: {d}"))
        }
        (lean_rt::containers::ConcreteDiscrTrie::Node { vs: va, children: ca }, lean_rt::containers::ConcreteDiscrTrie::Node { vs: vb, children: cb }) => {
            if va.len() != vb.len() || va.iter().zip(vb.iter()).any(|(x, y)| !x.same(y)) {
                return Some(format!("values {} against {}", va.len(), vb.len()));
            }
            if ca.len() != cb.len() { return Some(format!("children {} against {}", ca.len(), cb.len())); }
            for (j, (x, y)) in ca.iter().zip(cb.iter()).enumerate() {
                if !super::map::same_key(x.fst(), y.fst()) { return Some(format!("child {j}'s key")); }
                if let Some(d) = differ(x.snd(), y.snd()) { return Some(format!("child {j}: {d}")); }
            }
            None
        }
        _ => Some("chain against node".into()),
    }
}

/// The subtree lazy subtree `l` stands for, built on first use: the entries folded by Lean's `insertAux` onto the
/// longest prefix of them built before, else onto its base. Building is import work.
fn force<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, l: Lazy<'_, V>) -> R<Ref<'static, DiscrTrie<V::Lean>>> {
    let t = l.get();
    if let Some(b) = t.built.get() { return Ok(b); }
    let (len, pending) = (t.len.get(), t.pending.borrow().clone());
    let (from, start) = match pending.borrow().built.iter().filter(|(n, _)| *n <= len).max_by_key(|(n, _)| *n) {
        Some(&(n, b)) => (n, Some(b)),
        None => (0, t.base),
    };
    let entries = Pending::entries(pending.clone(), from..len);
    let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
    let built = super::super::super::env::import_work(rt, |rt| -> R<Obj<DiscrTrie<V::Lean>>> {
        let mut node = start.map(|b| b.to_owned());
        for (keys, value) in entries {
            node = Some(match node {
                None => create::<C, V>(rt, keys, value, 1),
                Some(n) => insert::<C, V>(rt, keys, value, 1, n)?,
            });
        }
        Ok(node.expect("a lazy subtree's entry"))
    });
    rt.host.exts.lazy_tries.folding = folding;
    let built = built?.persist();
    pending.borrow_mut().built.push((len, built));
    t.built.set(Some(built));
    rt.host.exts.lazy_tries.forced += 1;
    Ok(built)
}

/// A theorem trie's root value as Leap's typed readers take it: the subtree a lazy one stands for, built.
pub(in crate::elab::lean_meta) fn resolved<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, SimpTrie>) -> R<Ref<'a, SimpTrie>> {
    match t.external::<LazyTrie<SimpTheorem>>() {
        Some(l) => Ok(force::<C, SimpTheorem>(rt, l)?),
        None => Ok(t),
    }
}

/// An instance trie's root value as Leap's typed readers take it: the subtree a lazy one stands for, built.
pub(in crate::elab::lean_meta) fn resolved_instance<'a, C: Core>(
    rt: &mut Rt<H<C>>,
    t: Ref<'a, DiscrTrie<lean::MetaInstanceEntry>>,
) -> R<Ref<'a, DiscrTrie<lean::MetaInstanceEntry>>> {
    match t.external::<LazyTrie<InstanceEntry>>() {
        Some(l) => Ok(force::<C, InstanceEntry>(rt, l)?),
        None => Ok(t),
    }
}

/// [`resolved`] for a root value read with its values as any values (`getMatchCore`'s override).
pub(in crate::elab::lean_meta) fn resolved_any<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, DiscrTrie<Any>>) -> R<Ref<'a, DiscrTrie<Any>>> {
    if let Some(l) = t.external::<LazyTrie<SimpTheorem>>() {
        return Ok(force::<C, SimpTheorem>(rt, l)?.erase_values());
    }
    if let Some(l) = t.external::<LazyTrie<InstanceEntry>>() {
        return Ok(force::<C, InstanceEntry>(rt, l)?.erase_values());
    }
    Ok(t)
}

/// [`resolved`] for an owned root value.
pub(super) fn resolved_owned<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, t: Obj<DiscrTrie<V::Lean>>) -> R<Obj<DiscrTrie<V::Lean>>> {
    match t.borrow().external::<LazyTrie<V>>() {
        Some(l) => force::<C, V>(rt, l).map(|b| b.to_owned()),
        None => Ok(t),
    }
}

/// The plain value of a lazy subtree, for a compacted region: the subtree built. None for another object.
pub(in crate::elab::lean_meta) fn value<C: Core>(rt: &mut Rt<H<C>>, o: Ref) -> R<Option<Obj>> {
    if let Some(l) = o.external::<LazyTrie<SimpTheorem>>() {
        return Ok(Some(force::<C, SimpTheorem>(rt, l)?.to_owned().erase()));
    }
    if let Some(l) = o.external::<LazyTrie<InstanceEntry>>() {
        return Ok(Some(force::<C, InstanceEntry>(rt, l)?.to_owned().erase()));
    }
    Ok(None)
}

/// Constructor tag of the `DiscrTree.Trie` lazy subtree `o` stands for (0 = `chain`, 1 = `node`).
pub(in crate::elab::lean_meta) fn tag<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_>) -> R<usize> {
    if let Some(l) = o.external::<LazyTrie<SimpTheorem>>() {
        return Ok(force::<C, SimpTheorem>(rt, l)?.tag() as usize);
    }
    let built = force::<C, InstanceEntry>(rt, o.external::<LazyTrie<InstanceEntry>>().expect("a lazy subtree"))?;
    Ok(built.tag() as usize)
}

/// Field `i` of the `DiscrTree.Trie` lazy subtree `o` stands for, borrowed from it.
pub(in crate::elab::lean_meta) fn field<'a, C: Core>(rt: &mut Rt<H<C>>, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
    fn field_of<'a, T>(built: Ref<'a, DiscrTrie<T>>, i: usize) -> R<Ref<'a>> {
        match (built.try_concrete().expect("a forced trie node"), i) {
            (lean_rt::containers::ConcreteDiscrTrie::Chain { key, .. }, 0) => Ok(key.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Chain { child, .. }, 1) => Ok(child.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Node { vs, .. }, 0) => Ok(vs.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Node { children, .. }, 1) => Ok(children.erase()),
            _ => lean_rt::interp::trap(format!("Trie field {i}")),
        }
    }
    if let Some(l) = o.external::<LazyTrie<SimpTheorem>>() {
        return field_of(force::<C, SimpTheorem>(rt, l)?, i);
    }
    let built = force::<C, InstanceEntry>(rt, o.external::<LazyTrie<InstanceEntry>>().expect("a lazy subtree"))?;
    field_of(built, i)
}

/// A lazy subtree that continues another root value under the same key: its base, its entries, and how many of them
/// the other stands for (with the same base).
struct Continuation<V: LazyValue> {
    base: Option<Ref<'static, DiscrTrie<V::Lean>>>,
    pending: Rc<RefCell<Pending<V::Lean>>>,
    old_len: usize,
    len: usize,
}

/// How lazy subtree `new` continues `old`: `old` a lazy subtree of a prefix of its entries over its base, its base
/// itself, or absent when `new` has no base. None when it does not.
fn continuation<V: LazyValue>(old: Option<Ref<DiscrTrie<V::Lean>>>, new: Ref<DiscrTrie<V::Lean>>) -> Option<Continuation<V>> {
    let n = new.external::<LazyTrie<V>>()?.get();
    let pending = n.pending.borrow().clone();
    let new_len = n.len.get();
    let same_base = |b: Option<Ref<'static, DiscrTrie<V::Lean>>>| match (b, n.base) {
        (None, None) => true,
        (Some(a), Some(b)) => a.same(b),
        _ => false,
    };
    let old_len = match old {
        None => {
            if n.base.is_some() { return None; }
            0
        }
        Some(old) => match old.external::<LazyTrie<V>>() {
            Some(o) => {
                let o = o.get();
                let len = o.len.get();
                if !same_base(o.base) || len > new_len { return None; }
                let op = o.pending.borrow().clone();
                if !Rc::ptr_eq(&op, &pending) {
                    let shared = pending.borrow().prefix.as_ref().is_some_and(|(prev, n)| *n >= len && Rc::ptr_eq(prev, &op));
                    if !shared && !Pending::entries(op, 0..len).zip(Pending::entries(pending.clone(), 0..len))
                        .all(|(a, b)| a.0.same(b.0) && a.1.same(b.1))
                    {
                        return None;
                    }
                }
                len
            }
            None if n.base.is_some_and(|b| b.same(old)) => 0,
            None => return None,
        },
    };
    Some(Continuation { base: n.base, pending, old_len, len: new_len })
}

/// A theorem's key path below the root key.
fn path(keys: Ref<'static, Array<DiscrKey>>) -> Vec<Ref<'static, DiscrKey>> {
    keys.iter().skip(1).collect()
}

fn same_path(a: &[Ref<DiscrKey>], b: &[Ref<DiscrKey>]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| super::map::same_key(*x, *y))
}

/// The trie's order of nodes: by `Key.lt` at the first differing key, a node before the nodes below it.
fn path_order(a: &[Ref<DiscrKey>], b: &[Ref<DiscrKey>]) -> std::cmp::Ordering {
    for (x, y) in a.iter().zip(b) {
        if super::key_lt_typed(*x, *y) { return std::cmp::Ordering::Less; }
        if super::key_lt_typed(*y, *x) { return std::cmp::Ordering::Greater; }
    }
    a.len().cmp(&b.len())
}

/// The node at `path` below `t`, if it has one.
fn descend<T: 'static>(mut t: Ref<'static, DiscrTrie<T>>, path: &[Ref<DiscrKey>]) -> Option<Ref<'static, DiscrTrie<T>>> {
    for k in path {
        t = match t.try_concrete()? {
            lean_rt::containers::ConcreteDiscrTrie::Chain { key, child } => {
                if super::map::same_key(key, *k) { child } else { return None; }
            }
            lean_rt::containers::ConcreteDiscrTrie::Node { children, .. } => {
                children.iter().find(|c| super::map::same_key(c.fst(), *k))?.snd()
            }
        };
    }
    Some(t)
}

/// The values of the node at `path` of the subtree `entries` make over `base`, as insertion leaves them: each entry
/// whose keys below the root are `path` replaces the first equal value or is appended.
fn node_values<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, base: Option<Ref<'static, DiscrTrie<V::Lean>>>, entries: impl Iterator<Item = Entry<V::Lean>>, at: &[Ref<DiscrKey>]) -> R<Vec<Ref<'static, V::Lean>>> {
    let mut vs: Vec<Ref<'static, V::Lean>> = base.and_then(|b| descend(b, at)).and_then(|n| n.try_concrete()).map(|n| match n {
        lean_rt::containers::ConcreteDiscrTrie::Node { vs, .. } => vs.iter().collect(),
        lean_rt::containers::ConcreteDiscrTrie::Chain { .. } => Vec::new(),
    }).unwrap_or_default();
    for (keys, value) in entries {
        if keys.len().saturating_sub(1) != at.len()
            || !keys.iter().skip(1).zip(at).all(|(a, b)| super::map::same_key(a, *b))
        {
            continue;
        }
        let mut found = None;
        for (j, &old) in vs.iter().enumerate() {
            if <V as super::Value>::eq(rt, value, old)? { found = Some(j); break; }
        }
        match found { Some(j) => vs[j] = value, None => vs.push(value) }
    }
    Ok(vs)
}

/// The changed leaf paths (below the root key) and their new entries when `new` is a lazy instance subtree continuing
/// `old`, without forcing either subtree. None when `new` does not continue `old`.
pub(in crate::elab::lean_meta) fn instance_leaf_changes_lazy<C: Core>(
    rt: &mut Rt<H<C>>,
    old: Option<Ref<DiscrTrie<lean::MetaInstanceEntry>>>,
    new: Ref<DiscrTrie<lean::MetaInstanceEntry>>,
) -> R<Option<Vec<(Vec<Ref<'static, DiscrKey>>, Vec<Ref<'static, lean::MetaInstanceEntry>>)>>> {
    let Some(c) = continuation::<InstanceEntry>(old, new) else { return Ok(None) };
    let mut paths: Vec<Vec<Ref<'static, DiscrKey>>> = Vec::new();
    for (keys, _) in Pending::entries(c.pending.clone(), c.old_len..c.len) {
        let p = path(keys);
        if !paths.iter().any(|q| same_path(q, &p)) { paths.push(p); }
    }
    paths.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        let after = node_values::<C, InstanceEntry>(rt, c.base, Pending::entries(c.pending.clone(), 0..c.len), &p)?;
        out.push((p, after));
    }
    Ok(Some(out))
}

/// The theorems the root value `new` has that `old` lacks (by identity), in the tree's order, when `new` is a lazy
/// subtree continuing `old` ([`continuation`]): only the nodes at the added entries' key paths differ, and their values
/// follow from the entries with those paths, so neither subtree is built. None when `new` does not continue `old`.
pub(in crate::elab::lean_meta) fn added_by<C: Core>(rt: &mut Rt<H<C>>, old: Option<Ref<SimpTrie>>, new: Ref<SimpTrie>) -> R<Option<Vec<Ref<'static, lean::MetaSimpTheorem>>>> {
    let Some(c) = continuation::<SimpTheorem>(old, new) else { return Ok(None) };
    let mut paths: Vec<Vec<Ref<'static, DiscrKey>>> = Vec::new();
    for (keys, _) in Pending::entries(c.pending.clone(), c.old_len..c.len) {
        let p = path(keys);
        if !paths.iter().any(|q| same_path(q, &p)) { paths.push(p); }
    }
    paths.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::new();
    for p in &paths {
        let before = node_values::<C, SimpTheorem>(rt, c.base, Pending::entries(c.pending.clone(), 0..c.old_len), p)?;
        let after = node_values::<C, SimpTheorem>(rt, c.base, Pending::entries(c.pending.clone(), 0..c.len), p)?;
        out.extend(after.into_iter().filter(|v| !before.iter().any(|w| w.same(*v))));
    }
    Ok(Some(out))
}

/// Whether check mode is on ([`LazyTries`]).
pub(in crate::elab::lean_meta) fn check_mode<C: Core>(rt: &mut Rt<H<C>>) -> bool { checking(rt) }

/// The theorems of the nodes `new` does not share with `old` whose origins `names` lacks, in the tree's order, as
/// `Leap.simpTrieAdded` finds them, when `new` is a lazy subtree continuing `old` ([`continuation`]): the nodes at the
/// added entries' key paths and every node above them, whose values follow from the entries with those paths. None
/// when `new` does not continue `old`.
fn origins_added<C: Core>(rt: &mut Rt<H<C>>, old: Ref<SimpTrie>, new: Ref<SimpTrie>, names: Ref<lean::PersistentHashMap<lean::SimpOrigin, Any>>) -> R<Option<Vec<Ref<'static, lean::MetaSimpTheorem>>>> {
    let Some(c) = continuation::<SimpTheorem>(Some(old), new) else { return Ok(None) };
    let mut nodes: Vec<Vec<Ref<'static, DiscrKey>>> = Vec::new();
    for (keys, _) in Pending::entries(c.pending.clone(), c.old_len..c.len) {
        let p = path(keys);
        for k in 0..=p.len() {
            if !nodes.iter().any(|q| same_path(q, &p[..k])) { nodes.push(p[..k].to_vec()); }
        }
    }
    nodes.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::new();
    for p in &nodes {
        let vs = node_values::<C, SimpTheorem>(rt, c.base, Pending::entries(c.pending.clone(), 0..c.len), p)?;
        out.extend(vs.into_iter().filter(|v| !super::map::origin_in(names, v.origin())));
    }
    Ok(Some(out))
}

fn simp_trie_values_concrete<'a>(
    names: Ref<'_, lean::PersistentHashMap<lean::SimpOrigin, Any>>,
    t: Ref<'a, SimpTrie>,
    out: &mut Vec<Ref<'a, lean::MetaSimpTheorem>>,
) {
    match t.try_concrete().expect("resolved simp trie") {
        lean_rt::containers::ConcreteDiscrTrie::Chain { child, .. } => {
            simp_trie_values_concrete(names, child, out);
        }
        lean_rt::containers::ConcreteDiscrTrie::Node { vs, children } => {
            for v in vs.iter() {
                if !super::map::origin_in(names, v.origin()) {
                    out.push(v);
                }
            }
            for pair in children.iter() {
                simp_trie_values_concrete(names, pair.snd(), out);
            }
        }
    }
}

fn simp_trie_added_concrete<'a>(
    names: Ref<'_, lean::PersistentHashMap<lean::SimpOrigin, Any>>,
    old: Ref<'_, SimpTrie>,
    new: Ref<'a, SimpTrie>,
    out: &mut Vec<Ref<'a, lean::MetaSimpTheorem>>,
) {
    if old.same(new) {
        return;
    }
    enum OldChildren<'b> {
        Chain(Ref<'b, DiscrKey>, Ref<'b, SimpTrie>),
        Many(Ref<'b, Array<lean_rt::view::Prod<DiscrKey, SimpTrie>>>),
    }
    let old_cs = match old.try_concrete().expect("resolved old simp trie") {
        lean_rt::containers::ConcreteDiscrTrie::Chain { key, child } => OldChildren::Chain(key, child),
        lean_rt::containers::ConcreteDiscrTrie::Node { children, .. } => OldChildren::Many(children),
    };
    let find_old = |k: Ref<'_, DiscrKey>| -> Option<Ref<'_, SimpTrie>> {
        match old_cs {
            OldChildren::Chain(ok, oc) => super::map::same_key(ok, k).then_some(oc),
            OldChildren::Many(arr) => {
                let n = arr.len();
                if n == 0 {
                    return None;
                }
                let found = arr.bin_search(0, n - 1, |entry| super::key_cmp_typed(entry.fst(), k))?;
                Some(found.snd())
            }
        }
    };
    match new.try_concrete().expect("resolved new simp trie") {
        lean_rt::containers::ConcreteDiscrTrie::Chain { key, child } => match find_old(key) {
            Some(oc) => simp_trie_added_concrete(names, oc, child, out),
            None => simp_trie_values_concrete(names, child, out),
        },
        lean_rt::containers::ConcreteDiscrTrie::Node { vs, children } => {
            for v in vs.iter() {
                if !super::map::origin_in(names, v.origin()) {
                    out.push(v);
                }
            }
            for pair in children.iter() {
                let (k, c) = (pair.fst(), pair.snd());
                match find_old(k) {
                    Some(oc) => simp_trie_added_concrete(names, oc, c, out),
                    None => simp_trie_values_concrete(names, c, out),
                }
            }
        }
    }
}

lean_rt::prim! {
    /// `Leap.simpTrieAdded (names₀) (t₀ t) (out)`: from the lazy entries when `t` continues `t₀`, else a direct
    /// concrete trie walk in Rust without Lean allocations.
    fn simp_trie_added[C: Core](rt: H<C>) for lean_rt::overrides::LeapSimpTrieAdded => (names, old, new, out) -> Obj<Array<lean::MetaSimpTheorem>> {
        if old.borrow().same(new.borrow()) {
            return Ok(out);
        }
        let fast = origins_added(rt, old.borrow(), new.borrow(), names)?;
        let added = match fast {
            Some(added) => {
                if checking(rt) {
                    let from = out.borrow().len();
                    let slow: Obj<Array<lean::MetaSimpTheorem>> = rt.fallback_fn((names, old.clone(), new.clone(), out.clone()))?;
                    let tail: Vec<_> = slow.borrow().iter().skip(from).collect();
                    if tail.len() != added.len() || tail.iter().zip(&added).any(|(a, b)| !a.same(*b)) {
                        return lean_rt::interp::trap(format!("the lazy subtree diff found {} theorems where Leap.simpTrieAdded gives {}", added.len(), tail.len()));
                    }
                }
                added.into_iter().map(|v| v.to_owned()).collect::<Vec<_>>()
            }
            None => {
                let old_r = resolved(rt, old.borrow())?;
                let new_r = resolved(rt, new.borrow())?;
                let mut found = Vec::new();
                simp_trie_added_concrete(names, old_r, new_r, &mut found);
                found.into_iter().map(|v| v.to_owned()).collect::<Vec<_>>()
            }
        };
        Ok(added.into_iter().fold(out, |out, v| out.push(v)))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(simp_trie_added::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::view::Nat;

    fn entry(n: usize) -> Entry<Nat> {
        (Obj::<Array<DiscrKey>>::array_of(std::iter::empty()).persist(), Obj::<Nat>::small(n).persist())
    }

    #[test]
    fn branches_read_only_their_inherited_prefix_and_tail() {
        let mut root = Rc::new(RefCell::new(Pending {
            prefix: None, tail: (1..=4).map(entry).collect(), built: Vec::new(),
        }));
        let mut branch = root.clone();
        Pending::append(&mut branch, 3, entry(5));
        Pending::append(&mut branch, 4, entry(6));
        let mut nested = branch.clone();
        Pending::append(&mut nested, 4, entry(7));
        let mut shorter = nested.clone();
        Pending::append(&mut shorter, 2, entry(8));
        let mut snapshot = Pending::entries(branch.clone(), 0..5);
        assert_eq!(snapshot.next().unwrap().1.small(), Some(1));
        Pending::append(&mut root, 4, entry(9));
        Pending::append(&mut branch, 5, entry(10));
        assert_eq!(snapshot.map(|(_, n)| n.small().unwrap()).collect::<Vec<_>>(), [2, 3, 5, 6]);

        assert_eq!(branch.borrow().tail.len(), 3);
        for (version, expected) in [
            (root, vec![1, 2, 3, 4, 9]),
            (branch, vec![1, 2, 3, 5, 6, 10]),
            (nested, vec![1, 2, 3, 5, 7]),
            (shorter, vec![1, 2, 8]),
        ] {
            for start in 0..=expected.len() {
                for end in start..=expected.len() {
                    let actual: Vec<_> = Pending::entries(version.clone(), start..end).map(|(_, n)| n.small().unwrap()).collect();
                    assert_eq!(actual, expected[start..end]);
                }
            }
        }
    }
}
