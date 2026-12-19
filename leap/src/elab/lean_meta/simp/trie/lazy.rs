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
use lean_rt::obj::{Any, Obj, Persistent, Ref};
use lean_rt::view::Array;
use lean_rt::views::{self as lean, DiscrKey, DiscrTrie};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

/// External objects standing for a lazy subtree of a simp theorem trie's root.
pub(in crate::elab::lean_meta) const K_LAZY_TRIE: usize = 19;
/// External objects standing for a lazy subtree of an instance trie's root.
pub(in crate::elab::lean_meta) const K_LAZY_INST_TRIE: usize = 21;

const K_IMPORTED_TRIE: usize = 22;
const K_IMPORTED_INST_TRIE: usize = 23;

pub(in crate::elab::lean_meta) fn is_trie_kind(kind: usize) -> bool {
    matches!(kind, K_LAZY_TRIE | K_LAZY_INST_TRIE | K_IMPORTED_TRIE | K_IMPORTED_INST_TRIE)
}

pub(super) trait LazyValue: Value<Lean: lean_rt::verified::Shape> + Sized {
    const KIND: usize;
    const IMPORTED_KIND: usize;
    fn push_open(tries: &mut LazyTries, o: Ref<'static, External<LazyTrie<Self>>>);
}

impl LazyValue for SimpTheorem {
    const KIND: usize = K_LAZY_TRIE;
    const IMPORTED_KIND: usize = K_IMPORTED_TRIE;
    fn push_open(tries: &mut LazyTries, o: Ref<'static, External<LazyTrie<Self>>>) {
        tries.open_simp.push(o);
    }
}

impl LazyValue for InstanceEntry {
    const KIND: usize = K_LAZY_INST_TRIE;
    const IMPORTED_KIND: usize = K_IMPORTED_INST_TRIE;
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
    entries: Vec<Entry<T>>,
    built: Vec<(usize, Ref<'static, DiscrTrie<T>>)>,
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

/// A sealed prefix of a trie whose inputs are independent of the runtime.
/// The owned external kinds are distinct because the runtime registers
/// one finalizer per kind for both local and shared values.
struct ImportedTrie<V: LazyValue> {
    base: Option<Persistent>,
    entries: Box<[(Persistent, Persistent)]>,
    built: std::sync::OnceLock<Persistent>,
    value: std::marker::PhantomData<V>,
}

impl<V: LazyValue> ExternalKind for ImportedTrie<V> {
    const KIND: usize = V::IMPORTED_KIND;
}

impl<V: LazyValue> StandIn for ImportedTrie<V> {
    type For = DiscrTrie<V::Lean>;
}

impl<V: LazyValue> ImportedTrie<V> {
    fn tree(b: Persistent) -> Ref<'static, DiscrTrie<V::Lean>> {
        b.get().downcast().expect("a concrete imported subtree")
    }

    fn entries(&self) -> Vec<Entry<V::Lean>> {
        self.entries.iter().map(|(keys, value)| (
            keys.get().downcast().expect("an imported trie key"),
            value.get().downcast().expect("an imported trie entry"),
        )).collect()
    }

    /// An insertion can continue the imported prefix, but only the
    /// inserting runtime owns the suffix and its memoized prefixes.
    fn local(&self) -> LazyTrie<V> {
        let pending = Pending { entries: self.entries(), built: Vec::new() };
        LazyTrie {
            base: self.base.map(Self::tree),
            pending: RefCell::new(Rc::new(RefCell::new(pending))),
            len: Cell::new(self.entries.len()),
            open: Cell::new(false),
            built: Cell::new(None),
            eager: Cell::new(None),
        }
    }

    fn force<C: Core>(&self, rt: &mut Rt<H<C>>) -> R<Ref<'static, DiscrTrie<V::Lean>>> {
        if let Some(&b) = self.built.get() { return Ok(Self::tree(b)); }
        // Only immutable constructors over the verified inputs escape.
        // Do the fold outside the lock and publish only a successful result.
        let built = fold::<C, V>(rt, self.base.map(Self::tree), &self.entries())?;
        let root = self.built.get_or_init(|| {
            rt.host.exts.lazy_tries.forced += 1;
            let tree = if built.borrow().is_mt() { built.unshared() } else { built };
            Persistent::of(tree.persist().erase()).expect("a persistent imported subtree")
        });
        Ok(Self::tree(*root))
    }
}

/// A batch of sealed subtrees. Verify the base and every entry before
/// exposing any of them to another runtime. Persistence alone says
/// nothing about native handles, mutable cells or closures in the inputs.
pub(in crate::elab::lean_meta) fn share_imports(
    tries: &mut LazyTries,
    leaves: &[Ref<'_>],
    images: &lean_rt::images::Images,
    imported_functions: usize,
) -> Option<Vec<Obj>> {
    fn collect<V: LazyValue + Send + Sync>(o: Ref<'_>, inputs: &mut Vec<Obj>) -> Option<Obj> {
        let t = o.external::<LazyTrie<V>>()?.get();
        if t.open.get() { return None; }
        if let Some(tree) = t.built.get().or(t.eager.get()) {
            inputs.push(tree.erase().to_owned());
            return Some(tree.erase().to_owned());
        }
        let mut keep = |r: Ref<'static>| {
            inputs.push(r.to_owned());
            Persistent::of(r)
        };
        let base = match t.base { Some(b) => Some(keep(b.erase())?), None => None };
        let pending = t.pending.borrow();
        let pending = pending.borrow();
        let entries = pending.entries[..t.len.get()].iter()
            .map(|&(k, v)| Some((keep(k.erase())?, keep(v.erase())?)))
            .collect::<Option<Box<[_]>>>()?;
        let imported = ImportedTrie::<V> {
            base, entries, built: Default::default(), value: std::marker::PhantomData,
        };
        Some(Obj::<External<_>>::new_sync(imported).erase())
    }
    let mut inputs = Vec::new();
    let roots = leaves.iter().map(|&o| {
        if let Some(root) = tries.shared.get(&o.addr()) { return Some(root.clone()); }
        match o.external_word()?.0 {
            K_LAZY_TRIE => collect::<SimpTheorem>(o, &mut inputs),
            K_LAZY_INST_TRIE => collect::<InstanceEntry>(o, &mut inputs),
            _ => None,
        }
    }).collect::<Option<Vec<_>>>()?;
    if !inputs.is_empty() {
        lean_rt::containers::SendObjs::try_portable_with(inputs, images, |f| {
            if (f as usize) < imported_functions { Ok(()) } else { Err("local function in an imported trie") }
        }).ok()?;
        // Each local trie is persistent. Reuse its sealed payload when
        // both an extension step and the base import refer to the prefix.
        for (&o, root) in leaves.iter().zip(&roots) {
            if is_shared(root.borrow()) { tries.shared.entry(o.addr()).or_insert_with(|| root.clone()); }
        }
    }
    Some(roots)
}

/// A sealed leaf can travel in a declaration step without translating its
/// inputs. A built local tree still needs its own graph identity, even when
/// it also occurs as an ordinary value in that same step.
pub(in crate::elab::lean_meta) fn shared_prefix<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_>) -> Option<Obj> {
    let count = rt.imported_function_count();
    let host = &mut rt.host;
    let mut roots = share_imports(&mut host.exts.lazy_tries, &[o], &host.im, count)?;
    roots.pop().filter(|o| is_shared(o.borrow()))
}

pub(in crate::elab::lean_meta) fn is_shared(o: Ref<'_>) -> bool {
    o.external::<ImportedTrie<SimpTheorem>>().is_some() || o.external::<ImportedTrie<InstanceEntry>>().is_some()
}

/// The state of the import fold that makes lazy subtrees, and their counts.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct LazyTries {
    shared: rustc_hash::FxHashMap<usize, Obj>,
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
    pub(in crate::elab::lean_meta) fn forget_shared(&mut self) { self.shared = Default::default(); }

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
    let entry = (persist_ref(keys), persist_ref(value));
    let len = t.len.get();
    let mut pending_ref = t.pending.borrow_mut();
    if pending_ref.borrow().entries.len() == len {
        pending_ref.borrow_mut().entries.push(entry);
    } else {
        let next = continued(&pending_ref, len);
        next.borrow_mut().entries.push(entry);
        *pending_ref = next;
    }
    t.len.set(len + 1);
    true
}

/// Defer in an import fold, for an unbuilt local trie, or for a shared
/// prefix. Another runtime forcing the prefix cannot change how the
/// inserting runtime records its suffix.
pub(super) fn defers<V: LazyValue>(lazy: &LazyTries, child: Option<Ref<DiscrTrie<V::Lean>>>) -> bool {
    lazy.folding || child.is_some_and(|c| {
        c.external::<LazyTrie<V>>().is_some_and(|l| l.get().built.get().is_none())
            || c.external::<ImportedTrie<V>>().is_some()
    })
}

/// The root value under the entry's first key after a deferred insertion of it ([`defers`]) into `child`, the value
/// there before (none when the key is new): a lazy subtree with the entry appended, open to further appends only in
/// an import fold.
pub(super) fn defer<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, child: Option<Obj<DiscrTrie<V::Lean>>>, keys: Ref<Array<DiscrKey>>, value: Ref<V::Lean>) -> R<Obj<DiscrTrie<V::Lean>>> {
    let check = checking(rt);
    let imported = child.as_ref().and_then(|c| c.borrow().external::<ImportedTrie<V>>()).map(|l| l.get().local());
    let lazy_child = child.as_ref().and_then(|c| c.borrow().external::<LazyTrie<V>>()).map(|l| l.get()).or(imported.as_ref());
    let eager = if check {
        let before = match lazy_child {
            Some(l) => l.eager.get(),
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
        Some(t) => {
            let len = t.len.get();
            if t.open.get() && open {
                let mut pending_ref = t.pending.borrow_mut();
                if pending_ref.borrow().entries.len() == len {
                    pending_ref.borrow_mut().entries.push(entry);
                } else {
                    let next = continued(&pending_ref, len);
                    next.borrow_mut().entries.push(entry);
                    *pending_ref = next;
                }
                t.len.set(len + 1);
                t.eager.set(eager);
                None
            } else {
                let pending = continued(&t.pending.borrow(), len);
                pending.borrow_mut().entries.push(entry);
                Some(LazyTrie { base: t.base, pending: RefCell::new(pending), len: Cell::new(len + 1), open: Cell::new(open), built: Cell::new(None), eager: Cell::new(eager) })
            }
        }
        None => {
            let pending = Rc::new(RefCell::new(Pending { entries: vec![entry], built: Vec::new() }));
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
    let entry = (keys.to_owned().persist(), value.to_owned().persist());
    let len = t.len.get();
    {
        let rc = t.pending.borrow();
        let mut p = rc.borrow_mut();
        if p.entries.len() == len {
            p.entries.push(entry);
            t.len.set(len + 1);
            return;
        }
    }
    let pending = continued(&t.pending.borrow(), len);
    pending.borrow_mut().entries.push(entry);
    *t.pending.borrow_mut() = pending;
    t.len.set(len + 1);
}

#[inline]
pub(super) fn is_open<V: LazyValue>(child: Ref<DiscrTrie<V::Lean>>) -> Option<Lazy<'_, V>> {
    let l = child.external::<LazyTrie<V>>()?;
    l.get().open.get().then_some(l)
}

pub(super) fn checking<C: Core>(rt: &mut Rt<H<C>>) -> bool {
    *rt.host.exts.lazy_tries.check.get_or_insert_with(|| std::env::var("LEAP_SIMP_VIEW").is_ok_and(|v| v == "check"))
}

/// The entry list to append to for an object of `len` entries: its own when nothing else appended past it, else a
/// copy of its prefix.
fn continued<T>(pending: &Rc<RefCell<Pending<T>>>, len: usize) -> Rc<RefCell<Pending<T>>> {
    if pending.borrow().entries.len() == len { return pending.clone(); }
    let p = pending.borrow();
    let entries = p.entries[..len].to_vec();
    let built = p.built.iter().filter(|(n, _)| *n <= len).copied().collect();
    Rc::new(RefCell::new(Pending { entries, built }))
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
    let entries: Vec<Entry<V::Lean>> = pending.borrow().entries[from..len].to_vec();
    let built = fold::<C, V>(rt, start, &entries)?.persist();
    pending.borrow_mut().built.push((len, built));
    t.built.set(Some(built));
    rt.host.exts.lazy_tries.forced += 1;
    Ok(built)
}

fn fold<C: Core, V: LazyValue>(
    rt: &mut Rt<H<C>>, start: Option<Ref<DiscrTrie<V::Lean>>>, entries: &[Entry<V::Lean>],
) -> R<Obj<DiscrTrie<V::Lean>>> {
    let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
    let built = super::super::super::env::import_work(rt, |rt| -> R<Obj<DiscrTrie<V::Lean>>> {
        let mut node = start.map(|b| b.to_owned());
        for &(keys, value) in entries {
            node = Some(match node {
                None => create::<C, V>(rt, keys, value, 1),
                Some(n) => insert::<C, V>(rt, keys, value, 1, n)?,
            });
        }
        Ok(node.expect("a lazy subtree's entry"))
    });
    rt.host.exts.lazy_tries.folding = folding;
    built
}

fn read<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, o: Ref<'_>) -> R<Option<Ref<'static, DiscrTrie<V::Lean>>>> {
    if let Some(l) = o.external::<LazyTrie<V>>() {
        return force::<C, V>(rt, l).map(Some);
    }
    o.external::<ImportedTrie<V>>().map(|l| l.get().force(rt)).transpose()
}

/// A theorem trie's root value as Leap's typed readers take it: the subtree a lazy one stands for, built.
pub(in crate::elab::lean_meta) fn resolved<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, SimpTrie>) -> R<Ref<'a, SimpTrie>> {
    Ok(read::<C, SimpTheorem>(rt, t.erase())?.unwrap_or(t))
}

/// An instance trie's root value as Leap's typed readers take it: the subtree a lazy one stands for, built.
pub(in crate::elab::lean_meta) fn resolved_instance<'a, C: Core>(
    rt: &mut Rt<H<C>>,
    t: Ref<'a, DiscrTrie<lean::MetaInstanceEntry>>,
) -> R<Ref<'a, DiscrTrie<lean::MetaInstanceEntry>>> {
    Ok(read::<C, InstanceEntry>(rt, t.erase())?.unwrap_or(t))
}

/// [`resolved`] for a root value read with its values as any values (`getMatchCore`'s override).
pub(in crate::elab::lean_meta) fn resolved_any<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, DiscrTrie<Any>>) -> R<Ref<'a, DiscrTrie<Any>>> {
    if let Some(built) = read::<C, SimpTheorem>(rt, t.erase())? { return Ok(built.erase_values()); }
    if let Some(built) = read::<C, InstanceEntry>(rt, t.erase())? { return Ok(built.erase_values()); }
    Ok(t)
}

/// [`resolved`] for an owned root value.
pub(super) fn resolved_owned<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, t: Obj<DiscrTrie<V::Lean>>) -> R<Obj<DiscrTrie<V::Lean>>> {
    Ok(read::<C, V>(rt, t.borrow().erase())?.map_or(t, |b| b.to_owned()))
}

/// The plain value of a lazy subtree, for a compacted region: the subtree built. None for another object.
pub(in crate::elab::lean_meta) fn value<C: Core>(rt: &mut Rt<H<C>>, o: Ref) -> R<Option<Obj>> {
    if let Some(built) = read::<C, SimpTheorem>(rt, o)? { return Ok(Some(built.to_owned().erase())); }
    if let Some(built) = read::<C, InstanceEntry>(rt, o)? { return Ok(Some(built.to_owned().erase())); }
    Ok(None)
}

/// Constructor tag of the `DiscrTree.Trie` lazy subtree `o` stands for (0 = `chain`, 1 = `node`).
pub(in crate::elab::lean_meta) fn tag<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_>) -> R<usize> {
    if let Some(built) = read::<C, SimpTheorem>(rt, o)? { return Ok(built.tag() as usize); }
    let built = read::<C, InstanceEntry>(rt, o)?.expect("a lazy subtree");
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
    if let Some(built) = read::<C, SimpTheorem>(rt, o)? { return field_of(built, i); }
    let built = read::<C, InstanceEntry>(rt, o)?.expect("a lazy subtree");
    field_of(built, i)
}

/// A lazy subtree that continues another root value under the same key: its base, its entries, and how many of them
/// the other stands for (with the same base).
struct Continuation<V: LazyValue> {
    base: Option<Ref<'static, DiscrTrie<V::Lean>>>,
    entries: Vec<Entry<V::Lean>>,
    old_len: usize,
}

/// How lazy subtree `new` continues `old`: `old` a lazy subtree of a prefix of its entries over its base, its base
/// itself, or absent when `new` has no base. None when it does not.
fn continuation<V: LazyValue>(old: Option<Ref<DiscrTrie<V::Lean>>>, new: Ref<DiscrTrie<V::Lean>>) -> Option<Continuation<V>> {
    let n = new.external::<LazyTrie<V>>()?.get();
    let pending = n.pending.borrow().clone();
    let p = pending.borrow();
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
        Some(old) => {
            let imported = old.external::<ImportedTrie<V>>().map(|l| l.get().local());
            if let Some(o) = old.external::<LazyTrie<V>>().map(|l| l.get()).or(imported.as_ref()) {
                let len = o.len.get();
                if !same_base(o.base) || len > new_len { return None; }
                let op = o.pending.borrow().clone();
                if !Rc::ptr_eq(&op, &pending) {
                    let q = op.borrow();
                    if !q.entries[..len].iter().zip(&p.entries[..len]).all(|(a, b)| a.0.same(b.0) && a.1.same(b.1)) { return None; }
                }
                len
            } else if n.base.is_some_and(|b| b.same(old)) { 0 } else { return None; }
        }
    };
    Some(Continuation { base: n.base, entries: p.entries[..new_len].to_vec(), old_len })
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
fn node_values<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, base: Option<Ref<'static, DiscrTrie<V::Lean>>>, entries: &[Entry<V::Lean>], at: &[Ref<DiscrKey>]) -> R<Vec<Ref<'static, V::Lean>>> {
    let mut vs: Vec<Ref<'static, V::Lean>> = base.and_then(|b| descend(b, at)).and_then(|n| n.try_concrete()).map(|n| match n {
        lean_rt::containers::ConcreteDiscrTrie::Node { vs, .. } => vs.iter().collect(),
        lean_rt::containers::ConcreteDiscrTrie::Chain { .. } => Vec::new(),
    }).unwrap_or_default();
    for &(keys, value) in entries {
        if !same_path(&path(keys), at) { continue; }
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
    for &(keys, _) in &c.entries[c.old_len..] {
        let p = path(keys);
        if !paths.iter().any(|q| same_path(q, &p)) { paths.push(p); }
    }
    paths.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        let after = node_values::<C, InstanceEntry>(rt, c.base, &c.entries, &p)?;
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
    for &(keys, _) in &c.entries[c.old_len..] {
        let p = path(keys);
        if !paths.iter().any(|q| same_path(q, &p)) { paths.push(p); }
    }
    paths.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::new();
    for p in &paths {
        let before = node_values::<C, SimpTheorem>(rt, c.base, &c.entries[..c.old_len], p)?;
        let after = node_values::<C, SimpTheorem>(rt, c.base, &c.entries, p)?;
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
    for &(keys, _) in &c.entries[c.old_len..] {
        let p = path(keys);
        for k in 0..=p.len() {
            if !nodes.iter().any(|q| same_path(q, &p[..k])) { nodes.push(p[..k].to_vec()); }
        }
    }
    nodes.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::new();
    for p in &nodes {
        let vs = node_values::<C, SimpTheorem>(rt, c.base, &c.entries, p)?;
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

/// Snapshot of a `LazyTrie` external for cross-thread proof graph transport.
pub(in crate::elab::lean_meta) enum LazyGraphRepr<'a> {
    Built(Ref<'a>),
    Deferred {
        kind: usize,
        base: Option<Ref<'a>>,
        entries: Vec<(Ref<'a>, Ref<'a>)>,
    },
}

fn inspect_lazy_typed<'a, V: LazyValue>(o: Ref<'a>) -> Option<LazyGraphRepr<'a>> {
    let l = o.external::<LazyTrie<V>>()?;
    let t = l.get();
    if let Some(built) = t.built.get() {
        return Some(LazyGraphRepr::Built(built.erase()));
    }
    let len = t.len.get();
    let base = t.base.map(Ref::erase);
    let pending = t.pending.borrow();
    let entries = pending.borrow().entries[..len]
        .iter()
        .map(|&(k, v)| (k.erase(), v.erase()))
        .collect();
    Some(LazyGraphRepr::Deferred { kind: V::KIND, base, entries })
}

/// Inspect a `K_LAZY_TRIE` or `K_LAZY_INST_TRIE` external for cross-thread transport without forcing it.
pub(in crate::elab::lean_meta) fn inspect_for_graph<'a>(o: Ref<'a>) -> Option<LazyGraphRepr<'a>> {
    let (k, _) = o.external_word()?;
    match k & 0xff {
        K_LAZY_TRIE => inspect_lazy_typed::<SimpTheorem>(o),
        K_LAZY_INST_TRIE => inspect_lazy_typed::<InstanceEntry>(o),
        _ => None,
    }
}

fn rebuild_lazy_typed<C: Core, V: LazyValue>(
    rt: &mut Rt<H<C>>,
    base: Option<Obj>,
    entries: Vec<(Obj, Obj)>,
) -> Obj
where
    V::Lean: lean_rt::verified::Shape,
{
    let base_ref = base.map(|b| {
        let b_typed: Obj<DiscrTrie<V::Lean>> = b.borrow().downcast::<DiscrTrie<V::Lean>>().expect("a DiscrTrie").to_owned();
        b_typed.persist()
    });
    let persisted: Vec<Entry<V::Lean>> = entries
        .into_iter()
        .map(|(k, v)| {
            let kt: Obj<Array<DiscrKey>> = k.borrow().downcast::<Array<DiscrKey>>().expect("a DiscrKey array").to_owned();
            let vt: Obj<V::Lean> = v.borrow().downcast::<V::Lean>().expect("a lazy trie value").to_owned();
            (kt.persist(), vt.persist())
        })
        .collect();
    let len = persisted.len();
    let pending = Rc::new(RefCell::new(Pending { entries: persisted, built: Vec::new() }));
    let lazy = LazyTrie::<V> {
        base: base_ref,
        pending: RefCell::new(pending),
        len: Cell::new(len),
        open: Cell::new(false),
        built: Cell::new(None),
        eager: Cell::new(None),
    };
    rt.host.exts.lazy_tries.make(lazy).erase().to_owned()
}

/// Construct a fresh, sealed, worker-owned `LazyTrie` from replayed parts.
pub(in crate::elab::lean_meta) fn rebuild_from_graph<C: Core>(
    rt: &mut Rt<H<C>>,
    kind: usize,
    base: Option<Obj>,
    entries: Vec<(Obj, Obj)>,
) -> Obj {
    match kind {
        K_LAZY_TRIE => rebuild_lazy_typed::<C, SimpTheorem>(rt, base, entries),
        K_LAZY_INST_TRIE => rebuild_lazy_typed::<C, InstanceEntry>(rt, base, entries),
        _ => unreachable!("unexpected lazy trie kind {kind}"),
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(simp_trie_added::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::{Elab, lean_meta, proof_worker::ProofWorker};
    use crate::meta::Meta as NativeMeta;
    use lean_rt::view::Nat;

    fn instance(keys: &Obj<Array<DiscrKey>>, index: usize) -> Obj<lean::MetaInstanceEntry> {
        let value = Obj::<lean::Expr>::bvar_impl(0, Obj::<Nat>::small(index));
        Obj::<lean::MetaInstanceEntry>::new(keys.clone(), value, Obj::<Nat>::small(10), Obj::none(), Obj::empty(), 0)
    }

    #[test]
    #[ignore = "requires a matching LeapMeta toolchain image"]
    fn proof_runtime_shares_a_sealed_prefix_and_keeps_each_suffix_local() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            lean_meta::set_imports(&["Lean".into()]);
            let fresh = || Elab::new(NativeMeta::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            let mut main = fresh();
            let (source, packet, steps) = {
                let mut layer = lean_meta::Meta::enter(&mut main).unwrap();
                let rt = &mut layer.rt;
                rt.host.exts.lazy_tries.check = Some(false);
                rt.host.exts.lazy_tries.folding = true;
                let keys = Obj::array_of([Obj::<DiscrKey>::star()].into_iter());
                let entry = instance(&keys, 0);
                let trie = defer::<_, InstanceEntry>(rt, None, keys.borrow(), entry.borrow()).unwrap();
                let state = Obj::ctor(0, [trie.clone().erase(), trie.clone().erase()], 0);
                assert!(lean_meta::proof_graph::portable_import(rt, state.borrow()).is_none());
                rt.host.exts.lazy_tries.folding = false;
                seal(rt).unwrap();
                use lean_meta::proof_graph::{BranchLeanGraph, GraphCaptureCache};
                let mut cache = GraphCaptureCache::default();
                let step = BranchLeanGraph::capture_with_cache(rt, &[state.borrow()], &mut cache).unwrap();
                let next = BranchLeanGraph::capture_with_cache(rt, &[state.borrow(), trie.borrow().erase()], &mut cache).unwrap();
                let packet = lean_meta::proof_graph::portable_import(rt, state.borrow()).unwrap();
                let root = packet.as_slice()[0].borrow();
                assert!(root.field(0).same(root.field(1)));
                let shared = root.field(0).external::<ImportedTrie<InstanceEntry>>().unwrap();
                assert!(shared.get().built.get().is_none());
                let cell = rt.new_ref(Obj::scalar(0));
                let local = Obj::ctor(0, [trie.clone().erase(), cell.erase()], 0);
                assert!(lean_meta::proof_graph::portable_import(rt, local.borrow()).is_none());
                (trie, packet, [step, next])
            };
            let runtime = lean_meta::ProofRuntime::capture(&mut main).unwrap();
            let worker = ProofWorker::start_native(runtime, fresh).unwrap();
            let copy = packet.clone();
            let remote = worker.submit(move |e| {
                let mut layer = lean_meta::Meta::enter(e).unwrap();
                let rt = &mut layer.rt;
                rt.host.exts.lazy_tries.check = Some(false);
                let old = copy.as_slice()[0].borrow().field(0).downcast::<DiscrTrie<lean::MetaInstanceEntry>>().unwrap();
                let mut memo = Vec::new();
                let [step, next] = steps.map(|s| s.replay(rt, &mut memo));
                assert!(step[0].borrow().same(next[0].borrow()));
                assert!(step[0].borrow().field(0).same(old.erase()));
                assert!(next[1].borrow().same(old.erase()));
                let keys = Obj::array_of([Obj::<DiscrKey>::star()].into_iter());
                let entry = instance(&keys, 1);
                let new = defer::<_, InstanceEntry>(rt, Some(old.to_owned()), keys.borrow(), entry.borrow()).unwrap();
                let change = continuation::<InstanceEntry>(Some(old), new.borrow()).unwrap();
                assert_eq!((change.old_len, change.entries.len()), (1, 2));
                assert!(old.external::<ImportedTrie<InstanceEntry>>().unwrap().get().built.get().is_none());
                let concrete = resolved_instance(rt, new.borrow()).unwrap();
                assert_eq!(concrete.erase().field(0).array_size(), 2);
                resolved_instance(rt, old).unwrap().addr()
            }).unwrap().recv().unwrap();
            let mut layer = lean_meta::Meta::enter(&mut main).unwrap();
            let shared = packet.as_slice()[0].borrow().field(1);
            let root = resolved_instance(&mut layer.rt, shared.downcast().unwrap()).unwrap();
            assert_eq!(root.addr(), remote);
            assert!(defers::<InstanceEntry>(&layer.rt.host.exts.lazy_tries, Some(shared.downcast().unwrap())));
            assert_eq!(lean_meta::handles::case_tag(&mut layer.rt, shared).unwrap(), root.erase().tag() as usize);
            assert!(lean_meta::handles::proj(&mut layer.rt, shared, 0).unwrap().same(root.erase().field(0)));
            let expected = resolved_instance(&mut layer.rt, source.borrow()).unwrap();
            assert_eq!(differ(root, expected), None);
        }).unwrap().join().unwrap();
    }
}
