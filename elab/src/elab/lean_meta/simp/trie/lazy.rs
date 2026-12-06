//! Lazy subtrees of a simp theorem trie's root. An import fold of a simp set alters the root map at each theorem's first
//! key as Lean's `insertKeyValue` does, but the value it stores for the key is a persistent external object
//! ([`LazyTrie`], kind `K_LAZY_TRIE`) standing in for that key's subtree: the subtree it continues and the theorems to
//! insert into it, in fold order. The subtree is built, by the same insertion, when something reads the object's
//! fields through the host's projection protocol. A module whose Lean code never looks under a key never builds it.
//!
//! A fold appends to the objects it made itself until its state is kept (a checkpoint or the fold's end, [`seal`]);
//! after that, an object stands for a fixed prefix of its entries, and a later fold that adds under the key makes a new
//! object continuing the list. So does an insertion outside a fold under a key whose subtree is not built yet (a
//! module's own theorems, attributes Lean code adds), its object sealed at once; under a built one it inserts into the
//! built subtree. Everything an object refers to is persistent, so reference counts, `reset` and the object walkers
//! never reach into it, and its subtree, once built, lives as long as the process.
use super::{create, insert, SimpTheorem};
use super::super::H;
use crate::core::Core;
use lean_rt::containers::{External, ExternalKind, StandIn};
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::Array;
use lean_rt::views::{self as lean, DiscrKey, DiscrTrie};
use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::ops::Range;
use std::rc::Rc;

/// External objects standing for a lazy subtree of a simp theorem trie's root.
pub(in crate::elab::lean_meta) const K_LAZY_TRIE: usize = 19;

type Trie = DiscrTrie<lean::MetaSimpTheorem>;
type Entry = (Ref<'static, Array<DiscrKey>>, Ref<'static, lean::MetaSimpTheorem>);
type Lazy<'a> = Ref<'a, External<LazyTrie>>;

/// Theorems to insert under one root key, in fold order, shared by the objects standing for its prefixes; with the
/// subtrees built so far, by the number of entries they hold.
struct Pending {
    /// An earlier list and the number of its entries this branch shares.
    prefix: Option<(Rc<RefCell<Pending>>, usize)>,
    /// Entries appended after the shared prefix.
    tail: Vec<Entry>,
    built: Vec<(usize, Ref<'static, Trie>)>,
}

impl Pending {
    fn prefix_len(&self) -> usize {
        self.prefix.as_ref().map_or(0, |(_, len)| *len)
    }

    fn len(&self) -> usize {
        self.prefix_len() + self.tail.len()
    }

    /// Borrow a range contained in the tail, or gather it from the branch and its ancestors in fold order.
    fn entries(&self, range: Range<usize>) -> Cow<'_, [Entry]> {
        let prefix_len = self.prefix_len();
        if range.start >= prefix_len {
            return Cow::Borrowed(&self.tail[range.start - prefix_len..range.end - prefix_len]);
        }
        let mut entries = Vec::with_capacity(range.len());
        let mut end = range.end;
        if end > prefix_len {
            entries.extend(self.tail[..end - prefix_len].iter().rev().copied());
            end = prefix_len;
        }
        let mut ancestor = self.prefix.as_ref().map(|(pending, _)| pending.clone());
        while end > range.start {
            let pending = ancestor.take().expect("a shared prefix");
            let pending = pending.borrow();
            let prefix_len = pending.prefix_len();
            let begin = range.start.max(prefix_len);
            if begin < end {
                entries.extend(pending.tail[begin - prefix_len..end - prefix_len].iter().rev().copied());
            }
            end = end.min(prefix_len);
            ancestor = pending.prefix.as_ref().map(|(pending, _)| pending.clone());
        }
        entries.reverse();
        Cow::Owned(entries)
    }
}

/// A lazy subtree: the first `len` entries of `pending` inserted into `base`.
pub(in crate::elab::lean_meta) struct LazyTrie {
    base: Option<Ref<'static, Trie>>,
    pending: RefCell<Rc<RefCell<Pending>>>,
    len: Cell<usize>,
    /// Whether the running fold may still append to this object.
    open: Cell<bool>,
    built: Cell<Option<Ref<'static, Trie>>>,
    /// Check mode only: the subtree as the eager fold builds it.
    eager: Cell<Option<Ref<'static, Trie>>>,
}

impl ExternalKind for LazyTrie {
    const KIND: usize = K_LAZY_TRIE;
}

impl StandIn for LazyTrie {
    type For = Trie;
}

/// The state of the import fold that makes lazy subtrees, and their counts.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct LazyTries {
    open: Vec<Lazy<'static>>,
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

    fn make(&mut self, lazy: LazyTrie) -> Lazy<'static> {
        let open = lazy.open.get();
        let o = Obj::<External<LazyTrie>>::new_persistent(lazy);
        if open { self.open.push(o); }
        self.made += 1;
        o
    }
}

/// Whether inserting under a root value defers: always in an import fold, else into a lazy subtree not built yet.
pub(in crate::elab::lean_meta) fn defers(lazy: &LazyTries, child: Option<Ref<Trie>>) -> bool {
    lazy.folding || child.and_then(|c| c.external::<LazyTrie>()).is_some_and(|l| l.get().built.get().is_none())
}

/// The root value under the theorem's first key after a deferred insertion of it ([`defers`]) into `child`, the value
/// there before (none when the key is new): a lazy subtree with the theorem appended, open to further appends only in
/// an import fold.
pub(in crate::elab::lean_meta) fn defer<C: Core>(rt: &mut Rt<H<C>>, child: Option<Obj<Trie>>, keys: Ref<Array<DiscrKey>>, value: Ref<lean::MetaSimpTheorem>) -> R<Obj<Trie>> {
    let check = checking(rt);
    let lazy_child = child.as_ref().and_then(|c| c.borrow().external::<LazyTrie>());
    let eager = if check {
        let before = match lazy_child {
            Some(l) => l.get().eager.get(),
            None => child.as_ref().map(|c| c.clone().persist()),
        };
        let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
        let built = match before {
            Some(b) => insert::<C, SimpTheorem>(rt, keys, value, 1, b.to_owned()),
            None => Ok(create::<C, SimpTheorem>(rt, keys, value, 1)),
        };
        rt.host.exts.lazy_tries.folding = folding;
        Some(built?.persist())
    } else { None };
    let entry = (keys.to_owned().persist(), value.to_owned().persist());
    let open = rt.host.exts.lazy_tries.folding;
    let next = match lazy_child {
        Some(l) => {
            let t = l.get();
            let pending = continued(&t.pending.borrow(), t.len.get());
            pending.borrow_mut().tail.push(entry);
            if t.open.get() && open {
                *t.pending.borrow_mut() = pending;
                t.len.set(t.len.get() + 1);
                t.eager.set(eager);
                None
            } else {
                Some(LazyTrie { base: t.base, pending: RefCell::new(pending), len: Cell::new(t.len.get() + 1), open: Cell::new(open), built: Cell::new(None), eager: Cell::new(eager) })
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
        compare(rt, made)?;
    }
    // SAFETY (the orchestrator-approved stand-in site): every reader of a simp theorem trie's root value either checks
    // it with `Ref::external` first (`resolved`, `resolved_any`, `insert` through `Value::resolve`, `defers`) or reads
    // it through the host's projection protocol (`handles::case_tag` and `proj`, `ext_value`), which builds it.
    Ok(unsafe { made.stand_in() }.to_owned())
}

fn checking<C: Core>(rt: &mut Rt<H<C>>) -> bool {
    *rt.host.exts.lazy_tries.check.get_or_insert_with(|| std::env::var("LEAP_SIMP_VIEW").is_ok_and(|v| v == "check"))
}

/// Append to the existing list if it ends here. A branch keeps its prefix in that list and appends to its own tail.
fn continued(pending: &Rc<RefCell<Pending>>, len: usize) -> Rc<RefCell<Pending>> {
    let p = pending.borrow();
    if p.len() == len { return pending.clone(); }
    let built = p.built.iter().filter(|(n, _)| *n <= len).copied().collect();
    Rc::new(RefCell::new(Pending { prefix: Some((pending.clone(), len)), tail: Vec::new(), built }))
}

/// The fold's state is kept: the objects it made stand for what they hold now.
pub(in crate::elab::lean_meta) fn seal<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    let sealed: Vec<Lazy<'static>> = rt.host.exts.lazy_tries.open.drain(..).collect();
    for l in &sealed {
        l.get().open.set(false);
    }
    if checking(rt) {
        for l in sealed { compare(rt, l)?; }
    }
    Ok(())
}

/// Check mode: build `l`'s entries beside it and compare the subtree with the eager one.
fn compare<C: Core>(rt: &mut Rt<H<C>>, l: Lazy<'static>) -> R<()> {
    let t = l.get();
    let (len, eager) = (t.len.get(), t.eager.get().expect("check mode's eager subtree"));
    // A fresh object for the same entries, which the check builds without building `l`.
    let probe = LazyTrie { base: t.base, pending: RefCell::new(t.pending.borrow().clone()), len: Cell::new(len), open: Cell::new(false), built: Cell::new(None), eager: Cell::new(None) };
    let probe = rt.host.exts.lazy_tries.make(probe);
    let built = force(rt, probe)?;
    if let Some(diff) = differ(built, eager) {
        return lean_rt::interp::trap(format!("a lazy simp subtree of {len} entries differs from the eager fold: {diff}"));
    }
    Ok(())
}

/// Where two theorem subtrees differ: values by identity and in order, children by key and in order.
fn differ(a: Ref<Trie>, b: Ref<Trie>) -> Option<String> {
    let (va, vb) = (a.vs(), b.vs());
    if va.len() != vb.len() || va.iter().zip(vb.iter()).any(|(x, y)| !x.same(y)) {
        return Some(format!("values {} against {}", va.len(), vb.len()));
    }
    let (ca, cb) = (a.children(), b.children());
    if ca.len() != cb.len() { return Some(format!("children {} against {}", ca.len(), cb.len())); }
    for (j, (x, y)) in ca.iter().zip(cb.iter()).enumerate() {
        if !super::map::same_key(x.fst(), y.fst()) { return Some(format!("child {j}'s key")); }
        if let Some(d) = differ(x.snd(), y.snd()) { return Some(format!("child {j}: {d}")); }
    }
    None
}

/// The subtree lazy subtree `l` stands for, built on first use: the entries folded by Lean's `insertAux` onto the
/// longest prefix of them built before, else onto its base. Building is import work.
fn force<C: Core>(rt: &mut Rt<H<C>>, l: Lazy<'_>) -> R<Ref<'static, Trie>> {
    let t = l.get();
    if let Some(b) = t.built.get() { return Ok(b); }
    let (len, pending) = (t.len.get(), t.pending.borrow().clone());
    let (from, start) = match pending.borrow().built.iter().filter(|(n, _)| *n <= len).max_by_key(|(n, _)| *n) {
        Some(&(n, b)) => (n, Some(b)),
        None => (0, t.base),
    };
    let entries = pending.borrow().entries(from..len).into_owned();
    let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
    let built = super::super::super::env::import_work(rt, |rt| -> R<Obj<Trie>> {
        let mut node = start.map(|b| b.to_owned());
        for &(keys, value) in &entries {
            node = Some(match node {
                None => create::<C, SimpTheorem>(rt, keys, value, 1),
                Some(n) => insert::<C, SimpTheorem>(rt, keys, value, 1, n)?,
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
pub(in crate::elab::lean_meta) fn resolved<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, Trie>) -> R<Ref<'a, Trie>> {
    match t.external::<LazyTrie>() {
        Some(l) => Ok(force(rt, l)?),
        None => Ok(t),
    }
}

/// [`resolved`] for a root value read with its values as any values (`getMatchCore`'s override).
pub(in crate::elab::lean_meta) fn resolved_any<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, DiscrTrie<Any>>) -> R<Ref<'a, DiscrTrie<Any>>> {
    match t.external::<LazyTrie>() {
        Some(l) => Ok(force(rt, l)?.erase_values()),
        None => Ok(t),
    }
}

/// [`resolved`] for an owned root value.
pub(in crate::elab::lean_meta) fn resolved_owned<C: Core>(rt: &mut Rt<H<C>>, t: Obj<Trie>) -> R<Obj<Trie>> {
    match t.borrow().external::<LazyTrie>() {
        Some(l) => force(rt, l).map(|b| b.to_owned()),
        None => Ok(t),
    }
}

/// The plain value of a lazy subtree, for a compacted region: the subtree built. None for another object.
pub(in crate::elab::lean_meta) fn value<C: Core>(rt: &mut Rt<H<C>>, o: Ref) -> R<Option<Obj>> {
    match o.external::<LazyTrie>() {
        Some(l) => Ok(Some(force(rt, l)?.to_owned().erase())),
        None => Ok(None),
    }
}

/// Field `i` of the `Trie.node` lazy subtree `o` stands for, borrowed from it.
pub(in crate::elab::lean_meta) fn field<'a, C: Core>(rt: &mut Rt<H<C>>, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
    let built = force(rt, o.external::<LazyTrie>().expect("a lazy subtree"))?;
    match i {
        0 => Ok(built.vs().erase()),
        1 => Ok(built.children().erase()),
        _ => lean_rt::interp::trap(format!("Trie field {i}")),
    }
}

/// A lazy subtree that continues another root value under the same key: its base, its entries, and how many of them
/// the other stands for (with the same base).
struct Continuation {
    base: Option<Ref<'static, Trie>>,
    entries: Vec<Entry>,
    old_len: usize,
}

/// How lazy subtree `new` continues `old`: `old` a lazy subtree of a prefix of its entries over its base, or its base
/// itself. None when it does not (or `old` is absent: the whole subtree is new).
fn continuation(old: Option<Ref<Trie>>, new: Ref<Trie>) -> Option<Continuation> {
    let n = new.external::<LazyTrie>()?.get();
    let pending = n.pending.borrow().clone();
    let p = pending.borrow();
    let new_len = n.len.get();
    let same_base = |b: Option<Ref<'static, Trie>>| match (b, n.base) {
        (None, None) => true,
        (Some(a), Some(b)) => a.same(b),
        _ => false,
    };
    let old = old?;
    let old_len = match old.external::<LazyTrie>() {
        Some(o) => {
            let o = o.get();
            let len = o.len.get();
            if !same_base(o.base) || len > new_len { return None; }
            let op = o.pending.borrow().clone();
            if !Rc::ptr_eq(&op, &pending) {
                let q = op.borrow();
                if !q.entries(0..len).iter().zip(p.entries(0..len).iter()).all(|(a, b)| a.0.same(b.0) && a.1.same(b.1)) { return None; }
            }
            len
        }
        None if n.base.is_some_and(|b| b.same(old)) => 0,
        None => return None,
    };
    Some(Continuation { base: n.base, entries: p.entries(0..new_len).into_owned(), old_len })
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
fn descend(mut t: Ref<'static, Trie>, path: &[Ref<DiscrKey>]) -> Option<Ref<'static, Trie>> {
    for k in path {
        t = t.children().iter().find(|c| super::map::same_key(c.fst(), *k))?.snd();
    }
    Some(t)
}

/// The values of the node at `path` of the subtree `entries` make over `base`, as insertion leaves them: each entry
/// whose keys below the root are `path` replaces the first equal value or is appended.
fn node_values<C: Core>(rt: &mut Rt<H<C>>, base: Option<Ref<'static, Trie>>, entries: &[Entry], at: &[Ref<DiscrKey>]) -> R<Vec<Ref<'static, lean::MetaSimpTheorem>>> {
    let mut vs: Vec<Ref<'static, lean::MetaSimpTheorem>> = base.and_then(|b| descend(b, at)).map(|n| n.vs().iter().collect()).unwrap_or_default();
    for &(keys, value) in entries {
        if !same_path(&path(keys), at) { continue; }
        let mut found = None;
        for (j, &old) in vs.iter().enumerate() {
            if <SimpTheorem as super::Value>::eq(rt, value, old)? { found = Some(j); break; }
        }
        match found { Some(j) => vs[j] = value, None => vs.push(value) }
    }
    Ok(vs)
}

/// The theorems the root value `new` has that `old` lacks (by identity), in the tree's order, when `new` is a lazy
/// subtree continuing `old` ([`continuation`]): only the nodes at the added entries' key paths differ, and their values
/// follow from the entries with those paths, so neither subtree is built. None when `new` does not continue `old`.
pub(in crate::elab::lean_meta) fn added_by<C: Core>(rt: &mut Rt<H<C>>, old: Option<Ref<Trie>>, new: Ref<Trie>) -> R<Option<Vec<Ref<'static, lean::MetaSimpTheorem>>>> {
    let Some(c) = continuation(old, new) else { return Ok(None) };
    let mut paths: Vec<Vec<Ref<'static, DiscrKey>>> = Vec::new();
    for &(keys, _) in &c.entries[c.old_len..] {
        let p = path(keys);
        if !paths.iter().any(|q| same_path(q, &p)) { paths.push(p); }
    }
    paths.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::new();
    for p in &paths {
        let before = node_values(rt, c.base, &c.entries[..c.old_len], p)?;
        let after = node_values(rt, c.base, &c.entries, p)?;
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
fn origins_added<C: Core>(rt: &mut Rt<H<C>>, old: Ref<Trie>, new: Ref<Trie>, names: Ref<lean::PersistentHashMap<lean::SimpOrigin, Any>>) -> R<Option<Vec<Ref<'static, lean::MetaSimpTheorem>>>> {
    let Some(c) = continuation(Some(old), new) else { return Ok(None) };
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
        let vs = node_values(rt, c.base, &c.entries, p)?;
        out.extend(vs.into_iter().filter(|v| !super::map::origin_in(names, v.origin())));
    }
    Ok(Some(out))
}

lean_rt::prim! {
    /// `Leap.simpTrieAdded (names₀) (t₀ t) (out)`: from the entries when `t` is a lazy subtree continuing `t₀`, else
    /// Lean's.
    fn simp_trie_added[C: Core](rt: H<C>, names: Ref<lean::PersistentHashMap<lean::SimpOrigin, Any>>, old: Ref<Trie>, new: Ref<Trie>, out: Obj<Array<lean::MetaSimpTheorem>>) -> Obj<Array<lean::MetaSimpTheorem>> {
        let fast = origins_added(rt, old, new, names)?;
        let Some(added) = fast else { return rt.fallback_fn((names, old, new, out)) };
        if checking(rt) {
            let from = out.borrow().len();
            let slow: Obj<Array<lean::MetaSimpTheorem>> = rt.fallback_fn((names, old, new, out.clone()))?;
            let tail: Vec<_> = slow.borrow().iter().skip(from).collect();
            if tail.len() != added.len() || tail.iter().zip(&added).any(|(a, b)| !a.same(*b)) {
                return lean_rt::interp::trap(format!("the lazy subtree diff found {} theorems where Leap.simpTrieAdded gives {}", added.len(), tail.len()));
            }
        }
        Ok(added.into_iter().fold(out, |out, v| out.push(v.to_owned())))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Leap.simpTrieAdded", simp_trie_added::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::view::Nat;

    fn entry(priority: usize) -> Entry {
        let keys = Obj::<Array<DiscrKey>>::array_of(std::iter::empty()).persist();
        let theorem = Obj::<lean::MetaSimpTheorem>::new(
            keys.to_owned(),
            Obj::array_of(std::iter::empty()),
            Obj::<lean::Expr>::sort_impl(0, Obj::<lean::Level>::zero_impl()),
            Obj::<Nat>::small(priority),
            true,
            false,
            Obj::<lean::SimpOrigin>::other(Obj::<lean::Name>::anonymous_impl()),
            false,
            false,
        );
        (keys, theorem.persist())
    }

    #[test]
    fn branching_inside_a_shared_prefix_preserves_each_version() {
        let root = Rc::new(RefCell::new(Pending {
            prefix: None,
            tail: (1..=4).map(entry).collect(),
            built: Vec::new(),
        }));
        let branch = continued(&root, 3);
        branch.borrow_mut().tail.extend([entry(5), entry(6)]);
        let nested = continued(&branch, 2);
        nested.borrow_mut().tail.extend([entry(7), entry(8)]);
        root.borrow_mut().tail.push(entry(9));

        let priorities = |pending: &Rc<RefCell<Pending>>, range| {
            pending.borrow().entries(range).iter().map(|(_, theorem)| theorem.priority().to_machine::<usize>().unwrap()).collect::<Vec<_>>()
        };
        assert_eq!(priorities(&root, 0..5), [1, 2, 3, 4, 9]);
        assert_eq!(priorities(&branch, 0..5), [1, 2, 3, 5, 6]);
        assert_eq!(priorities(&branch, 3..5), [5, 6]);
        assert_eq!(priorities(&nested, 1..4), [2, 7, 8]);
        assert!(priorities(&nested, 3..3).is_empty());
    }
}
