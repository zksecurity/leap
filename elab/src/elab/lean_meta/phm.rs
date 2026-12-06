//! Lean's persistent hash maps (`PersistentHashMap`, and `PersistentHashSet` over one), read in place: the
//! entries one map has that another lacks, skipping the subtrees the two share. A map is its root node:
//! `entries` (an array of `entry k v`, `ref node` or `null`) or `collision` (keys, values).
#![forbid(unsafe_code)]
use lean_rt::obj::*;
use lean_rt::view::Array;
use lean_rt::views::{PhmEntry, PhmEntryMut, PhmEntryView, PhmNode, PhmNodeMut, PhmNodeView};

/// The hash and equality of a map's keys, as the map's `Hashable` and `BEq` instances give them.
pub trait Keys<K> {
    type Error;
    fn hash(&mut self, key: Ref<K>) -> Result<u64, Self::Error>;
    fn equal(&mut self, key: Ref<K>, other: Ref<K>) -> Result<bool, Self::Error>;
}

type Entry<K, V> = PhmEntry<K, V, PhmNode<K, V>>;

fn null<K, V>() -> Obj<Entry<K, V>> { Obj::<Entry<K, V>>::null() }

/// The key of an `entry`.
fn entry_key<K, V>(e: Ref<Entry<K, V>>) -> Ref<K> {
    let PhmEntryView::Entry(x) = e.view() else { unreachable!("an entry") };
    x.key()
}

/// Lean's `insertAux`, on owned nodes, keys and values. Collision expansion preserves array order.
pub fn phm_insert<K, V, S: Keys<K>>(keys: &mut S, node: Obj<PhmNode<K, V>>, hash: u64, depth: u64, key: Obj<K>, value: Obj<V>) -> Result<Obj<PhmNode<K, V>>, S::Error> {
    match node.into_mut() {
        PhmNodeMut::Collision(mut c) => {
            let (mut ks, mut vs) = (c.replace_ks(Obj::empty()), c.replace_vs(Obj::empty()));
            let n = ks.borrow().len();
            let mut i = 0;
            while i < n && !keys.equal(key.borrow(), ks.borrow().get(i).expect("a key"))? { i += 1; }
            if i < n { ks.put(i, key); vs.put(i, value); } else { ks = ks.push(key); vs = vs.push(value); }
            let size = ks.borrow().len();
            if depth >= 7 || size < 4 {
                c.set_ks(ks); c.set_vs(vs);
                return Ok(c.into_obj());
            }
            drop(c);
            let mut root = Obj::<PhmNode<K, V>>::entries(Obj::array_of((0..32).map(|_| null())));
            for (k, v) in ks.borrow().iter().zip(vs.borrow().iter()) {
                let h = keys.hash(k)? >> (5 * (depth - 1));
                root = phm_insert(keys, root, h, depth, k.to_owned(), v.to_owned())?;
            }
            Ok(root)
        }
        PhmNodeMut::Entries(e) => {
            let i = (hash & 31) as usize;
            e.try_update_es(|entries| entries.try_update(i, |entry| Ok(match entry.into_mut() {
                PhmEntryMut::Null => Obj::<Entry<K, V>>::entry(key, value),
                PhmEntryMut::Ref(r) => r.try_update_node(|node| phm_insert(keys, node, hash >> 5, depth + 1, key, value))?.into_obj(),
                PhmEntryMut::Entry(mut x) if keys.equal(key.borrow(), entry_key(x.get()))? => {
                    x.set_key(key);
                    x.set_val(value);
                    x.into_obj()
                }
                PhmEntryMut::Entry(x) => {
                    let PhmEntryView::Entry(old) = x.get().view() else { unreachable!("an entry") };
                    let (old_key, old_value) = (old.key().to_owned(), old.val().to_owned());
                    drop(x);
                    let collision = Obj::<PhmNode<K, V>>::collision(Obj::array_of([old_key, key].into_iter()), Obj::array_of([old_value, value].into_iter()));
                    Obj::<Entry<K, V>>::ref_(collision)
                }
            }))).map(|e| e.into_obj())
        }
    }
}

/// A borrowed entry along Lean's five-bit hash path, with collision keys compared in array order.
pub fn phm_find<'a, K, V, E>(mut node: Ref<'a, PhmNode<K, V>>, mut hash: u64, mut equal: impl FnMut(Ref<'a, K>) -> Result<bool, E>) -> Result<Option<(Ref<'a, K>, Ref<'a, V>)>, E> {
    loop {
        match node.view() {
            PhmNodeView::Entries(n) => {
                let entries = n.es();
                let entry = entries.get((hash & 31) as usize).expect("a node of 32 entries");
                match entry.view() {
                    PhmEntryView::Null => return Ok(None),
                    PhmEntryView::Entry(e) => {
                        let key = e.key();
                        return Ok(if equal(key)? { Some((key, e.val())) } else { None });
                    }
                    PhmEntryView::Ref(r) => node = r.node(),
                }
                hash >>= 5;
            }
            PhmNodeView::Collision(n) => {
                for (key, value) in n.ks().iter().zip(n.vs().iter()) {
                    if equal(key)? { return Ok(Some((key, value))); }
                }
                return Ok(None);
            }
        }
    }
}

/// Lean's `eraseAux`, consuming the map and borrowing the key. A unary child is promoted into its
/// parent's entry; collision arrays retain the order of their remaining keys and values.
pub fn phm_erase<K, V, S: Keys<K>>(keys: &mut S, node: Obj<PhmNode<K, V>>, hash: u64, key: Ref<K>) -> Result<Obj<PhmNode<K, V>>, S::Error> {
    let index = (hash & 31) as usize;
    match node.borrow().view() {
        PhmNodeView::Collision(c) => {
            let mut found = None;
            for (i, k) in c.ks().iter().enumerate() {
                if keys.equal(key, k)? { found = Some(i); break; }
            }
            let Some(i) = found else { return Ok(node) };
            let PhmNodeMut::Collision(mut c) = node.into_mut() else { unreachable!("a collision node") };
            let (ks, vs) = (c.replace_ks(Obj::empty()), c.replace_vs(Obj::empty()));
            c.set_ks(Obj::array_of(ks.borrow().iter().enumerate().filter(|&(j, _)| j != i).map(|(_, k)| k.to_owned()).collect::<Vec<_>>().into_iter()));
            c.set_vs(Obj::array_of(vs.borrow().iter().enumerate().filter(|&(j, _)| j != i).map(|(_, v)| v.to_owned()).collect::<Vec<_>>().into_iter()));
            return Ok(c.into_obj());
        }
        PhmNodeView::Entries(e) => match e.es().get(index).expect("a node of 32 entries").view() {
            PhmEntryView::Null => return Ok(node),
            PhmEntryView::Entry(x) if !keys.equal(key, x.key())? => return Ok(node),
            _ => {}
        },
    }
    let PhmNodeMut::Entries(e) = node.into_mut() else { unreachable!("an entries node") };
    e.try_update_es(|entries| entries.try_update(index, |entry| Ok(match entry.into_mut() {
        PhmEntryMut::Ref(r) => {
            let r = r.try_update_node(|node| phm_erase(keys, node, hash >> 5, key))?;
            let PhmEntryView::Ref(updated) = r.get().view() else { unreachable!("a reference entry") };
            let promoted = unary(updated.node()).map(|(k, v)| Obj::<Entry<K, V>>::entry(k.to_owned(), v.to_owned()));
            promoted.unwrap_or_else(|| r.into_obj())
        }
        _ => null(),
    }))).map(|e| e.into_obj())
}

/// The one entry of a node that has exactly one, not in a nested node.
fn unary<'a, K, V>(node: Ref<'a, PhmNode<K, V>>) -> Option<(Ref<'a, K>, Ref<'a, V>)> {
    match node.view() {
        PhmNodeView::Collision(c) => (c.ks().len() == 1).then(|| (c.ks().get(0).expect("a key"), c.vs().get(0).expect("a value"))),
        PhmNodeView::Entries(e) => {
            let mut found = None;
            for entry in e.es().iter() {
                match entry.view() {
                    PhmEntryView::Null => {}
                    PhmEntryView::Ref(_) => return None,
                    PhmEntryView::Entry(x) => {
                        if found.is_some() { return None; }
                        found = Some((x.key(), x.val()));
                    }
                }
            }
            found
        }
    }
}

/// Whether the map has no entries, stopping at the first one found: a non-empty map is decided along one path. (A
/// node can be left empty under a reference by erasure, so a reference alone does not mean an entry.)
pub fn phm_empty<K, V>(n: Ref<PhmNode<K, V>>) -> bool {
    match n.view() {
        PhmNodeView::Entries(e) => e.es().iter().all(|entry| match entry.view() {
            PhmEntryView::Null => true,
            PhmEntryView::Entry(_) => false,
            PhmEntryView::Ref(r) => phm_empty(r.node()),
        }),
        PhmNodeView::Collision(c) => c.ks().is_empty(),
    }
}

/// The map's entries, in Lean's order of nodes.
pub fn phm_all<'a, K, V>(n: Ref<'a, PhmNode<K, V>>, out: &mut Vec<(Ref<'a, K>, Ref<'a, V>)>) {
    match n.view() {
        PhmNodeView::Entries(e) => for entry in e.es().iter() { entry_all(entry, out) },
        PhmNodeView::Collision(c) => out.extend(c.ks().iter().zip(c.vs().iter())),
    }
}

fn entry_all<'a, K, V>(e: Ref<'a, Entry<K, V>>, out: &mut Vec<(Ref<'a, K>, Ref<'a, V>)>) {
    match e.view() {
        PhmEntryView::Null => {}
        PhmEntryView::Entry(x) => out.push((x.key(), x.val())),
        PhmEntryView::Ref(r) => phm_all(r.node(), out),
    }
}

/// A changed entry: its key, its new value and its old value, if it had one.
pub type Change<'a, 'b, K, V> = (Ref<'a, K>, Ref<'a, V>, Option<Ref<'b, V>>);

/// The entries of node `new` that node `old` lacks or maps to another value, skipping subtrees the two share;
/// `removed` when `old` has keys `new` lacks.
pub fn phm_diff<'a, 'b, K, V>(old: Option<Ref<'b, PhmNode<K, V>>>, new: Ref<'a, PhmNode<K, V>>, eq: &impl Fn(Ref<K>, Ref<K>) -> bool, out: &mut Vec<Change<'a, 'b, K, V>>, removed: &mut bool) {
    if old.is_some_and(|o| o.same(new)) { return; }
    if let Some(o) = old
        && let (PhmNodeView::Entries(eo), PhmNodeView::Entries(en)) = (o.view(), new.view())
        && eo.es().len() == en.es().len()
    {
        for (a, b) in eo.es().iter().zip(en.es().iter()) {
            if a.same(b) { continue; }
            if let (PhmEntryView::Ref(x), PhmEntryView::Ref(y)) = (a.view(), b.view()) {
                phm_diff(Some(x.node()), y.node(), eq, out, removed);
                continue;
            }
            let (mut xa, mut xb) = (Vec::new(), Vec::new());
            entry_all(a, &mut xa);
            entry_all(b, &mut xb);
            diff_lists(&xa, &xb, eq, out, removed);
        }
        return;
    }
    let (mut xa, mut xb) = (Vec::new(), Vec::new());
    if let Some(o) = old { phm_all(o, &mut xa); }
    phm_all(new, &mut xb);
    diff_lists(&xa, &xb, eq, out, removed);
}

/// Whether `new` extends `old` with fewer than `limit` changed entries, accumulated in `changes`: a key of `old` that
/// `new` lacks counts as a change when `removable` allows its removal. Stop at any other removed key or once the
/// candidate cannot improve the caller's best match.
pub fn phm_extension<K, V>(old: Ref<PhmNode<K, V>>, new: Ref<PhmNode<K, V>>, eq: &impl Fn(Ref<K>, Ref<K>) -> bool, removable: &impl Fn(Ref<K>) -> bool, limit: usize, changes: &mut usize) -> bool {
    if old.same(new) { return true; }
    if let (PhmNodeView::Entries(eo), PhmNodeView::Entries(en)) = (old.view(), new.view())
        && eo.es().len() == en.es().len()
    {
        for (a, b) in eo.es().iter().zip(en.es().iter()) {
            if a.same(b) { continue; }
            match (a.view(), b.view()) {
                (PhmEntryView::Entry(x), PhmEntryView::Null) => {
                    if !removable(x.key()) { return false; }
                    *changes += 1;
                    if *changes >= limit { return false; }
                }
                (PhmEntryView::Ref(x), PhmEntryView::Ref(y)) => {
                    if !phm_extension(x.node(), y.node(), eq, removable, limit, changes) { return false; }
                }
                (PhmEntryView::Entry(x), PhmEntryView::Entry(y)) => {
                    if !eq(x.key(), y.key()) {
                        // `x` removed and `y` added in its slot.
                        if !removable(x.key()) { return false; }
                        *changes += 2;
                        if *changes >= limit { return false; }
                        continue;
                    }
                    if x.val().same(y.val()) { continue; }
                    *changes += 1;
                    if *changes >= limit { return false; }
                }
                (PhmEntryView::Null, PhmEntryView::Entry(_)) => {
                    *changes += 1;
                    if *changes >= limit { return false; }
                }
                _ => {
                    let (mut old, mut new) = (Vec::new(), Vec::new());
                    entry_all(a, &mut old);
                    entry_all(b, &mut new);
                    if !extension_lists(&old, &new, eq, removable, limit, changes) { return false; }
                }
            }
        }
        true
    } else {
        let (mut a, mut b) = (Vec::new(), Vec::new());
        phm_all(old, &mut a);
        phm_all(new, &mut b);
        extension_lists(&a, &b, eq, removable, limit, changes)
    }
}

fn extension_lists<K, V>(a: &[(Ref<K>, Ref<V>)], b: &[(Ref<K>, Ref<V>)], eq: &impl Fn(Ref<K>, Ref<K>) -> bool, removable: &impl Fn(Ref<K>) -> bool, limit: usize, changes: &mut usize) -> bool {
    for &(k, _) in a {
        if b.iter().any(|&(k2, _)| eq(k2, k)) { continue; }
        if !removable(k) { return false; }
        *changes += 1;
        if *changes >= limit { return false; }
    }
    for &(k, v) in b {
        if a.iter().find(|&&(old, _)| eq(old, k)).is_some_and(|&(_, value)| value.same(v)) { continue; }
        *changes += 1;
        if *changes >= limit { return false; }
    }
    true
}

fn diff_lists<'a, 'b, K, V>(a: &[(Ref<'b, K>, Ref<'b, V>)], b: &[(Ref<'a, K>, Ref<'a, V>)], eq: &impl Fn(Ref<K>, Ref<K>) -> bool, out: &mut Vec<Change<'a, 'b, K, V>>, removed: &mut bool) {
    for &(k, v) in b {
        match a.iter().find(|&&(k2, _)| eq(k2, k)) {
            Some(&(_, w)) if w.same(v) => {}
            Some(&(_, w)) => out.push((k, v, Some(w))),
            None => out.push((k, v, None)),
        }
    }
    if a.iter().any(|&(k, _)| !b.iter().any(|&(k2, _)| eq(k2, k))) {
        *removed = true;
    }
}

/// Lookup in a map keyed by a metavariable or free variable ID (a one-field name wrapper).
pub(super) fn id_value<'a, V>(map: Ref<'a, PhmNode<lean_rt::views::Name, V>>, id: Ref<lean_rt::views::Name>) -> Option<Ref<'a, V>> {
    let hash = lean_rt::name::mix_hash(0, id.hash());
    let found: Result<_, std::convert::Infallible> = phm_find(map, hash, |other| Ok(id.eq(other)));
    let Ok(entry) = found;
    entry.map(|(_, v)| v)
}

#[cfg(test)]
mod tests {
    use super::*;

    struct ScalarKeys;
    impl Keys<Any> for ScalarKeys {
        type Error = std::convert::Infallible;
        fn hash(&mut self, key: Ref) -> Result<u64, Self::Error> { Ok((key.unbox() % 5) as u64) }
        fn equal(&mut self, a: Ref, b: Ref) -> Result<bool, Self::Error> { Ok(a.same(b)) }
    }

    type Map = PhmNode<Any, Any>;

    fn insert(root: Obj<Map>, hash: usize, key: usize, value: usize) -> Obj<Map> {
        let Ok(root) = phm_insert(&mut ScalarKeys, root, hash as u64, 1, Obj::scalar(key), Obj::scalar(value));
        root
    }

    #[test]
    fn bounded_extensions_match_complete_differences_across_collisions_and_shared_branches() {
        let empty = Obj::<Map>::entries(Obj::array_of((0..32).map(|_| null())));
        let mut maps = vec![empty.clone()];
        for mask in 1..32 {
            let mut root = empty.clone();
            for i in 0..25 {
                if mask & (1 << (i % 5)) != 0 { root = insert(root, i % 5, i, i + 1); }
            }
            maps.push(root.clone());
            maps.push(insert(root, 0, 0, mask + 100));
        }
        // Erasing can leave a reference to an empty node behind.
        let mut entries: Vec<Obj<Entry<Any, Any>>> = (0..32).map(|_| null()).collect();
        entries[0] = Obj::<Entry<Any, Any>>::ref_(empty.clone());
        maps.push(Obj::<Map>::entries(Obj::array_of(entries.into_iter())));
        let eq = |a: Ref, b: Ref| a.same(b);
        for old in &maps {
            for new in &maps {
                let mut full = Vec::new();
                let mut removed = false;
                phm_diff(Some(old.borrow()), new.borrow(), &eq, &mut full, &mut removed);
                for limit in [1, 2, 10, usize::MAX] {
                    let mut bounded = 0;
                    let fits = phm_extension(old.borrow(), new.borrow(), &eq, &|_| false, limit, &mut bounded);
                    assert_eq!(fits, !removed && full.len() < limit);
                    if fits { assert_eq!(bounded, full.len()); }
                }
            }
        }
    }
}
