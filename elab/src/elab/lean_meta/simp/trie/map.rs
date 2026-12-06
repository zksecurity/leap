//! The simp trie root's `PersistentHashMap.alterAux` specialization.
#![deny(unsafe_code)]
use super::*;
use lean_rt::views::{PhmEntry, PhmEntryMut, PhmEntryView, PhmNode, PhmNodeMut, PhmNodeView, MetaSimpEntryMut, MetaSimpEntryView, SimpOriginView, SimpOriginMut};
use crate::elab::lean_meta::phm::{self, Keys};
use std::convert::Infallible;

type Entry<K, V> = PhmEntry<K, V, PhmNode<K, V>>;

fn empty<K, V>() -> Obj<PhmNode<K, V>> {
    Obj::<PhmNode<K, V>>::entries(Obj::array_of((0..32).map(|_| Obj::<Entry<K, V>>::null())))
}

trait MapKey {
    type Key;
    fn eq_key(a: Ref<Self::Key>, b: Ref<Self::Key>) -> bool;
    fn hash_key(a: Ref<Self::Key>) -> u64;
}

impl<M: MapKey> Keys<M::Key> for M {
    type Error = Infallible;
    fn equal(&mut self, a: Ref<M::Key>, b: Ref<M::Key>) -> Result<bool, Infallible> { Ok(M::eq_key(a, b)) }
    fn hash(&mut self, a: Ref<M::Key>) -> Result<u64, Infallible> { Ok(M::hash_key(a)) }
}

struct DiscrKeyKey;
impl MapKey for DiscrKeyKey {
    type Key = lean::DiscrKey;
    fn eq_key(a: Ref<Self::Key>, b: Ref<Self::Key>) -> bool {
        a.same(b) || (!key_lt_typed(a, b) && !key_lt_typed(b, a))
    }
    fn hash_key(a: Ref<Self::Key>) -> u64 {
        use lean_rt::name::mix_hash;
        use lean_rt::views::{DiscrKeyView, LiteralView};
        match a.view() {
            DiscrKeyView::Star => 7883,
            DiscrKeyView::Other => 2411,
            DiscrKeyView::Arrow => 17,
            DiscrKeyView::Lit(k) => mix_hash(1879, match k.field0().view() {
                LiteralView::NatVal(n) => n.val().to_u64_wrapping(),
                LiteralView::StrVal(s) => lean_rt::name::string_hash(s.val().bytes()),
            }),
            DiscrKeyView::Fvar(k) => mix_hash(3541, mix_hash(mix_hash(0, k.field0().hash()), k.field1().to_u64_wrapping())),
            DiscrKeyView::Const(k) => mix_hash(5237, mix_hash(k.field0().hash(), k.field1().to_u64_wrapping())),
            DiscrKeyView::Proj(k) => mix_hash(k.field2().to_u64_wrapping(), mix_hash(k.field0().hash(), k.field1().to_u64_wrapping())),
        }
    }
}

struct NameKey;
impl MapKey for NameKey {
    type Key = lean::Name;
    fn eq_key(a: Ref<Self::Key>, b: Ref<Self::Key>) -> bool { a.eq(b) }
    fn hash_key(a: Ref<Self::Key>) -> u64 { a.hash() }
}

struct OriginKey;
impl OriginKey {
    fn name(origin: Ref<lean::SimpOrigin>) -> Ref<lean::Name> {
        match origin.view() {
            SimpOriginView::Decl(v) => v.decl_name(),
            SimpOriginView::Fvar(v) => v.fvar_id(),
            SimpOriginView::Stx(v) => v.id(),
            SimpOriginView::Other(v) => v.name(),
        }
    }
}
impl MapKey for OriginKey {
    type Key = lean::SimpOrigin;
    fn eq_key(a: Ref<Self::Key>, b: Ref<Self::Key>) -> bool {
        let (a_decl, b_decl) = (matches!(a.view(), SimpOriginView::Decl(_)), matches!(b.view(), SimpOriginView::Decl(_)));
        if a_decl != b_decl || !Self::name(a).eq(Self::name(b)) { return false; }
        match (a.view(), b.view()) {
            (SimpOriginView::Decl(a), SimpOriginView::Decl(b)) => a.inv() == b.inv(),
            _ => true,
        }
    }
    fn hash_key(a: Ref<Self::Key>) -> u64 {
        let h = Self::name(a).hash();
        match a.view() {
            SimpOriginView::Decl(v) => lean_rt::name::mix_hash(h, if v.inv() == 0 { 13 } else { 11 }),
            _ => h,
        }
    }
}

/// Whether a simp set's `lemmaNames` holds `origin`, as `PHashSet.contains` finds it.
pub(in crate::elab::lean_meta) fn origin_in(names: Ref<lean::PersistentHashMap<lean::SimpOrigin, Any>>, origin: Ref<lean::SimpOrigin>) -> bool {
    phm::phm_find(names, OriginKey::hash_key(origin), |k| Ok::<_, Infallible>(OriginKey::eq_key(k, origin)))
        .unwrap_or_else(|never| match never {}).is_some()
}

/// Whether two discrimination keys are equal, as the root map compares them.
pub(in crate::elab::lean_meta) fn same_key(a: Ref<lean::DiscrKey>, b: Ref<lean::DiscrKey>) -> bool { DiscrKeyKey::eq_key(a, b) }

/// The borrowed trie at a discrimination key in a persistent root map.
pub(in crate::elab::lean_meta) fn find_typed<'a, T>(root: Ref<'a, lean::DiscrTree<T>>, key: Ref<lean::DiscrKey>) -> Option<Ref<'a, DiscrTrie<T>>> {
    phm::phm_find(root, DiscrKeyKey::hash_key(key), |other| Ok::<_, Infallible>(DiscrKeyKey::eq_key(key, other)))
        .unwrap_or_else(|never| match never {}).map(|(_, value)| value)
}

fn unary<K, V>(node: Ref<PhmNode<K, V>>) -> Option<(Ref<K>, Ref<V>)> {
    match node.view() {
        PhmNodeView::Collision(c) => (c.ks().len() == 1).then(|| (c.ks().get(0).expect("a key"), c.vs().get(0).expect("a value"))),
        PhmNodeView::Entries(e) => {
            let mut found = None;
            for entry in e.es().iter() {
                match entry.view() {
                    PhmEntryView::Null => {}
                    PhmEntryView::Ref(_) => return None,
                    PhmEntryView::Entry(v) => {
                        if found.is_some() { return None; }
                        found = Some((v.key(), v.val()));
                    }
                }
            }
            found
        }
    }
}

/// The subtree under a value's first key with the value inserted, into `child`, the one there before if any: a [`lazy`]
/// subtree with the value appended where the trie defers, else built as Lean's `insertAux` and `createNodes` do.
fn grow<C: Core, V: Value>(rt: &mut Rt<H<C>>, keys: Ref<Array<lean::DiscrKey>>, value: Ref<V::Lean>, child: Option<Obj<DiscrTrie<V::Lean>>>) -> R<Obj<DiscrTrie<V::Lean>>> {
    if V::LAZY && V::defers(rt, child.as_ref().map(|c| c.borrow())) {
        return V::defer(rt, child, keys, value);
    }
    match child {
        Some(child) => insert::<C, V>(rt, keys, value, 1, child),
        None => Ok(create::<C, V>(rt, keys, value, 1)),
    }
}

/// The callback's trie update. A collision hit moves its key to the end, as Lean's `alterAux` does.
fn alter<C: Core, V: Value>(rt: &mut Rt<H<C>>, keys: Ref<Array<lean::DiscrKey>>, value: Ref<V::Lean>, node: Obj<lean::DiscrTree<V::Lean>>, hash: u64, depth: u64, key: Ref<lean::DiscrKey>) -> R<Obj<lean::DiscrTree<V::Lean>>> {
    if let PhmNodeView::Collision(c) = node.borrow().view() {
        let found = c.ks().iter().position(|old| DiscrKeyKey::eq_key(key, old));
        if let Some(j) = found {
            let PhmNodeMut::Collision(mut c) = node.into_mut() else { unreachable!("a collision") };
            let (ks, vs) = (c.replace_ks(Obj::empty()), c.replace_vs(Obj::empty()));
            let (ks, old_key) = ks.remove(j);
            let (vs, child) = vs.remove(j);
            drop(old_key);
            let child = grow::<C, V>(rt, keys, value, Some(child))?;
            c.set_ks(ks.push(key.to_owned()));
            c.set_vs(vs.push(child));
            return Ok(c.into_obj());
        }
        let child = grow::<C, V>(rt, keys, value, None)?;
        return Ok(phm::phm_insert(&mut DiscrKeyKey, node, hash, depth, key.to_owned(), child)
            .unwrap_or_else(|never| match never {}));
    }
    let PhmNodeMut::Entries(n) = node.into_mut() else { unreachable!("entries") };
    let j = (hash & 31) as usize;
    n.try_update_es(|entries| entries.try_update(j, |entry| Ok(match entry.into_mut() {
        PhmEntryMut::Null => Obj::<Entry<lean::DiscrKey, DiscrTrie<V::Lean>>>::entry(key.to_owned(), grow::<C, V>(rt, keys, value, None)?),
        PhmEntryMut::Entry(e) => {
            let PhmEntryView::Entry(old) = e.get().view() else { unreachable!("an entry") };
            if DiscrKeyKey::eq_key(key, old.key()) {
                let mut e = e.try_update_val(|child| grow::<C, V>(rt, keys, value, Some(child)))?;
                e.set_key(key.to_owned());
                e.into_obj()
            } else {
                let (old_key, child) = (old.key().to_owned(), old.val().to_owned());
                drop(e);
                Obj::<Entry<lean::DiscrKey, DiscrTrie<V::Lean>>>::ref_(Obj::<PhmNode<lean::DiscrKey, DiscrTrie<V::Lean>>>::collision(
                    Obj::array_of([old_key, key.to_owned()].into_iter()),
                    Obj::array_of([child, grow::<C, V>(rt, keys, value, None)?].into_iter())))
            }
        }
        PhmEntryMut::Ref(r) => {
            let r = r.try_update_node(|node| alter::<C, V>(rt, keys, value, node, hash >> 5, depth + 1, key))?;
            let PhmEntryView::Ref(updated) = r.get().view() else { unreachable!("a reference entry") };
            let promoted = unary(updated.node()).map(|(k, v)| Obj::<Entry<lean::DiscrKey, DiscrTrie<V::Lean>>>::entry(k.to_owned(), v.to_owned()));
            promoted.unwrap_or_else(|| r.into_obj())
        }
    }))).map(|n| n.into_obj())
}

macro_rules! alter_prim {
    ($name:ident, $value:ty, $marker:ty, $sig:ident) => {
        lean_rt::prim! {
            /// `PersistentHashMap.alterAux`, specialized to this trie value type.
            fn $name[C: Core](rt: H<C>) for lean_rt::overrides::$sig => (keys, value, node, hash, depth, key) -> Obj<lean::DiscrTree<$value>> {
                alter::<C, $marker>(rt, keys, value.borrow(), node, hash as u64, depth as u64, key.borrow())
            }
        }
    };
}
alter_prim!(alter_theorem, lean::MetaSimpTheorem, SimpTheorem, DiscrTreeAlterSimpTheorem);
alter_prim!(alter_simproc, lean::MetaSimpSimprocEntry, Simproc, DiscrTreeAlterSimproc);
alter_prim!(alter_instance, lean::MetaInstanceEntry, InstanceEntry, DiscrTreeAlterInstance);

lean_rt::prim! {
    /// Register the simproc name, clear its erasure, and update its trie.
    fn add_simproc[C: Core](rt: H<C>) for lean_rt::overrides::SimpSimprocsAddCore => (state, keys, name, post, proc) -> Obj<lean::MetaSimpSimprocs> {
        let mut state = state.into_mut();
        let hash = NameKey::hash_key(name.borrow());
        state.update_simproc_names(|names| phm::phm_insert(&mut NameKey, names, hash, 1, name.clone(), Obj::scalar(0))
            .unwrap_or_else(|never| match never {}));
        state.update_erased(|erased| phm::phm_erase(&mut NameKey, erased, hash, name.borrow())
            .unwrap_or_else(|never| match never {}));
        let olean = Obj::<lean::MetaSimpSimprocOLeanEntry>::new(name, post, keys);
        let entry = Obj::<lean::MetaSimpSimprocEntry>::new(olean, proc);
        let keys = entry.borrow().to_simproc_o_lean_entry().keys();
        let add = |root| if let Some(key) = keys.get(0) {
            alter::<C, Simproc>(rt, keys, entry.borrow(), root, DiscrKeyKey::hash_key(key), 1, key)
        } else {
            eprintln!("PANIC: invalid key sequence");
            Ok(empty())
        };
        let state = if post { state.try_update_post(add)? } else { state.try_update_pre(add)? };
        Ok(state.into_obj())
    }
}

fn add_theorem_in<C: Core>(rt: &mut Rt<H<C>>, mut state: Obj<lean::MetaSimpTheorems>, theorem: Obj<lean::MetaSimpTheorem>) -> R<Obj<lean::MetaSimpTheorems>> {
        let origin = theorem.borrow().origin();
        if let SimpOriginView::Decl(decl) = origin.view() {
            let converse = origin.to_owned().into_mut();
            let SimpOriginMut::Decl(mut converse) = converse else { unreachable!("a declaration origin") };
            converse.set_inv(decl.inv() ^ 1);
            let converse = converse.into_obj();
            let names = state.borrow().lemma_names();
            let hash = OriginKey::hash_key(converse.borrow());
            if phm::phm_find(names, hash, |k| Ok::<_, Infallible>(OriginKey::eq_key(k, converse.borrow())))
                .unwrap_or_else(|never| match never {}).is_some() {
                let f = rt.typed_fn(rt.find_str("Lean.Meta.SimpTheorems.eraseCore").expect("simp erasure"));
                state = rt.call_fn(f, (state, converse))?;
            }
        }
        let state = state.into_mut();
        let which = theorem.borrow().post();
        let keys = theorem.borrow().keys();
        let add = |root| if let Some(key) = keys.get(0) {
            alter::<C, SimpTheorem>(rt, keys, theorem.borrow(), root, DiscrKeyKey::hash_key(key), 1, key)
        } else {
            eprintln!("PANIC: invalid key sequence");
            Ok(empty())
        };
        let mut state = if which { state.try_update_post(add)? } else { state.try_update_pre(add)? };
        let hash = OriginKey::hash_key(origin);
        state.update_lemma_names(|names| phm::phm_insert(&mut OriginKey, names, hash, 1, origin.to_owned(), Obj::scalar(0))
            .unwrap_or_else(|never| match never {}));
        Ok(state.into_obj())
}

lean_rt::prim! {
    /// Erase a converse theorem, update its trie, and register its origin.
    fn add_theorem[C: Core](rt: H<C>) for lean_rt::overrides::SimpTheoremsAddSimpTheorem => (state, theorem) -> Obj<lean::MetaSimpTheorems> {
        add_theorem_in(rt, state, theorem)
    }
}

lean_rt::prim! {
    /// Update the theorem trie, unfold set, or equation-name map.
    fn add_entry[C: Core](rt: H<C>) for lean_rt::overrides::SimpTheoremsAddSimpEntry => (state, entry) -> Obj<lean::MetaSimpTheorems> {
        match entry.into_mut() {
            MetaSimpEntryMut::Thm(e) => {
                let MetaSimpEntryView::Thm(thm) = e.get().view() else { unreachable!("a theorem entry") };
                let theorem = thm.field0().to_owned();
                drop(e);
                add_theorem_in(rt, state, theorem)
            }
            MetaSimpEntryMut::ToUnfold(e) => {
                let MetaSimpEntryView::ToUnfold(unfold) = e.get().view() else { unreachable!("an unfold entry") };
                let name = unfold.field0().to_owned();
                drop(e);
                let mut s = state.into_mut();
                let hash = name.borrow().hash();
                s.update_to_unfold(|old| phm::phm_insert(&mut NameKey, old, hash, 1, name, Obj::scalar(0))
                    .unwrap_or_else(|never| match never {}));
                Ok(s.into_obj())
            }
            MetaSimpEntryMut::ToUnfoldThms(e) => {
                let MetaSimpEntryView::ToUnfoldThms(unfold) = e.get().view() else { unreachable!("an unfold-theorems entry") };
                let (name, names) = (unfold.field0().to_owned(), unfold.field1().to_owned());
                drop(e);
                let mut s = state.into_mut();
                let hash = name.borrow().hash();
                s.update_to_unfold_thms(|old| phm::phm_insert(&mut NameKey, old, hash, 1, name, names)
                    .unwrap_or_else(|never| match never {}));
                Ok(s.into_obj())
            }
        }
    }
}

lean_rt::prim! {
    /// Insert the instance in the trie and register and unerase a global name.
    fn add_instance[C: Core](rt: H<C>) for lean_rt::overrides::AddInstanceEntry => (state, entry) -> Obj<lean::MetaInstances> {
        let state = state.into_mut();
        let keys = entry.borrow().keys();
        let mut state = state.try_update_discr_tree(|root| if let Some(key) = keys.get(0) {
            alter::<C, InstanceEntry>(rt, keys, entry.borrow(), root, DiscrKeyKey::hash_key(key), 1, key)
        } else {
            eprintln!("PANIC: invalid key sequence");
            Ok(empty())
        })?;
        if let Some(name) = entry.borrow().global_name().get() {
            let hash = name.hash();
            state.update_instance_names(|names| phm::phm_insert(&mut NameKey, names, hash, 1, name.to_owned(), entry.clone())
                .unwrap_or_else(|never| match never {}));
            state.update_erased(|erased| phm::phm_erase(&mut NameKey, erased, hash, name)
                .unwrap_or_else(|never| match never {}));
        }
        Ok(state.into_obj())
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(add_instance::<C>());
    rt.over_sig(add_simproc::<C>());
    rt.over_sig(alter_instance::<C>());
    rt.over_sig(alter_theorem::<C>());
    rt.over_sig(alter_simproc::<C>());
    rt.over_sig(add_theorem::<C>());
    rt.over_sig(add_entry::<C>());
}

#[cfg(test)]
#[allow(unsafe_code)]
mod tests;
