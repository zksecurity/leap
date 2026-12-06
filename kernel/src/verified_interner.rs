//! Interning maps used as hints by the verified scope backend.
//! These contracts deliberately make no claim about custom-key hash semantics.
// Explicit matches avoid requiring closure contracts in the verification path.
#![allow(clippy::manual_map, clippy::question_mark)]
use rustc_hash::FxHashMap;
#[cfg(not(verus))]
use crate::storage::{Map, StableHash};
#[cfg(verus)]
use rustc_hash::FxHashMap as Map;
#[cfg(verus)]
use std::hash::Hash as StableHash;
use std::{hash::Hash, sync::Arc};
#[cfg(not(verus))]
use crate::verified_exclusive::arc_exclusive_mut;
#[cfg(verus)]
use crate::arc_exclusive_mut;
#[cfg(verus)]
use vstd::prelude::*;

#[cfg(not(verus))]
impl<K, V> crate::storage::PageCache for Interner<K, V> {
    type Record = (K, V);
    fn pages(&self) -> Option<&crate::storage::page_cache::Pages<Self::Record>> {
        self.base.pages()
    }
    fn pages_mut(&mut self) -> Option<&mut crate::storage::page_cache::Pages<Self::Record>> {
        self.base.pages_mut()
    }
}

#[cfg(not(verus))]
impl<K: Hash + Eq + StableHash, V> Interner<K, V> {
    pub(crate) fn from_base(base: Map<K, V>) -> Self {
        Self { base: Arc::new(base), tail: FxHashMap::default(), private: false, leases: 0 }
    }
    /// Whether forks of this owner are outstanding.
    pub(crate) fn leased(&self) -> bool {
        self.leases > 0
    }
    /// The interner's map, its tail merged into its base: `None` when the interner is a fork or forks of it are
    /// outstanding.
    pub(crate) fn frozen_map(&mut self) -> Option<Map<K, V>>
    where
        K: Copy,
        V: Clone,
    {
        if self.private || self.leases > 0 || !self.freeze() {
            return None;
        }
        Some((*self.base).clone())
    }
    pub(crate) fn entries(&self) -> Vec<(&K, &V)> {
        let mut entries = self.base.iter().filter(|(key,_)| !self.tail.contains_key(*key)).collect::<Vec<_>>();
        entries.extend(self.tail.iter());
        entries
    }
    pub fn allocation_counts(&self) -> (usize, usize, usize, usize) {
        (
            self.base.len(),
            self.base.capacity(),
            self.tail.len(),
            self.tail.capacity(),
        )
    }
}
verified_items! {
    /// `leases` counts the owner's outstanding forks: their families hold `base` until each lease is retired.
    pub struct Interner<K,V=u32> {base:Arc<Map<K,V>>,tail:FxHashMap<K,V>,private:bool,leases:usize}
}
verified_items! {
    /// A fork of an interner's base, which its owner counts until the lease is retired.
    #[must_use]
    pub(crate) struct InternerLease {held:()}
}
#[cfg(verus)]
verus! {
    impl<K,V> Interner<K,V> {
        pub closed spec fn frozen(&self) -> bool {self.tail@.is_empty()}
        pub closed spec fn is_private(&self) -> bool {self.private}
        pub closed spec fn lease_count(&self) -> usize {self.leases}
        // The binding of `key` an interner shows: its tail's, else its base's.
        pub closed spec fn lookup(&self,key:K) -> Option<V> {
            if self.tail@.contains_key(key) {Some(self.tail@[key])}
            else if self.base@.contains_key(key) {Some(self.base@[key])}
            else {None}
        }
        // The hash maps behave as maps: vstd's premise for their specifications, a premise of each contract that uses it.
        pub open spec fn maps() -> bool {(vstd::std_specs::hash::obeys_key_model::<K>() && vstd::std_specs::hash::builds_valid_hashers::<rustc_hash::FxBuildHasher>())}
    }
}
verified_impl! {
    [impl<K,V> Default for Interner<K,V>] {
        fn default() -> (result:Self)
        [ensures result.frozen(),!result.is_private(),result.lease_count()==0,]
        {Self {base:Arc::new(Map::default()),tail:FxHashMap::default(),private:false,leases:0}}
    }
}
verified_impl! {
    [impl<K:Hash+Eq+StableHash+Clone,V> Interner<K,V>] {
        pub fn get(&self,key:&K) -> (result:Option<&V>)
        [ensures Self::maps() ==> match result {Some(v) => self.lookup(*key)==Some(*v), None => self.lookup(*key) is None},]
        {
            if let Some(value)=self.tail.get(key) {Some(value)}
            else {self.base.get(key)}
        }
        pub fn get_local(&self,key:&K) -> (result:Option<&V>)
        []
        {self.tail.get(key)}
        pub fn clear_local(&mut self) -> (_done:())
        [ensures final(self).frozen(),final(self).is_private()==old(self).is_private(),
            final(self).lease_count()==old(self).lease_count(),]
        {if self.tail.capacity()<=16384 {self.tail.clear();} else {self.tail=FxHashMap::default();}}
        // While forks are outstanding, or the tail is already in use, a key goes to the tail.
        pub fn insert(&mut self,key:K,value:V) -> (_done:())
        [ensures final(self).is_private()==old(self).is_private(),final(self).lease_count()==old(self).lease_count(),
            Self::maps() ==> final(self).lookup(key)==Some(value),
            Self::maps() ==> forall|k:K| k!=key ==> #[trigger] final(self).lookup(k)==old(self).lookup(k),]
        {
            #[cfg(feature = "diagnostic")]
            if !self.private && self.tail.is_empty() && self.leases>0 {crate::diagnostic::leased_insert(Arc::strong_count(&self.base)>1);}
            if self.private || !self.tail.is_empty() || self.leases>0 {self.tail.insert(key,value);}
            else {
                proof! { assert(!self.private && self.leases==0); }
                arc_exclusive_mut(&mut self.base).insert(key,value);
            }
        }
        pub fn remove(&mut self,key:&K) -> (result:bool)
        [ensures final(self).is_private()==old(self).is_private(),final(self).lease_count()==old(self).lease_count(),
            Self::maps() ==> forall|k:K| k!=*key ==> #[trigger] final(self).lookup(k)==old(self).lookup(k),
            Self::maps() && !result ==> final(self).lookup(*key)==old(self).lookup(*key),]
        {
            if self.tail.remove(key).is_some() {true}
            else if self.private || self.leases>0 {false}
            else {
                proof! { assert(!self.private && self.leases==0); }
                arc_exclusive_mut(&mut self.base).remove(key);
                true
            }
        }
        // Remove both bindings when the base is the owner's alone. Otherwise only a
        // tail-only key can be removed while preserving the inherited base.
        pub fn remove_exact(&mut self,key:&K) -> (result:bool)
        [ensures final(self).is_private()==old(self).is_private(),final(self).lease_count()==old(self).lease_count(),
            Self::maps() ==> forall|k:K| k!=*key ==> #[trigger] final(self).lookup(k)==old(self).lookup(k),
            Self::maps() && result ==> final(self).lookup(*key) is None,
            Self::maps() && !result ==> final(self).lookup(*key)==old(self).lookup(*key),]
        {
            if !self.private && self.leases==0 {
                self.tail.remove(key);
                proof! { assert(!self.private && self.leases==0); }
                arc_exclusive_mut(&mut self.base).remove(key);
                return true;
            }
            if self.base.get(key).is_some() {false}
            else {self.tail.remove(key).is_some()}
        }
        // A private fork of a private fork: a member of that fork's family.
        pub fn fork(&self) -> (result:Self)
        [requires self.frozen(),self.is_private(),ensures result.frozen(),result.is_private(),result.lease_count()==0,]
        {
            assert!(self.tail.is_empty() && self.private);
            Self {base:self.base.clone(),tail:FxHashMap::default(),private:true,leases:0}
        }
        // A private fork of this owner's frozen interner, counted until `retire` takes its lease back.
        pub(crate) fn fork_leased(&mut self) -> (result:(Self,InternerLease))
        [requires self.frozen(),!self.is_private(),self.lease_count()<usize::MAX,
         ensures final(self).frozen(),!final(self).is_private(),final(self).lease_count()==old(self).lease_count()+1,
             result.0.frozen(),result.0.is_private(),result.0.lease_count()==0,]
        {
            assert!(self.tail.is_empty() && !self.private && self.leases<usize::MAX);
            self.leases=self.leases+1;
            (Self {base:self.base.clone(),tail:FxHashMap::default(),private:true,leases:0},InternerLease {held:()})
        }
        // Retire a fork of this owner whose family is gone.
        pub(crate) fn retire(&mut self,lease:InternerLease) -> (_done:())
        [requires self.lease_count()>0,
         ensures final(self).is_private()==old(self).is_private(),final(self).lease_count()==old(self).lease_count()-1,]
        {
            let InternerLease {held:()}=lease;
            assert!(self.leases>0);
            self.leases=self.leases-1;
        }
    }
}
verified_impl! {
    [impl<K:Hash+Eq+StableHash+Copy,V:Clone> Interner<K,V>] {
        pub fn freeze(&mut self) -> (result:bool)
        [ensures result ==> final(self).frozen(),final(self).is_private()==old(self).is_private(),
            final(self).lease_count()==old(self).lease_count(),
            (!old(self).is_private() && old(self).lease_count()==0) ==> result,]
        {
            if self.tail.is_empty() {return true;}
            if self.private || self.leases>0 {return false;}
            #[cfg(feature = "diagnostic")]
            crate::diagnostic::merged(self.tail.len());
            proof! { assert(!self.private && self.leases==0); }
            {
                let base=arc_exclusive_mut(&mut self.base);
                let mut remaining=self.tail.len();
                let mut entries=self.tail.iter();
                verified_while! {(remaining>0) [decreases remaining,] {
                    if let Some((key,value))=entries.next() {base.insert(*key,value.clone());} else {break;}
                    remaining-=1;
                }}
            }
            self.tail=FxHashMap::default();
            true
        }
    }
}
