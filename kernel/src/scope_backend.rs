//! Owned scope storage: hash-consed nodes, each with the metadata the
//! checker reads without walking it, and the scope engine's caches.
//! Interning hits are validated against the actual nodes.
use crate::{
    arena::Arena,
    expr_ast::Node,
    scope_store::{Shape, Store, StoreView},
    storage::Map,
    verified_cache::Cache,
    verified_interner::Interner,
    verified_metadata::max_free,
    verified_scope,
};
use std::sync::Arc;

/// The loose bound variables of every index from 64 on, as a bit set.
pub(crate) const ALL_VARIABLES: u64 = u64::MAX;

/// The index the next stored node gets, if the store has room. `u32::MAX` is
/// never a node index: the engine's tables key on pairs packed with
/// `u32::MAX` as the identity substitution, and the all-ones key marks their
/// empty slots.
fn next_index(len: usize) -> Option<u32> {
    u32::try_from(len).ok().filter(|&index| index != u32::MAX)
}

/// Which environment projection the evaluation key requires.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum KeySupport {
    #[default]
    Closed,
    Masked,
    Sparse,
}

impl KeySupport {
    fn classify(bound: u16, mask: u64) -> Self {
        if bound == 0 {
            Self::Closed
        } else if mask == ALL_VARIABLES {
            Self::Sparse
        } else {
            Self::Masked
        }
    }
}

/// What is known about a node without walking it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Meta {
    /// Exact support mask, or the full loose bound when `short_bound` is saturated.
    support_or_bound: u64,
    short_bound: u16,
    key_support: KeySupport,
    /// One more than the greatest local (0 when there is none).
    pub free: u32,
    /// Whether a sort or constant in it mentions a universe parameter.
    pub polymorphic: bool,
}

impl Meta {
    #[inline]
    pub(crate) fn new(loose: u64, mask: u64, free: u32, polymorphic: bool) -> Self {
        let (support_or_bound, short_bound) = if loose < u64::from(u16::MAX) {
            (mask, loose as u16)
        } else {
            // A variable this far out makes the 64-bit support mask inexact.
            assert_eq!(mask, ALL_VARIABLES);
            (loose, u16::MAX)
        };
        Self {
            support_or_bound,
            short_bound,
            key_support: KeySupport::classify(short_bound, mask),
            free,
            polymorphic,
        }
    }

    /// Metadata for an application or a binder. When both bounds fit in
    /// the short fields, their maximum and predecessor still fit there.
    #[inline]
    pub(crate) fn combine(self, body: Self, binder: bool, free: u32) -> Self {
        let polymorphic = self.polymorphic | body.polymorphic;
        if self.short_bound != u16::MAX && body.short_bound != u16::MAX {
            let right_mask = if binder {
                under(body.support_or_bound)
            } else {
                body.support_or_bound
            };
            let right_bound = body.short_bound.saturating_sub(u16::from(binder));
            let short_bound = self.short_bound.max(right_bound);
            let mask = self.support_or_bound | right_mask;
            return Self {
                short_bound,
                key_support: KeySupport::classify(short_bound, mask),
                support_or_bound: mask,
                free,
                polymorphic,
            };
        }
        let loose = if binder {
            verified_scope::binder_bound(self.loose(), body.loose())
        } else {
            verified_scope::scope_join(self.loose(), body.loose())
        };
        // At least one child has a wide bound, so its mask remains saturated
        // even if lowering the bound puts the parent in the short range.
        Self::new(loose, ALL_VARIABLES, free, polymorphic)
    }

    /// The second field is the exact projection mask when the tag is Masked.
    #[inline]
    pub(crate) fn key_support(self) -> (KeySupport, u64) {
        (self.key_support, self.support_or_bound)
    }

    /// The loose bound saturated at 65535. Comparisons with smaller bounds
    /// can use this field without decoding the support word.
    #[inline]
    pub(crate) fn short_bound(self) -> u16 {
        self.short_bound
    }

    /// One more than the greatest loose variable, or zero when closed.
    #[inline]
    pub(crate) fn loose(self) -> u64 {
        if self.short_bound == u16::MAX { self.support_or_bound } else { u64::from(self.short_bound) }
    }

    #[inline]
    pub(crate) fn mask(self) -> u64 {
        if self.short_bound == u16::MAX { ALL_VARIABLES } else { self.support_or_bound }
    }
}

pub(crate) struct Storage {
    pub nodes: Arena<Node>,
    pub meta: Arena<Meta>,
    pub hints: TermHints,
    pub free_names: Cache,
    pub subst_cache: Cache,
    pub abstract_cache: Cache,
    pub block_cache: Cache,
    pub values: Vec<u32>,
    pub base_len: usize,
}

/// Mutable hints store a 32-bit fingerprint and the newest node ID. Only
/// collisions need a link to an older candidate. The image's hints are its
/// index, read in place and shared by every fork.
#[derive(Default)]
pub(crate) struct TermHints {
    pub(crate) packed: Option<Arc<crate::hint_index::HintIndex>>,
    pub(crate) heads: Interner<u32>,
    pub(crate) previous: Interner<u32>,
}

impl TermHints {
    pub(crate) fn from_packed(packed: crate::hint_index::HintIndex) -> Self {
        Self { packed: Some(Arc::new(packed)), ..Self::default() }
    }

    fn insert(&mut self, tag: u32, id: u32) {
        if let Some(&older) = self.heads.get(&tag) {
            self.previous.insert(id, older);
        }
        self.heads.insert(tag, id);
    }

    /// Rewind visits removed nodes newest first, including unhinted imports.
    /// A removed key must disappear from the visible hint map.
    fn pop(&mut self, tag: u32, id: u32) -> bool {
        if self.heads.get(&tag) != Some(&id) {
            return true;
        }
        if let Some(&older) = self.previous.get(&id) {
            self.heads.insert(tag, older);
            self.previous.remove_exact(&id)
        } else {
            self.heads.remove_exact(&tag)
        }
    }

    fn fork(&self) -> Self {
        Self {
            packed: self.packed.clone(),
            heads: self.heads.fork(),
            previous: self.previous.fork(),
        }
    }

    fn fork_leased(&mut self) -> (Self, HintsLease) {
        let (heads, heads_lease) = self.heads.fork_leased();
        let (previous, previous_lease) = self.previous.fork_leased();
        (Self { packed: self.packed.clone(), heads, previous }, HintsLease { heads: heads_lease, previous: previous_lease })
    }

    fn retire(&mut self, lease: HintsLease) {
        self.heads.retire(lease.heads);
        self.previous.retire(lease.previous);
    }
}

/// The leases of a fork of the two hint interners.
#[must_use]
struct HintsLease {
    heads: crate::verified_interner::InternerLease,
    previous: crate::verified_interner::InternerLease,
}

/// The leases of a fork of a storage's four bases, which the storage counts until they are retired.
#[must_use]
pub(crate) struct StorageLease {
    nodes: crate::verified_arena::ArenaLease,
    meta: crate::verified_arena::ArenaLease,
    hints: HintsLease,
}

impl StoreView for Storage {}

fn union(a: u64, b: u64) -> u64 {
    if a == ALL_VARIABLES || b == ALL_VARIABLES {
        ALL_VARIABLES
    } else {
        a | b
    }
}

fn under(a: u64) -> u64 {
    if a == ALL_VARIABLES { a } else { a >> 1 }
}

pub(crate) fn is_rigid(node: &Node) -> bool {
    !matches!(
        node,
        Node::Bound(_)
            | Node::App(..)
            | Node::Lam(..)
            | Node::Pi(..)
            | Node::Let(..)
            | Node::Proj(..)
    )
}

pub(crate) fn make_node(shape: Shape) -> Option<Node> {
    match shape {
        Shape::Bound(i) => Some(Node::Bound(i)),
        Shape::App(a, b) => Some(Node::App(a, b)),
        Shape::Bind(true, a, b) => Some(Node::Lam(a, b)),
        Shape::Bind(false, a, b) => Some(Node::Pi(a, b)),
        Shape::Let(a, v, b) => Some(Node::Let(a, v, b)),
        Shape::Proj(n, i, a) => Some(Node::Proj(n, i, a)),
        Shape::Rigid(_) => None,
    }
}

impl Store for Storage {
    fn shape(&self, e: u32) -> Shape {
        crate::verified_metadata::shape(&self.nodes[e as usize], e)
    }
    fn bound(&self, e: u32) -> u64 {
        self.meta[e as usize].loose()
    }
    fn argument_count(&self) -> usize {
        self.values.len()
    }
    fn argument(&self, index: usize) -> u32 {
        self.values[index]
    }
    fn may_contain_atom(&self, e: u32, target: u32) -> bool {
        match self.nodes.try_get(target as usize) {
            Some(Node::Free(var)) => self.meta[e as usize].free > *var,
            _ => true,
        }
    }
    fn cached_subst(&self, e: u32, value: u32, depth: u32) -> Option<u32> {
        self.subst_cache.get(&(e, value, depth))
    }
    fn save_subst(&mut self, e: u32, value: u32, depth: u32, result: u32) {
        if self.subst_cache.len() > 1_000_000 {
            self.subst_cache.clear();
        }
        self.subst_cache.insert((e, value, depth), result);
    }
    fn cached_abstract(&self, e: u32, target: u32, depth: u32) -> Option<u32> {
        self.abstract_cache.get(&(e, target, depth))
    }
    fn save_abstract(&mut self, e: u32, target: u32, depth: u32, result: u32) {
        self.abstract_cache.insert((e, target, depth), result);
    }
    fn cached_block(&self, e: u32, depth: u32) -> Option<u32> {
        self.block_cache.get(&(e, 0, depth))
    }
    fn save_block(&mut self, e: u32, depth: u32, result: u32) {
        self.block_cache.insert((e, 0, depth), result);
    }
    fn intern(&mut self, shape: Shape) -> Option<u32> {
        if let Shape::Rigid(key) = shape {
            return match self.nodes.try_get(key as usize) {
                Some(node) if is_rigid(node) => Some(key),
                _ => None,
            };
        }
        let candidate = make_node(shape)?;
        // Non-rigid nodes inherit the disjunction of their child flags.
        self.node(candidate, false, true)
    }
}

impl Default for Storage {
    fn default() -> Self {
        Self {
            nodes: Arena::default(),
            meta: Arena::default(),
            hints: TermHints::default(),
            free_names: Cache::default(),
            subst_cache: Cache::default(),
            abstract_cache: Cache::default(),
            block_cache: Cache::default(),
            values: Vec::new(),
            base_len: 0,
        }
    }
}

impl Storage {
    pub(crate) fn set_arguments(&mut self, values: Vec<u32>) {
        if crate::verified_node_eq::same_indices(self.values.as_slice(), values.as_slice()) {
            return;
        }
        self.block_cache.clear();
        self.values = values;
    }
    pub(crate) fn single(&mut self, e: u32, value: u32, depth: u32) -> Option<u32> {
        crate::verified_scope_engine::subst(self, e, value, depth)
    }
    pub(crate) fn many(&mut self, e: u32, values: Vec<u32>) -> Option<u32> {
        if values.is_empty() || self.meta[e as usize].short_bound() == 0 {
            return Some(e);
        }
        if self.meta[e as usize].short_bound() == 1 {
            let value = values[values.len() - 1];
            return self.single(e, value, 0);
        }
        self.set_arguments(values);
        crate::verified_scope_engine::block(self, e, 0)
    }
    pub(crate) fn close(&mut self, e: u32, target: u32, depth: u32) -> Option<u32> {
        crate::verified_scope_engine::close_atom(self, e, target, depth)
    }
    pub(crate) fn free_variable(&mut self, var: u32) -> Option<u32> {
        if let Some(index) = self.free_names.get(&(var, 0, 0))
            && let Some(Node::Free(found)) = self.nodes.try_get(index as usize)
            && *found == var
        {
            return Some(index);
        }
        let free = var.checked_add(1)?;
        let index = next_index(self.nodes.len())?;
        self.nodes.push(Node::Free(var));
        self.meta.push(Meta { free, ..Meta::default() });
        self.free_names.insert((var, 0, 0), index);
        Some(index)
    }
    /// The metadata of a node with these children; `leaf` is whether a sort
    /// or constant mentions universe parameters.
    fn meta_of(&self, node: &Node, leaf: bool) -> Option<Meta> {
        let m = |e: &u32| self.meta[*e as usize];
        Some(match node {
            Node::Bound(i) => Meta::new(
                verified_scope::variable_bound(*i),
                if *i < 64 { 1 << i } else { ALL_VARIABLES },
                0,
                false,
            ),
            Node::App(a, b) => {
                let (a, b) = (m(a), m(b));
                a.combine(b, false, max_free(a.free, b.free))
            }
            Node::Lam(a, b) | Node::Pi(a, b) => {
                let (a, b) = (m(a), m(b));
                a.combine(b, true, max_free(a.free, b.free))
            }
            Node::Let(a, v, b) => {
                let (a, v, b) = (m(a), m(v), m(b));
                Meta::new(
                    verified_scope::let_bound(a.loose(), v.loose(), b.loose()),
                    union(union(a.mask(), v.mask()), under(b.mask())),
                    max_free(a.free, max_free(v.free, b.free)),
                    a.polymorphic || v.polymorphic || b.polymorphic,
                )
            }
            Node::Proj(_, _, a) => m(a),
            Node::Free(i) => Meta { free: i.checked_add(1)?, ..Meta::default() },
            Node::Sort(_) | Node::Const(..) => Meta {
                polymorphic: leaf,
                ..Meta::default()
            },
            Node::Nat(_) | Node::Str(_) => Meta::default(),
        })
    }
    fn matches_hint(&self, id: u32, node: &Node, leaf: bool) -> bool {
        let Some(old) = self.nodes.try_get(id as usize) else {
            return false;
        };
        crate::verified_node_eq::same(old, node) && (!leaf || self.meta[id as usize].polymorphic)
    }

    fn find_hinted(&self, hash: u64, include_base: bool, node: &Node, leaf: bool) -> Option<u32> {
        let tag = hash as u32;
        let mut next = if include_base {
            self.hints.heads.get(&tag)
        } else {
            self.hints.heads.get_local(&tag)
        };
        while let Some(&id) = next {
            if self.matches_hint(id, node, leaf) {
                return Some(id);
            }
            next = self.hints.previous.get(&id);
        }
        if !include_base {
            return None;
        }
        // The index's candidates of another whole fingerprint cannot equal the node: keeping only those of
        // `hash` tries the nodes a fingerprint-keyed table would, in its order.
        for id in self.hints.packed.as_ref()?.candidates(node, hash) {
            let Some(old) = self.nodes.try_get(id as usize) else { continue };
            if crate::verified_node_eq::fingerprint(old) == hash && self.matches_hint(id, node, leaf) {
                return Some(id);
            }
        }
        None
    }
    /// The node equal to `node`, appending it if there is none; `hints` is
    /// whether to look for an equal one and record it for later lookups.
    fn node(&mut self, node: Node, leaf: bool, use_hints: bool) -> Option<u32> {
        if let Node::Free(var) = &node {
            return self.free_variable(*var);
        }
        if !crate::verified_node_eq::children_before(&node, self.nodes.len()) {
            return None;
        }
        let hash = if use_hints {
            crate::verified_node_eq::fingerprint(&node)
        } else {
            0
        };
        if use_hints {
            let include_base = self.base_len == 0
                || crate::verified_node_eq::children_before(&node, self.base_len);
            if let Some(index) = self.find_hinted(hash, include_base, &node, leaf) {
                return Some(index);
            }
        }
        let index = next_index(self.nodes.len())?;
        let meta = self.meta_of(&node, leaf)?;
        self.nodes.push(node);
        self.meta.push(meta);
        if use_hints {
            self.hints.insert(hash as u32, index);
        }
        Some(index)
    }
    /// Append an imported compound node of stored children, with no lookup
    /// for an equal one.
    pub(crate) fn append(&mut self, node: Node, meta: Meta) -> u32 {
        let index = next_index(self.nodes.len()).expect("expression store exhausted");
        self.nodes.push(node);
        self.meta.push(meta);
        index
    }
    pub(crate) fn construct(&mut self, node: Node, levels: &Arena<crate::level_ast::Univ>) -> Option<u32> {
        if !crate::verified_leaf_scope::levels_before(&node, levels.len()) {
            return None;
        }
        let leaf = crate::verified_leaf_scope::parameters(&node, levels);
        self.node(node, leaf, true)
    }
    /// Intern a node whose universe references and leaf metadata were validated by the artifact reader.
    pub(crate) fn construct_artifact(&mut self, node: Node, polymorphic_leaf: bool) -> Option<u32> {
        self.node(node, polymorphic_leaf, true)
    }
    pub(crate) fn import(&mut self, node: Node, levels: &Arena<crate::level_ast::Univ>) -> Option<u32> {
        if !crate::verified_leaf_scope::levels_before(&node, levels.len()) {
            return None;
        }
        let leaf = crate::verified_leaf_scope::parameters(&node, levels);
        let hints = matches!(
            node,
            Node::Bound(_) | Node::Sort(_) | Node::Const(..) | Node::Nat(_) | Node::Str(_)
        );
        self.node(node, leaf, hints)
    }
    pub(crate) fn freeze(&mut self) -> bool {
        self.nodes.freeze()
            && self.meta.freeze()
            && self.hints.heads.freeze()
            && self.hints.previous.freeze()
    }
    /// A private fork of this owner's frozen storage, which it counts until `retire` takes the lease back.
    pub(crate) fn fork_leased(&mut self) -> (Self, StorageLease) {
        let (nodes, nodes_lease) = self.nodes.fork_leased();
        let (meta, meta_lease) = self.meta.fork_leased();
        let (hints, hints_lease) = self.hints.fork_leased();
        let fork = Self {
            nodes,
            meta,
            hints,
            free_names: self.free_names.fork(),
            subst_cache: Cache::default(),
            abstract_cache: Cache::default(),
            block_cache: Cache::default(),
            values: Vec::new(),
            base_len: self.nodes.len(),
        };
        (fork, StorageLease { nodes: nodes_lease, meta: meta_lease, hints: hints_lease })
    }
    /// Retire a fork whose family is gone.
    pub(crate) fn retire(&mut self, lease: StorageLease) {
        self.nodes.retire(lease.nodes);
        self.meta.retire(lease.meta);
        self.hints.retire(lease.hints);
    }
    /// A private fork of a private fork: a member of its family.
    pub fn fork(&self) -> Self {
        Self {
            nodes: self.nodes.fork(),
            meta: self.meta.fork(),
            hints: self.hints.fork(),
            free_names: self.free_names.fork(),
            subst_cache: Cache::default(),
            abstract_cache: Cache::default(),
            block_cache: Cache::default(),
            values: Vec::new(),
            base_len: self.nodes.len(),
        }
    }
    pub(crate) fn rewind(&mut self, length: usize) -> bool {
        self.subst_cache.release();
        self.abstract_cache.release();
        self.block_cache.release();
        self.values.clear();
        if self.base_len > 0 && length == self.base_len {
            if !self.nodes.truncate(length) || !self.meta.truncate(length) {
                return false;
            }
            self.hints.heads.clear_local();
            self.hints.previous.clear_local();
            self.free_names.retain_below(length);
            return true;
        }
        let Some(mut removed) = self.nodes.drain_from(length) else {
            return false;
        };
        if !self.meta.truncate(length) {
            return false;
        }
        self.free_names.retain_below(length);
        while let Some(node) = removed.pop() {
            let hash = crate::verified_node_eq::fingerprint(&node);
            let id = (length + removed.len()) as u32;
            if !self.hints.pop(hash as u32, id) {
                return false;
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rewind_hint_removal_rejects_an_exposed_base_entry() {
        let mut hints = TermHints::default();
        hints.insert(42, 1);
        let (frozen, lease) = hints.fork_leased();
        hints.insert(42, 2);

        assert!(hints.pop(42, 2));
        assert!(!hints.pop(42, 1));
        assert_eq!(frozen.heads.get(&42), Some(&1));
        drop(frozen);
        hints.retire(lease);
    }

    #[test]
    fn rewind_hint_removal_clears_an_owned_base_and_tail_binding() {
        let mut hints = TermHints::default();
        hints.insert(42, 1);
        let (frozen, lease) = hints.fork_leased();
        hints.insert(42, 2);
        drop(frozen);
        hints.retire(lease);

        assert!(hints.pop(42, 2));
        assert!(hints.pop(42, 1));
        assert!(hints.heads.get(&42).is_none());
    }

    /// The routing a lease changes: an owner whose fork has already gone, but whose lease is not yet retired, sends an
    /// eligible insert to the tail, where an unleased owner writes its base; the lookup is the same, and after the
    /// retirement and a freeze the base is written again.
    #[test]
    fn a_gone_but_unretired_fork_routes_inserts_to_the_tail() {
        let mut hints = TermHints::default();
        hints.insert(1, 10);
        let (fork, lease) = hints.fork_leased();
        drop(fork);
        hints.insert(2, 20);
        assert_eq!(hints.heads.get_local(&2), Some(&20));
        assert_eq!(hints.heads.get(&2), Some(&20));
        hints.retire(lease);
        assert!(hints.heads.freeze() && hints.previous.freeze());
        hints.insert(3, 30);
        assert_eq!(hints.heads.get_local(&3), None);
        assert_eq!(hints.heads.get(&3), Some(&30));
    }

    #[test]
    fn compact_metadata_preserves_large_bounds_and_conservative_masks() {
        assert_eq!(std::mem::size_of::<Meta>(), 16);
        for (bound, mask, expected) in [
            (0, 0, KeySupport::Closed),
            (0, ALL_VARIABLES, KeySupport::Closed),
            (5, 0b10010, KeySupport::Masked),
            (64, u64::MAX, KeySupport::Sparse),
            (1, ALL_VARIABLES, KeySupport::Sparse),
            (65_534, ALL_VARIABLES, KeySupport::Sparse),
            (65_535, ALL_VARIABLES, KeySupport::Sparse),
            (u64::from(u32::MAX) + 1, ALL_VARIABLES, KeySupport::Sparse),
        ] {
            let meta = Meta::new(bound, mask, u32::MAX, true);
            assert_eq!(meta.key_support().0, expected);
            if expected == KeySupport::Masked {
                assert_eq!(meta.key_support().1, mask);
            }
            assert_eq!(
                (meta.loose(), meta.mask(), meta.free, meta.polymorphic),
                (bound, mask, u32::MAX, true),
            );
        }
    }

    #[test]
    fn binder_lowers_wide_bound_into_short_range() {
        let domain = Meta::default();
        let wide = Meta::new(u64::from(u16::MAX), ALL_VARIABLES, 7, true);
        let body = domain.combine(wide, true, wide.free);
        assert_eq!(body.short_bound(), u16::MAX - 1);
        assert_eq!(body.loose(), u64::from(u16::MAX - 1));
        assert_eq!(body.mask(), ALL_VARIABLES);
        assert_eq!(body.key_support().0, KeySupport::Sparse);
        assert_eq!((body.free, body.polymorphic), (7, true));
    }

    #[test]
    fn same_node_with_different_parameter_flags_keeps_newest_eligible_id() {
        let mut store = Storage::default();
        let first = store.node(Node::Sort(0), false, true).unwrap();
        let checkpoint = store.nodes.len();
        let second = store.node(Node::Sort(0), true, true).unwrap();
        assert_ne!(first, second);
        assert_eq!(store.node(Node::Sort(0), false, true), Some(second));
        assert!(store.freeze());
        assert!(store.rewind(checkpoint));
        assert_eq!(store.node(Node::Sort(0), false, true), Some(first));
        assert_eq!(store.node(Node::Sort(0), true, true), Some(second));
    }
}
