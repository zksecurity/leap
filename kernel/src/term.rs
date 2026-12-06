#[path = "scope_adapter.rs"]
mod scope_adapter;

use crate::arena::{Arena, Interner};
use rustc_hash::FxHashMap;

pub type Expr = u32;
pub(crate) use crate::scope_backend::{ALL_VARIABLES, Meta};
pub type Level = u32;
pub type Name = u32;

pub use crate::level_ast::Univ;

impl crate::storage::StableHash for Univ {
    fn stable_hash(&self) -> u32 {
        crate::storage::words_hash(&level_record(*self))
    }
}
pub(crate) fn level_record(level: Univ) -> [u32; 3] {
    match level {
        Univ::Zero => [0, 0, 0],
        Univ::Param(p) => [1, p, 0],
        Univ::Succ(a) => [2, a, 0],
        Univ::Max(a, b) => [3, a, b],
        Univ::IMax(a, b) => [4, a, b],
    }
}

#[cfg(kani)]
mod symbolic_verification {
    use super::*;

    #[kani::proof]
    #[kani::unwind(16)]
    fn substitution_under_one_binder() {
        let i = u32::from(kani::any::<u16>());
        let j = u32::from(kani::any::<u16>());
        kani::assume(i < 4 && j < 4);
        let mut terms = Terms::new();
        let sort = terms.node(Node::Sort(0));
        let variable = terms.node(Node::Bound(i));
        let body = terms.node(Node::Lam(sort, variable));
        let value = terms.node(Node::Bound(j));
        let result = terms.subst(body, value);
        let expected_index = match i {
            0 => 0,
            1 => j + 1,
            _ => i - 1,
        };
        let expected_variable = terms.node(Node::Bound(expected_index));
        let expected = terms.node(Node::Lam(sort, expected_variable));
        assert_eq!(result, expected);
    }
}
pub use crate::expr_ast::Node;

macro_rules! literal_support_names {
    ([$($nat:literal),+], [$($string:literal),+]) => {
        /// Global names used by natural literal expansion and dependency validation.
        pub(crate) const NAT_LITERAL_NAMES: [&str; 3] = [$($nat),+];
        /// Global names used by string literal expansion and dependency validation.
        pub(crate) const STRING_LITERAL_NAMES: [&str; 10] = [$($string,)+ $($nat),+];

        pub(crate) fn literal_support_name(name: &str) -> bool {
            matches!(name, $($nat)|+ $(| $string)+)
        }
    };
}

literal_support_names!(
    ["Nat", "Nat.zero", "Nat.succ"],
    ["String", "String.ofList", "Char", "Char.ofNat", "List", "List.nil", "List.cons"]
);

#[derive(Default)]
pub(crate) struct Terms {
    pub(crate) scope: crate::scope_backend::Storage,
    pub u: Universes,
    instantiated: FxHashMap<Expr, Expr>,
    instance_params: Vec<Name>,
    instance_levels: Vec<Level>,
}
impl std::ops::Deref for Terms {
    type Target = crate::scope_backend::Storage;
    fn deref(&self) -> &Self::Target {
        &self.scope
    }
}
impl std::ops::DerefMut for Terms {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.scope
    }
}
/// The frozen prefix of a term fork, held apart from the fork so that
/// readers can index it directly while the fork itself is borrowed mutably.
/// The prefix cannot change while it is held, so new nodes go to the fork's
/// private suffix. A view is a member of its fork's family, so it is taken only
/// from a fork and dropped before it. The empty view reads everything through
/// the store.
#[derive(Default)]
pub(crate) struct Frozen {
    nodes: std::sync::Arc<crate::storage::Base<Node>>,
    meta: std::sync::Arc<crate::storage::Base<Meta>>,
}
impl Frozen {
    pub(crate) fn nodes(&self) -> &crate::storage::Base<Node> {
        &self.nodes
    }
    pub(crate) fn meta(&self) -> &crate::storage::Base<Meta> {
        &self.meta
    }
}
/// The leases of a fork of a term store's six bases, which the store counts until they are retired.
#[must_use]
pub(crate) struct TermsLease {
    scope: crate::scope_backend::StorageLease,
    levels: crate::verified_arena::ArenaLease,
    map: crate::verified_interner::InternerLease,
}
impl Terms {
    /// The frozen prefix of this fork, read while the fork is lent mutably (`check::check_declaration`).
    pub(crate) fn frozen(&self) -> Frozen {
        Frozen {
            nodes: self.scope.nodes.shared_base(),
            meta: self.scope.meta.shared_base(),
        }
    }
    /// Whether forks of this store are outstanding.
    pub(crate) fn leased(&self) -> bool {
        self.scope.nodes.leased()
    }
    /// The frozen node prefix, lent for the duration of a borrow.
    pub(crate) fn base_nodes(&self) -> &crate::storage::Base<Node> {
        self.scope.nodes.base()
    }
    pub(crate) fn new() -> Self {
        Self::default()
    }
    /// A private fork of this owner's frozen store, which it counts until `retire` takes the lease back.
    pub(crate) fn fork_leased(&mut self) -> (Self, TermsLease) {
        let (scope, scope_lease) = self.scope.fork_leased();
        let (u, (levels, map)) = self.u.fork_leased();
        let fork = Self {
            scope,
            u,
            instantiated: FxHashMap::default(),
            instance_params: Vec::new(),
            instance_levels: Vec::new(),
        };
        (fork, TermsLease { scope: scope_lease, levels, map })
    }
    /// Retire a fork whose family is gone: the fork and everything taken from it.
    pub(crate) fn retire(&mut self, lease: TermsLease) {
        self.scope.retire(lease.scope);
        self.u.retire(lease.levels, lease.map);
    }
    /// A private fork of a private fork: a member of its family.
    pub(crate) fn fork(&self) -> Self {
        Self {
            scope: self.scope.fork(),
            u: self.u.fork(),
            instantiated: FxHashMap::default(),
            instance_params: Vec::new(),
            instance_levels: Vec::new(),
        }
    }
    pub(crate) fn freeze(&mut self) {
        assert!(self.scope.freeze(), "cannot freeze expression storage");
        self.u.freeze();
    }
    pub(crate) fn checkpoint(&self) -> (usize, usize) {
        (self.nodes.len(), self.u.levels.len())
    }
    pub(crate) fn rewind(&mut self, (nodes, levels): (usize, usize)) {
        self.rewind_nodes(nodes);
        self.u.rewind(levels);
    }
    /// Rewind the expressions to the first `nodes`, keeping every level.
    pub(crate) fn rewind_nodes(&mut self, nodes: usize) {
        self.instantiated.clear();
        self.instance_params.clear();
        self.instance_levels.clear();
        assert!(self.scope.rewind(nodes), "cannot rewind expression storage");
    }

    pub(crate) fn node(&mut self, n: Node) -> Expr {
        self.scope
            .construct(n, &self.u.levels)
            .expect("expression construction exhausted its representation or used an invalid child")
    }
    pub(crate) fn import_node(&mut self, n: Node) -> Expr {
        let e = self
            .scope
            .import(n, &self.u.levels)
            .expect("expression import exhausted its representation or used an invalid child");
        e
    }
    /// Append an imported application or binder whose children are stored,
    /// with the metadata `import_node` computes for it. Unlike leaves, such
    /// nodes are not shared with equal ones.
    pub(crate) fn import_compound(&mut self, n: Node) -> Expr {
        let (a, b, binder) = match n {
            Node::App(a, b) => (a, b, false),
            Node::Lam(a, b) | Node::Pi(a, b) => (a, b, true),
            _ => unreachable!("import_compound of a leaf"),
        };
        let (a, b) = (self.scope.meta[a as usize], self.scope.meta[b as usize]);
        // Exports have no locals.
        let meta = a.combine(b, binder, 0);
        self.scope.append(n, meta)
    }
    /// Make room for `n` more nodes.
    pub(crate) fn reserve(&mut self, n: usize) {
        self.scope.nodes.reserve(n);
        self.scope.meta.reserve(n);
    }
    /// Release mutable interning hint tables (lossless; hints have no semantic invariant).
    pub(crate) fn clear_hints(&mut self) {
        assert!(!self.scope.hints.heads.leased() && !self.scope.hints.previous.leased(), "hints replaced while forks hold them");
        self.scope.hints = crate::scope_backend::TermHints::default();
    }
    pub(crate) fn same_structure(&self, a: Expr, b: Expr) -> bool {
        crate::verified_structural::same(&self.nodes, a, b)
    }
    /// Whether `a` and `b` are the same nested auxiliary key: structurally
    /// equal, with levels compared by structure.
    pub(crate) fn same_nested_key(&self, a: Expr, b: Expr) -> bool {
        crate::nested_key::same_key(&self.nodes, &self.u.levels, a, b)
    }
    pub(crate) fn level(&mut self, n: Univ) -> Level {
        self.u.level(n)
    }
    pub(crate) fn param_levels(&mut self, ps: &[Name]) -> Vec<Level> {
        self.u.param_levels(ps)
    }

    pub(crate) fn succ(&mut self, a: Level) -> Level {
        self.u.succ(a)
    }
    pub(crate) fn max(&mut self, a: Level, b: Level) -> Level {
        self.u.max(a, b)
    }
    #[cfg(test)]
    pub(crate) fn imax(&mut self, a: Level, b: Level) -> Level {
        self.u.imax(a, b)
    }
    pub(crate) fn positive(&self, a: Level) -> bool {
        self.u.positive(a)
    }
    pub(crate) fn app(&mut self, f: Expr, a: Expr) -> Expr {
        self.node(Node::App(f, a))
    }
    pub(crate) fn apps(&mut self, mut f: Expr, args: &[Expr]) -> Expr {
        for &a in args {
            f = self.app(f, a);
        }
        f
    }
    pub(crate) fn head_arity(&self, e: Expr) -> (Expr, usize) {
        crate::verified_structural::head_arity(&self.nodes, e)
    }
    pub(crate) fn spine(&self, e: Expr) -> (Expr, crate::small_args::Arguments) {
        crate::verified_structural::spine(&self.nodes, e)
    }
    pub(crate) fn constant(&mut self, n: Name, us: &[Level]) -> Expr {
        self.node(Node::Const(n, universe_args(us)))
    }
    pub(crate) fn subst(&mut self, e: Expr, val: Expr) -> Expr {
        self.subst_at(e, val, 0)
    }
    /// Simultaneous instantiation uses the shared verified scope traversal.
    pub(crate) fn subst_many(&mut self, e: Expr, values: &[Expr]) -> Expr {
        scope_adapter::many(self, e, values)
    }
    fn subst_at(&mut self, e: Expr, val: Expr, depth: u32) -> Expr {
        scope_adapter::single(self, e, val, depth)
    }
    pub(crate) fn abstract_free(&mut self, e: Expr, var: u32, depth: u32) -> Expr {
        if self.meta[e as usize].free <= var {
            return e;
        }
        scope_adapter::close(self, e, var, depth)
    }
    /// `e` with the locals `lo..=hi` made bound variables, the last one
    /// innermost: under `depth` binders, `Free(i)` becomes
    /// `Bound(depth + hi - i)`.
    pub(crate) fn abstract_range(&mut self, e: Expr, lo: u32, hi: u32) -> Expr {
        fn go(
            t: &mut Terms,
            e: Expr,
            (lo, hi): (u32, u32),
            depth: u32,
            cache: &mut FxHashMap<(Expr, u32), Expr>,
        ) -> Expr {
            if t.meta[e as usize].free <= lo {
                return e;
            }
            if let Some(&r) = cache.get(&(e, depth)) {
                return r;
            }
            let n = match t.nodes[e as usize].clone() {
                Node::Free(i) if i <= hi => {
                    Node::Bound(depth.checked_add(hi - i).expect("abstracted bound variable index overflow"))
                }
                Node::App(a, b) => Node::App(
                    go(t, a, (lo, hi), depth, cache),
                    go(t, b, (lo, hi), depth, cache),
                ),
                Node::Lam(a, b) => Node::Lam(
                    go(t, a, (lo, hi), depth, cache),
                    go(t, b, (lo, hi), depth.checked_add(1).expect("binder depth overflow"), cache),
                ),
                Node::Pi(a, b) => Node::Pi(
                    go(t, a, (lo, hi), depth, cache),
                    go(t, b, (lo, hi), depth.checked_add(1).expect("binder depth overflow"), cache),
                ),
                Node::Let(a, v, b) => Node::Let(
                    go(t, a, (lo, hi), depth, cache),
                    go(t, v, (lo, hi), depth, cache),
                    go(t, b, (lo, hi), depth.checked_add(1).expect("binder depth overflow"), cache),
                ),
                Node::Proj(n, i, a) => Node::Proj(n, i, go(t, a, (lo, hi), depth, cache)),
                _ => return e,
            };
            let r = t.node(n);
            cache.insert((e, depth), r);
            r
        }
        go(self, e, (lo, hi), 0, &mut FxHashMap::default())
    }
    pub(crate) fn instantiate_levels(&mut self, e: Expr, ps: &[Name], us: &[Level]) -> Expr {
        fn go(
            t: &mut Terms,
            e: Expr,
            ps: &[Name],
            us: &[Level],
            cache: &mut FxHashMap<Expr, Expr>,
        ) -> Expr {
            if !t.meta[e as usize].polymorphic {
                return e;
            }
            if let Some(&r) = cache.get(&e) {
                return r;
            }
            let n = match t.nodes[e as usize].clone() {
                Node::Sort(l) => Node::Sort(t.subst_level(l, ps, us)),
                Node::Const(n, ls) => Node::Const(n, subst_levels(t, &ls, ps, us)),
                Node::App(a, b) => Node::App(go(t, a, ps, us, cache), go(t, b, ps, us, cache)),
                Node::Pi(a, b) => Node::Pi(go(t, a, ps, us, cache), go(t, b, ps, us, cache)),
                Node::Lam(a, b) => Node::Lam(go(t, a, ps, us, cache), go(t, b, ps, us, cache)),
                Node::Let(a, b, c) => Node::Let(
                    go(t, a, ps, us, cache),
                    go(t, b, ps, us, cache),
                    go(t, c, ps, us, cache),
                ),
                Node::Proj(n, i, a) => Node::Proj(n, i, go(t, a, ps, us, cache)),
                n => n,
            };
            let r = if crate::verified_node_eq::same(&t.nodes[e as usize], &n) {
                e
            } else {
                t.node(n)
            };
            cache.insert(e, r);
            r
        }
        fn subst_levels(
            t: &mut Terms,
            ls: &[Level],
            ps: &[Name],
            us: &[Level],
        ) -> crate::expr_ast::UniverseArgs {
            let mut out = Vec::with_capacity(ls.len());
            for &l in ls {
                out.push(t.subst_level(l, ps, us));
            }
            crate::expr_ast::UniverseArgs::new(out)
        }
        if ps.is_empty()
            || !self.meta[e as usize].polymorphic
            || crate::verified_level_subst::identity(&self.u.levels, ps, us)
        {
            e
        } else {
            let mut cache = std::mem::take(&mut self.instantiated);
            if self.instance_params != ps || self.instance_levels != us {
                cache.clear();
                self.instance_params.clear();
                self.instance_params.extend_from_slice(ps);
                self.instance_levels.clear();
                self.instance_levels.extend_from_slice(us);
            }
            let result = go(self, e, ps, us, &mut cache);
            self.instantiated = cache;
            result
        }
    }
    pub(crate) fn subst_level(&mut self, l: Level, ps: &[Name], us: &[Level]) -> Level {
        self.u.subst_level(l, ps, us)
    }
}

/// Interned universe levels.
pub(crate) struct Universes {
    pub levels: Arena<Univ>,
    pub(crate) map: Interner<Univ>,
}
impl Default for Universes {
    fn default() -> Self {
        let mut u = Self {
            levels: Arena::default(),
            map: Interner::default(),
        };
        u.level(Univ::Zero);
        u
    }
}
impl Universes {
    pub(crate) fn fork(&self) -> Self {
        Self {
            levels: self.levels.fork(),
            map: self.map.fork(),
        }
    }
    fn fork_leased(&mut self) -> (Self, (crate::verified_arena::ArenaLease, crate::verified_interner::InternerLease)) {
        let (levels, levels_lease) = self.levels.fork_leased();
        let (map, map_lease) = self.map.fork_leased();
        (Self { levels, map }, (levels_lease, map_lease))
    }
    fn retire(&mut self, levels: crate::verified_arena::ArenaLease, map: crate::verified_interner::InternerLease) {
        self.levels.retire(levels);
        self.map.retire(map);
    }
    pub(crate) fn freeze(&mut self) {
        assert!(self.levels.freeze(), "cannot freeze universe storage");
        assert!(self.map.freeze(), "cannot freeze universe hints");
    }
    pub(crate) fn rewind(&mut self, len: usize) {
        assert!(
            crate::verified_level_store::rewind(&mut self.levels, &mut self.map, len),
            "cannot rewind universe storage"
        );
    }
    pub(crate) fn level(&mut self, n: Univ) -> Level {
        crate::verified_level_store::intern(&mut self.levels, &mut self.map, n)
            .expect("universe construction exhausted its representation or used an invalid child")
    }
    /// The levels of the universe parameters `ps`.
    pub(crate) fn param_levels(&mut self, ps: &[Name]) -> Vec<Level> {
        let mut levels = Vec::with_capacity(ps.len());
        for &p in ps {
            levels.push(self.level(Univ::Param(p)));
        }
        levels
    }
    pub(crate) fn succ(&mut self, a: Level) -> Level {
        self.level(Univ::Succ(a))
    }
    pub(crate) fn max(&mut self, a: Level, b: Level) -> Level {
        crate::verified_level_store::make_max(&mut self.levels, &mut self.map, a, b)
            .expect("universe maximum construction exhausted its representation")
    }
    pub(crate) fn imax(&mut self, a: Level, b: Level) -> Level {
        crate::verified_level_store::make_imax(&mut self.levels, &mut self.map, a, b)
            .expect("universe imax construction exhausted its representation")
    }
    pub(crate) fn positive(&self, a: Level) -> bool {
        crate::verified_universe::definitely_positive(&self.levels, a)
    }
    pub(crate) fn level_le(&self, a: Level, b: Level) -> bool {
        crate::verified_universe::less_or_equal(&self.levels, a, b)
    }
    pub(crate) fn level_eq(&self, a: Level, b: Level) -> bool {
        crate::verified_universe::equivalent(&self.levels, a, b)
    }
    pub(crate) fn level_allowed(&self, l: Level, params: &[Name]) -> bool {
        crate::verified_level_scope::allowed(&self.levels, l, params)
    }
    pub(crate) fn subst_level(&mut self, l: Level, ps: &[Name], us: &[Level]) -> Level {
        assert_eq!(ps.len(), us.len(), "universe substitution arity mismatch");
        crate::verified_level_subst::substitute(&mut self.levels, &mut self.map, l, ps, us)
            .expect("universe substitution exhausted its representation")
    }
}

pub fn universe_args(levels: &[Level]) -> crate::expr_ast::UniverseArgs {
    crate::expr_ast::UniverseArgs::from_slice(levels)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn universe_instances_change_context_and_survive_rewinding() {
        let mut t = Terms::new();
        let u = t.level(Univ::Param(17));
        let v = t.level(Univ::Param(18));
        let one = t.succ(0);
        let source = t.constant(7, &[u, v]);
        for (params, values, expected) in [
            (vec![17], vec![0], vec![0, v]),
            (vec![17], vec![one], vec![one, v]),
            (vec![18], vec![0], vec![u, 0]),
            (vec![17, 18], vec![one, 0], vec![one, 0]),
            (vec![17, 18], vec![u, v], vec![u, v]),
            (vec![17], vec![0], vec![0, v]),
        ] {
            let result = t.instantiate_levels(source, &params, &values);
            let Node::Const(name, levels) = &t.nodes[result as usize] else {
                panic!("wrong syntax")
            };
            assert_eq!(*name, 7);
            assert_eq!(levels.as_slice(), expected);
        }
        let checkpoint = t.checkpoint();
        let temporary = t.constant(8, &[u]);
        let _ = t.instantiate_levels(temporary, &[17], &[0]);
        t.rewind(checkpoint);
        let replacement = t.constant(9, &[u]);
        assert_eq!(temporary, replacement);
        let actual = t.instantiate_levels(replacement, &[17], &[0]);
        assert!(
            matches!(&t.nodes[actual as usize],Node::Const(9,levels) if levels.as_slice()==[0])
        );
    }
    #[test]
    fn appending_and_freezing_preserve_active_worker_prefixes() {
        let mut t = Terms::new();
        let sort = t.import_node(Node::Sort(0));
        let first = t.import_node(Node::Pi(sort, sort));
        t.freeze();
        let (worker, lease) = t.fork_leased();
        let second = t.import_node(Node::Lam(sort, first));
        assert_eq!(worker.nodes.len(), 2);
        assert!(matches!(worker.nodes[first as usize],Node::Pi(a,b) if a==sort && b==sort));
        drop(worker);
        t.retire(lease);
        t.freeze();
        let (worker, lease) = t.fork_leased();
        assert!(matches!(worker.nodes[second as usize],Node::Lam(a,b) if a==sort && b==first));
        let checkpoint = t.checkpoint();
        let _temporary = t.node(Node::Free(40));
        t.rewind(checkpoint);
        assert_eq!(t.nodes.len(), 3);
        drop(worker);
        t.retire(lease);
        t.freeze();
        assert_eq!(t.nodes.len(), 3);
    }
    #[test]
    fn rewind_preserves_free_names_and_discards_removed_nodes() {
        for frozen_worker in [false, true] {
            let mut source = Terms::new();
            let retained = source.free_variable(100).unwrap();
            // The frozen case rewinds a worker's fork, whose owner retires it at the end.
            let (mut owner, mut terms, lease) = if frozen_worker {
                source.freeze();
                let (fork, lease) = source.fork_leased();
                (Some(source), fork, Some(lease))
            } else {
                (None, source, None)
            };
            let checkpoint = terms.checkpoint();
            let removed = terms.free_variable(1).unwrap();
            terms.rewind(checkpoint);
            assert_eq!(terms.free_names.get(&(100, 0, 0)), Some(retained));
            assert_eq!(terms.free_names.get(&(1, 0, 0)), None);
            assert_eq!(terms.free_variable(100).unwrap(), retained);
            assert_eq!(terms.nodes.len(), checkpoint.0);
            assert_eq!(terms.free_variable(2).unwrap(), removed);
            assert_eq!(terms.free_names.get(&(1, 0, 0)), None);
            let recreated = terms.free_variable(1).unwrap();
            assert_ne!(recreated, removed);
            assert!(matches!(terms.nodes[recreated as usize], Node::Free(1)));
            drop(terms);
            if let (Some(owner), Some(lease)) = (owner.as_mut(), lease) {
                owner.retire(lease);
            }
        }
    }
    #[test]
    fn node_layout_stays_compact() {
        if cfg!(target_pointer_width = "64") {
            assert_eq!(std::mem::size_of::<Node>(), 16);
        }
    }
    #[test]
    fn simultaneous_substitution_preserves_binder_scope() {
        let mut terms = Terms::new();
        let sort = terms.node(Node::Sort(0));
        let inner = terms.node(Node::Bound(1));
        let outer = terms.node(Node::Bound(2));
        let app = terms.app(outer, inner);
        let body = terms.node(Node::Lam(sort, app));
        let loose = terms.node(Node::Bound(0));
        let free = terms.node(Node::Free(0));
        let result = terms.subst_many(body, &[loose, free]);
        let shifted = terms.node(Node::Bound(1));
        let app = terms.app(shifted, free);
        let expected = terms.node(Node::Lam(sort, app));
        assert_eq!(result, expected);
    }
    #[test]
    fn maximum_variable_index_retains_its_scope_under_a_binder() {
        let mut terms = Terms::new();
        let domain = terms.node(Node::Sort(0));
        let variable = terms.node(Node::Bound(u32::MAX));
        let body = terms.node(Node::Lam(domain, variable));
        assert_eq!(terms.meta[variable as usize].loose(), u64::from(u32::MAX) + 1);
        assert_eq!(terms.meta[body as usize].loose(), u64::from(u32::MAX));
        let result = terms.subst_at(body, domain, u32::MAX - 1);
        let expected = terms.node(Node::Lam(domain, domain));
        assert_eq!(result, expected);
    }
    #[test]
    #[should_panic(expected = "abstracted bound variable index overflow")]
    fn abstract_range_refuses_an_index_past_its_type() {
        let mut terms = Terms::new();
        let domain = terms.node(Node::Sort(0));
        let local = terms.node(Node::Free(0));
        let inner = terms.node(Node::Lam(domain, local));
        let outer = terms.node(Node::Lam(domain, inner));
        terms.abstract_range(outer, 0, u32::MAX - 1);
    }
    #[test]
    fn worker_scratch_is_isolated_and_can_be_reused() {
        let mut input = Terms::new();
        let sort = input.node(Node::Sort(0));
        input.freeze();
        let (mut left, left_lease) = input.fork_leased();
        let (mut right, right_lease) = input.fork_leased();
        let checkpoint = left.checkpoint();
        let a = left.node(Node::Free(5));
        let b = right.node(Node::Free(8));
        assert_eq!(a, b);
        assert_ne!(left.nodes[a as usize], right.nodes[b as usize]);
        drop(right);
        input.retire(right_lease);
        left.rewind(checkpoint);
        assert_eq!(left.node(Node::Sort(0)), sort);
        drop(left);
        input.retire(left_lease);
        assert_eq!(input.nodes.len(), 1);
    }
}
