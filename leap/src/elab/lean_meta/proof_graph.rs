//! Immutable Lean extension values transported between proof runtimes.
use super::{MetaHost, handles, lend::Lend as _};
use crate::branch_terms::{BranchTerms, TermRoots};
use crate::core::Core;
use crate::expr::Expr;
use crate::level::Level;
use lean_rt::containers::{SendObjs, SendVerifier};
use lean_rt::interp::Rt;
use lean_rt::obj::{Obj, ObjKind, Ref};
use rustc_hash::{FxHashMap, FxHashSet};

/// Imported extension states have no term translation step. Keep their
/// immutable graph intact, replacing only the paths to sealed local tries.
/// Check all other externals before handing the result to the Send verifier:
/// even a thread-safe expression handle can name a runtime-local slot.
pub(super) fn portable_import<C: Core>(rt: &mut Rt<MetaHost<C>>, root: Ref<'_>) -> Option<SendObjs> {
    use super::simp::trie::lazy;
    let images = rt.host.im.clone();
    if let Ok(roots) = SendObjs::try_portable_with(vec![root.to_owned()], &images, |f| rt.check_closure_transfer(f)) {
        return Some(roots);
    }
    let mut pending = vec![(root, false)];
    let mut seen = FxHashSet::default();
    let mut changed = FxHashSet::default();
    let mut parents = Vec::new();
    let mut leaves = Vec::new();
    while let Some((o, ready)) = pending.pop() {
        if ready {
            if o.children().any(|c| changed.contains(&c.addr())) {
                changed.insert(o.addr());
                parents.push(o);
            }
            continue;
        }
        if o.is_scalar() || (o.is_persistent() && rt.host.hs.immutable_image_contains(&images, o.addr()))
            || !seen.insert(o.addr()) { continue; }
        match o.object_kind() {
            ObjKind::Ctor(_) | ObjKind::Array | ObjKind::Closure => {
                if let Some(closure) = o.closure() { rt.check_closure_transfer(closure.fun_id()).ok()?; }
                pending.push((o, true));
                pending.extend(o.children().map(|c| (c, false)));
            }
            ObjKind::External if lazy::is_shared(o) => {}
            ObjKind::External => {
                changed.insert(o.addr());
                leaves.push(o);
            }
            ObjKind::Ref | ObjKind::Thunk | ObjKind::Task | ObjKind::Promise => return None,
            _ => {}
        }
    }
    let count = rt.imported_function_count();
    let imports = lazy::share_imports(&mut rt.host.exts.lazy_tries, &leaves, &images, count)?;
    let mut replaced: FxHashMap<_, _> = leaves.iter().map(|l| l.addr()).zip(imports).collect();
    for parent in parents {
        let copy = map_children(parent, |o| replaced.get(&o.addr()).cloned().unwrap_or_else(|| o.to_owned()));
        replaced.insert(parent.addr(), copy);
    }
    let result = replaced.remove(&root.addr()).unwrap_or_else(|| root.to_owned());
    SendVerifier::new(&images).try_wrap(vec![result]).ok()
}

/// Cross-step cache on the main thread for monotonic `BranchLeanGraph` captures.
/// Every cached source address is kept alive by `kept_source_roots` so addresses are never reused.
#[derive(Default)]
pub(super) struct GraphCaptureCache {
    /// The verifier pins each packet. A previously verified node that is not in
    /// `impure_nodes` needs no translation in any of the receiving runtimes.
    verifier: Option<SendVerifier>,
    impure_nodes: FxHashMap<usize, u32>,
    kept_source_roots: Vec<Obj>,
}

/// Immutable packets stand in for lazy computations. Each receiving
/// runtime owns its own memoization cell and remapped captures.
#[derive(Clone, Copy)]
enum LazyNode {
    BuiltTrie,
    Trie(usize),
    Thunk,
}

/// A source graph held alive while its native term handles are remapped into a worker store.
pub(in crate::elab) struct BranchLeanGraph {
    roots: SendObjs,
    image_roots: FxHashSet<usize>,
    shared_roots: FxHashSet<usize>,
    handles: Vec<(usize, bool)>,
    lazy_nodes: FxHashMap<usize, LazyNode>,
    reused_impure: FxHashMap<usize, u32>,
    /// Addresses in the packet, in ID order. Workers consume the same sequence of packets.
    save_impure: Vec<usize>,
    terms: BranchTerms,
    imported_functions: usize,
}

impl BranchLeanGraph {
    #[cfg(test)]
    pub(super) fn reuses(&self, o: Ref<'_>) -> bool { self.shared_roots.contains(&o.addr()) }

    pub(super) fn capture<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[Ref<'_>]) -> Result<Self, String> {
        super::env::with_proof_objects(rt, |rt, objects| Self::capture_indexed(rt, objects, roots, None))
    }

    pub(super) fn capture_with_cache<C: Core>(
        rt: &mut Rt<MetaHost<C>>,
        roots: &[Ref<'_>],
        cache: &mut GraphCaptureCache,
    ) -> Result<Self, String> {
        super::env::with_proof_objects(rt, |rt, objects| Self::capture_indexed(rt, objects, roots, Some(cache)))
    }

    fn capture_indexed<'a, C: Core>(
        rt: &mut Rt<MetaHost<C>>,
        objects: &mut handles::Objects,
        roots: &[Ref<'a>],
        mut cache: Option<&mut GraphCaptureCache>,
    ) -> Result<Self, String> {
        let mut seen = FxHashSet::default();
        let mut impure = FxHashSet::default();
        let mut image_roots = FxHashSet::default();
        let mut shared_roots = FxHashSet::default();
        let mut thunk_closures = lean_rt::obj::Holder::default();
        let mut pending: Vec<(Ref<'_>, bool)> = roots.iter().map(|&o| (o, false)).collect();
        let mut handles = Vec::new();
        let mut send_replacements: FxHashMap<usize, Obj> = FxHashMap::default();
        let mut lazy_nodes: FxHashMap<usize, LazyNode> = FxHashMap::default();
        let mut reused_impure: FxHashMap<usize, u32> = FxHashMap::default();
        let mut refusals = FxHashSet::default();
        let mut terms = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        let mut newly_impure_addrs: Vec<usize> = Vec::new();
        let mut lazy_orig_to_marker: Vec<(usize, usize)> = Vec::new();

        while let Some((o, ready)) = pending.pop() {
            if o.is_scalar() { continue; }
            let kind = o.object_kind();
            if ready {
                if matches!(kind, ObjKind::External | ObjKind::Ref | ObjKind::Thunk | ObjKind::Task | ObjKind::Promise) {
                    if impure.insert(o.addr()) && cache.is_some() {
                        newly_impure_addrs.push(o.addr());
                    }
                    continue;
                }
                if o.children().any(|child| impure.contains(&child.addr())) {
                    if impure.insert(o.addr()) && cache.is_some() {
                        newly_impure_addrs.push(o.addr());
                    }
                } else {
                    objects.handoff_remember_pure(o);
                }
                continue;
            }
            let handle_kind = o.external_word().map(|(k, _)| k & 0xff);
            let persistent = o.is_persistent();
            let root = (handle_kind == Some(super::lazy_value::K_LAZY_EXPR) && o.is_sendable_external())
                || (handle_kind.is_some() && super::simp::trie::lazy::is_shared(o));
            if root || (persistent && rt.host.hs.immutable_image_contains(&rt.host.im, o.addr())) {
                image_roots.insert(o.addr());
                continue;
            }
            if let Some(prev_id) = cache.as_deref().and_then(|c| c.impure_nodes.get(&o.addr()).copied()) {
                impure.insert(o.addr());
                if !send_replacements.contains_key(&o.addr()) {
                    // Heap-allocated 0-child Send stub carrying the cached worker node ID by address.
                    let stub = Obj::ctor(0, [], 8);
                    reused_impure.insert(stub.borrow().addr(), prev_id);
                    send_replacements.insert(o.addr(), stub);
                }
                continue;
            }
            // The wire graph can contain sendable native handles. Consult their
            // translation IDs before treating a verified subtree as shared.
            if cache.as_deref().and_then(|c| c.verifier.as_ref()).is_some_and(|v| v.verified(o))
                || objects.handoff_is_pure(o) {
                shared_roots.insert(o.addr());
                continue;
            }
            if !seen.insert(o.addr()) { continue; }
            if cache.is_some() && handle_kind.is_some_and(super::simp::trie::lazy::is_trie_kind)
                && let Some(prefix) = super::simp::trie::lazy::shared_prefix(rt, o)
            {
                // A parent still needs a copy on the sender. The replacement
                // itself needs neither a worker slot nor a reconstruction.
                impure.insert(o.addr());
                shared_roots.insert(prefix.borrow().addr());
                send_replacements.insert(o.addr(), prefix);
                continue;
            }
            pending.push((o, true));
            match kind {
                ObjKind::Ctor(_) | ObjKind::Array | ObjKind::Closure => {
                    if let Some(closure) = o.closure() {
                        if let Err(reason) = rt.check_closure_transfer(closure.fun_id()) {
                            refusals.insert(reason.to_string());
                        }
                    }
                    pending.extend(o.children().rev().map(|field| (field, false)));
                }
                ObjKind::External => {
                    let kind = handle_kind.expect("an external object's kind");
                    if kind == handles::K_EXPR || kind == handles::K_LEVEL {
                        let (_, id) = handles::handle_id(o).map_err(|e| e.0)?;
                        let level = kind == handles::K_LEVEL;
                        handles.push((o.addr(), level));
                        if level { terms.levels.push(Level(id)); }
                        else { terms.exprs.push(Expr(id)); }
                    } else if let Some(repr) = super::simp::trie::lazy::inspect_for_graph(o) {
                        match repr {
                            super::simp::trie::lazy::LazyGraphRepr::Built(tree) => {
                                // The trie and its forced result may both appear in this graph. Give
                                // the trie its own marker even when the result is already shared.
                                let marker = Obj::ctor(0, [tree.to_owned()], 0);
                                let addr = marker.borrow().addr();
                                lazy_nodes.insert(addr, LazyNode::BuiltTrie);
                                lazy_orig_to_marker.push((o.addr(), addr));
                                send_replacements.insert(o.addr(), marker);
                                pending.push((tree, false));
                            }
                            super::simp::trie::lazy::LazyGraphRepr::Deferred { kind: lkind, base, entries } => {
                                let base_opt = match base {
                                    Some(b) => {
                                        pending.push((b, false));
                                        Obj::ctor(1, [b.to_owned()], 0)
                                    }
                                    None => Obj::scalar(0),
                                };
                                let pairs: Vec<Obj> = entries.iter().map(|&(k, v)| {
                                    pending.push((k, false));
                                    pending.push((v, false));
                                    Obj::ctor(0, [k.to_owned(), v.to_owned()], 0)
                                }).collect();
                                let arr = Obj::array(pairs.into_iter());
                                let marker = Obj::ctor(0, [base_opt, arr], 0);
                                let m_addr = marker.borrow().addr();
                                lazy_nodes.insert(m_addr, LazyNode::Trie(lkind));
                                lazy_orig_to_marker.push((o.addr(), m_addr));
                                send_replacements.insert(o.addr(), marker);
                            }
                        }
                    } else {
                        refusals.insert(format!("host external {kind}"));
                    }
                }
                ObjKind::Thunk => {
                    let marker = if let Some(value) = o.thunk_value_ref() {
                        pending.push((value, false));
                        Obj::ctor(1, [value.to_owned()], 0)
                    } else if let Some((None, Some(fun))) = o.cell_contents()
                        && fun.borrow().closure().is_some()
                    {
                        // Forcing the source later can release this closure. Pin it
                        // for as long as the graph cache indexes its descendants.
                        pending.push((thunk_closures.hold(fun.borrow()), false));
                        Obj::ctor(0, [fun], 0)
                    } else {
                        return Err("unavailable thunk closure".into());
                    };
                    let addr = marker.borrow().addr();
                    lazy_nodes.insert(addr, LazyNode::Thunk);
                    lazy_orig_to_marker.push((o.addr(), addr));
                    send_replacements.insert(o.addr(), marker);
                }
                ObjKind::Ref | ObjKind::Task | ObjKind::Promise => {
                    refusals.insert("mutable cell or task".to_string());
                }
                _ => {}
            }
        }
        if !refusals.is_empty() {
            let mut reasons: Vec<_> = refusals.into_iter().collect();
            reasons.sort();
            return Err(reasons.join(", "));
        }
        let terms = BranchTerms::capture(rt.elab().m.st_ref(), &terms);
        let mut send_memo = FxHashMap::default();
        let owned: Vec<Obj> = if send_replacements.is_empty() {
            roots.iter().map(|&o| o.to_owned()).collect()
        } else {
            roots.iter().map(|&o| {
                remap(o, &image_roots, &shared_roots, &send_replacements, &mut send_memo)
            }).collect()
        };
        // A nested replacement can copy its enclosing marker.
        let lazy_nodes = lazy_nodes.into_iter().map(|(addr, kind)| {
            (send_memo.get(&addr).map_or(addr, |o| o.borrow().addr()), kind)
        }).collect();
        let roots_send = match cache.as_deref_mut() {
            Some(c) => c.verifier.get_or_insert_with(|| SendVerifier::new(&rt.host.im)).try_wrap(owned),
            None => SendVerifier::new(&rt.host.im).try_wrap(owned),
        }.map_err(str::to_string)?;

        // Commit monotonic cache only after SendVerifier succeeded.
        let mut save_impure = Vec::with_capacity(newly_impure_addrs.len());
        if let Some(c) = cache.as_deref_mut() {
            c.kept_source_roots.extend(roots.iter().map(|&r| r.to_owned()));
            c.kept_source_roots.extend(thunk_closures.drain_objects());
            let lazy_map: FxHashMap<usize, usize> = lazy_orig_to_marker.into_iter().collect();
            for orig_addr in newly_impure_addrs {
                if c.impure_nodes.contains_key(&orig_addr) { continue; }
                let id = u32::try_from(c.impure_nodes.len()).expect("proof graph node index");
                c.impure_nodes.insert(orig_addr, id);
                // Find the corresponding address in `owned` that the worker will visit.
                let mut owned_addr = orig_addr;
                if let Some(&m_addr) = lazy_map.get(&owned_addr) {
                    owned_addr = m_addr;
                }
                if let Some(mapped) = send_memo.get(&owned_addr) {
                    owned_addr = mapped.borrow().addr();
                } else if let Some(mapped) = send_memo.get(&orig_addr) {
                    owned_addr = mapped.borrow().addr();
                }
                save_impure.push(owned_addr);
            }
        }
        Ok(Self {
            roots: roots_send,
            image_roots,
            shared_roots,
            handles,
            lazy_nodes,
            reused_impure,
            save_impure,
            terms,
            imported_functions: rt.imported_function_count(),
        })
    }

    /// The caller owns the returned values. Every source handle is replaced before they enter a worker state map.
    pub(super) fn replay<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        cached_nodes: &mut Vec<Obj>,
    ) -> Vec<Obj> {
        assert_eq!(rt.imported_function_count(), self.imported_functions, "proof runtimes share the same imported functions");
        // The graph can arrive from either side of the pool. Closure IDs
        // belong to the shared directory, including closures in info trees.
        rt.sync_local_registry();
        let terms = self.terms.replay_ref(rt.elab().m.st());
        let mut exprs = terms.exprs.into_iter();
        let mut levels = terms.levels.into_iter();
        let mut replacements = FxHashMap::default();
        for &(address, level) in &self.handles {
            let handle = if level {
                handles::level(&mut rt.host, levels.next().expect("transported level")).erase()
            } else {
                handles::expr(&mut rt.host, exprs.next().expect("transported expression"))
            };
            replacements.insert(address, handle);
        }
        assert!(exprs.next().is_none() && levels.next().is_none());
        let mut memo = FxHashMap::default();
        let roots = self.roots.as_slice().iter().map(|root| {
            remap_worker(
                rt,
                root.borrow(),
                &self.image_roots,
                &self.shared_roots,
                &replacements,
                &self.lazy_nodes,
                &self.reused_impure,
                &mut memo,
                cached_nodes,
            )
        }).collect();
        cached_nodes.extend(self.save_impure.iter().map(|addr| memo[addr].clone()));
        roots
    }
}

#[allow(clippy::too_many_arguments)]
fn remap_worker<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    root: Ref<'_>,
    image_roots: &FxHashSet<usize>,
    shared_roots: &FxHashSet<usize>,
    replacements: &FxHashMap<usize, Obj>,
    lazy_nodes: &FxHashMap<usize, LazyNode>,
    reused_impure: &FxHashMap<usize, u32>,
    memo: &mut FxHashMap<usize, Obj>,
    cached_nodes: &[Obj],
) -> Obj {
    let certified = |o: Ref<'_>| image_roots.contains(&o.addr()) || shared_roots.contains(&o.addr());
    if root.is_scalar() || certified(root) { return root.to_owned(); }
    let mut pending = vec![(root, false)];
    while let Some((o, ready)) = pending.pop() {
        if o.is_scalar() || certified(o) || memo.contains_key(&o.addr()) { continue; }
        let addr = o.addr();
        if let Some(&prev_id) = reused_impure.get(&addr) {
            let cached = cached_nodes[prev_id as usize].clone();
            memo.insert(addr, cached);
            continue;
        }
        if let Some(new) = replacements.get(&addr) {
            memo.insert(addr, new.clone());
            continue;
        }
        if !ready {
            pending.push((o, true));
            pending.extend(o.children().rev().map(|child| (child, false)));
            continue;
        }
        let result = if let Some(&kind) = lazy_nodes.get(&addr) {
            let mapped = |old: Ref<'_>| -> Obj {
                if old.is_scalar() || certified(old) { old.to_owned() }
                else { memo.get(&old.addr()).expect("mapped lazy child").clone() }
            };
            match kind {
                LazyNode::BuiltTrie => mapped(o.field(0)),
                LazyNode::Thunk if o.tag() == 0 => Obj::new_thunk_in(mapped(o.field(0)), lean_rt::obj::ESCAPED_CONTEXT),
                LazyNode::Thunk => lean_rt::prims::sys::pure_thunk(mapped(o.field(0))),
                LazyNode::Trie(lkind) => {
                    let base_opt = o.field(0);
                    let base = if base_opt.is_scalar() { None } else { Some(mapped(base_opt.field(0))) };
                    let arr = o.field(1);
                    let mut entries = Vec::with_capacity(arr.array_size());
                    for i in 0..arr.array_size() {
                        let pair = arr.array_get(i);
                        entries.push((mapped(pair.field(0)), mapped(pair.field(1))));
                    }
                    super::simp::trie::lazy::rebuild_from_graph(rt, lkind, base, entries)
                }
            }
        } else {
            let needs_copy = o.children().any(|child| !child.is_scalar() && !certified(child)
                    && !memo.get(&child.addr()).expect("mapped child").borrow().same(child));
            if needs_copy {
                copy_with_children(o, image_roots, shared_roots, memo)
            } else {
                o.to_owned()
            }
        };
        memo.insert(addr, result);
    }
    memo.get(&root.addr()).expect("mapped root").clone()
}

/// Copy only the path from `root` to `replacements`, preserving every other node by reference.
fn remap(root: Ref<'_>, image_roots: &FxHashSet<usize>, shared_roots: &FxHashSet<usize>,
    replacements: &FxHashMap<usize, Obj>,
    memo: &mut FxHashMap<usize, Obj>) -> Obj {
    let certified = |o: Ref<'_>| image_roots.contains(&o.addr()) || shared_roots.contains(&o.addr());
    if root.is_scalar() || certified(root) { return root.to_owned(); }
    let mut pending = vec![(root, false)];
    while let Some((o, ready)) = pending.pop() {
        if o.is_scalar() || certified(o) || memo.contains_key(&o.addr()) { continue; }
        if let Some(new) = replacements.get(&o.addr()) {
            // A marker can itself contain replaced nodes, including other
            // lazy computations or cached subgraphs from earlier commands.
            let marker = new.borrow();
            if marker.is_scalar() || certified(marker) {
                memo.insert(o.addr(), new.clone());
            } else if let Some(mapped) = memo.get(&marker.addr()) {
                memo.insert(o.addr(), mapped.clone());
            } else {
                pending.push((o, true));
                pending.push((marker, false));
            }
            continue;
        }
        if !ready {
            pending.push((o, true));
            pending.extend(o.children().rev().map(|child| (child, false)));
            continue;
        }
        let needs_copy = o.children().any(|child| !child.is_scalar() && !certified(child)
                && !memo.get(&child.addr()).expect("mapped child").borrow().same(child));
        let value = if needs_copy { copy_with_children(o, image_roots, shared_roots, memo) }
        else { o.to_owned() };
        memo.insert(o.addr(), value);
    }
    memo.get(&root.addr()).expect("mapped root").clone()
}

/// Replace captured values while keeping the function ID shared by all runtimes.
fn copy_with_children(o: Ref<'_>, image_roots: &FxHashSet<usize>, shared_roots: &FxHashSet<usize>,
    memo: &FxHashMap<usize, Obj>) -> Obj {
    let mapped = |old: Ref<'_>| -> Obj {
        if old.is_scalar() || image_roots.contains(&old.addr()) || shared_roots.contains(&old.addr()) { old.to_owned() }
        else { memo.get(&old.addr()).expect("mapped child").clone() }
    };
    map_children(o, mapped)
}

fn map_children<'a>(o: Ref<'a>, mapped: impl Fn(Ref<'a>) -> Obj) -> Obj {
    match o.object_kind() {
        ObjKind::Ctor(_) => {
            let mut copy = o.copy_ctor();
            for (i, old) in o.children().enumerate() {
                let new = mapped(old);
                if !new.borrow().same(old) { copy.set(i, new); }
            }
            copy
        }
        ObjKind::Array => Obj::array(o.children().map(mapped)),
        ObjKind::Closure => {
            let closure = o.closure().expect("a closure");
            Obj::closure_of(closure.fun_id(), closure.arity(), o.children().map(mapped).collect())
        }
        _ => unreachable!("only immutable compounds have changed children"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn remapping_copies_only_ancestors_and_keeps_shared_children_shared() {
        let old = Obj::ctor(0, [Obj::scalar(7)], 0);
        let root = Obj::ctor(0, [old.clone(), old.clone()], 0);
        let replacement = Obj::string("worker");
        let mut replacements = FxHashMap::default();
        replacements.insert(old.borrow().addr(), replacement.clone().erase());
        let mut memo = FxHashMap::default();
        let copied = remap(root.borrow(), &FxHashSet::default(), &FxHashSet::default(), &replacements, &mut memo);
        assert!(!copied.borrow().same(root.borrow()));
        assert!(copied.borrow().field(0).same(replacement.borrow()));
        assert!(copied.borrow().field(1).same(replacement.borrow()));
        assert!(root.borrow().field(0).same(old.borrow()));
        let unchanged = remap(root.borrow(), &FxHashSet::default(), &FxHashSet::default(), &FxHashMap::default(), &mut FxHashMap::default());
        assert!(unchanged.borrow().same(root.borrow()));
    }

    #[test]
    fn remapping_preserves_local_closure_ids_and_replaces_captures() {
        let captured = Obj::string("header").erase();
        let source = Obj::closure_of(99, 2, vec![captured.clone()]);
        let replacement = Obj::string("worker").erase();
        let replacements = FxHashMap::from_iter([(captured.borrow().addr(), replacement.clone())]);
        let copied = remap(source.borrow(), &FxHashSet::default(), &FxHashSet::default(), &replacements, &mut FxHashMap::default());
        assert_eq!(copied.borrow().closure().unwrap().fun_id(), 99);
        assert!(copied.borrow().children().next().unwrap().same(replacement.borrow()));
        assert!(source.borrow().children().next().unwrap().same(captured.borrow()));
    }

    #[test]
    fn remapping_preserves_persistent_children_of_a_copied_node() {
        let imported = Obj::ctor(0, [Obj::scalar(1)], 0);
        imported.mark_persistent();
        let old = Obj::string("source");
        let root = Obj::ctor(0, [imported.clone(), old.clone().erase()], 0);
        let replacement = Obj::string("worker");
        let replacements = FxHashMap::from_iter([(old.borrow().addr(), replacement.clone().erase())]);
        let copied = remap(root.borrow(), &FxHashSet::default(), &FxHashSet::default(), &replacements, &mut FxHashMap::default());
        assert!(copied.borrow().field(0).same(imported.borrow()));
        assert!(copied.borrow().field(1).same(replacement.borrow()));
    }

    #[test]
    fn reused_root_has_an_owned_reference() {
        let root = Obj::ctor(0, [Obj::scalar(1)], 0);
        assert!(root.is_exclusive());
        let shared = FxHashSet::from_iter([root.borrow().addr()]);
        let copy = remap(root.borrow(), &FxHashSet::default(), &shared, &FxHashMap::default(),
            &mut FxHashMap::default());
        assert!(copy.borrow().same(root.borrow()));
        assert!(!root.is_exclusive());
        drop(copy);
        assert!(root.is_exclusive());
    }
}
