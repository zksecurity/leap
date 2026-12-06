//! Lean objects that can outlive a native context. Lasting native handles remain shared; handles for local
//! variables become ordinary Lean constructors, preserving their Lean names after the native context is gone.
use super::*;
use super::super::env::State;

#[derive(Default)]
pub(crate) struct Objects {
    /// Each key owns one reference to its input; the value owns the converted result.
    stable: FxHashMap<usize, O>,
    /// Converted immutable graphs made persistent by their owners; their addresses cannot be recycled.
    persistent: super::persistent::Persistent,
    published: Published,
    /// Indexed immutable subgraphs whose values contain no runtime-specific handle or closure.
    handoff_pure: rustc_hash::FxHashSet<State>,
    pub(crate) versions: rustc_hash::FxHashSet<usize>,
    /// The extension versions whose states the declaration has made lasting, and those states' addresses. Each entry
    /// holds its version's object: a version's states change in place only while that object is exclusive, and the
    /// version's map holds its states.
    pub(crate) owned_versions: FxHashMap<usize, State>,
    pub(crate) owned_states: rustc_hash::FxHashSet<usize>,
}

impl Drop for Objects {
    fn drop(&mut self) { self.clear_memo(); }
}

/// Immutable compound values reachable from published extension states. Each indexed address has
/// an owning reference, preventing pointer recycling and exclusive updates while it is recognized.
#[derive(Default)]
struct Published {
    zygote_nodes: rustc_hash::FxHashSet<State>,
    nodes: rustc_hash::FxHashSet<State>,
    live_after_sweep: usize,
}

impl Published {
    fn layer_for_lane(&mut self) {
        assert!(self.zygote_nodes.is_empty(), "a lane forked from a lane");
        self.zygote_nodes = std::mem::take(&mut self.nodes);
        self.live_after_sweep = 0;
    }

    #[inline]
    fn contains(&self, o: &O) -> bool {
        self.nodes.contains(o) || self.zygote_nodes.contains(o)
    }

    fn retain(&mut self, o: O) {
        if !self.contains(&o) { self.nodes.insert(State::retain(o)); }
    }

    /// Certify the root and shared subtrees. A compound with only one owner is reached by only one
    /// edge, so it needs no path entry and its parent keeps it alive. A cycle reachable from the
    /// root has a node with an incoming edge from within and from outside the cycle.
    fn immutable<const DELTA: bool>(&mut self, root: O, previous: O, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        let mut pending = vec![(root, previous, false)];
        let mut path = rustc_hash::FxHashSet::default();
        let mut open: Vec<bool> = Vec::new();
        let mut root_ok = true;
        let mark_failed = |open: &mut Vec<bool>, root_ok: &mut bool| {
            if let Some(top) = open.last_mut() { *top = false; } else { *root_ok = false; }
        };
        while let Some((o, prior, visited)) = pending.pop() {
            if visited {
                path.remove(&o);
                let ok = open.pop().expect("open immutability frame");
                if ok {
                    if unsafe { is_persistent(o) } {
                        persistent.insert(o as usize);
                    } else {
                        self.nodes.insert(State::retain(o));
                    }
                } else {
                    mark_failed(&mut open, &mut root_ok);
                }
                continue;
            }
            // A retained, certified predecessor already owns every immutable edge below it.
            if DELTA && o == prior { continue; }
            // Check immutable image ranges and already-certified persistent addresses BEFORE reading
            // `(*o).rc`, so unfaulted `Section::Entries` / `Section::Ir` pages are never faulted in.
            if images.contains(o as usize) || persistent.contains(o as usize) { continue; }
            let rc = unsafe { ref_count(o) };
            // The index owns a reference to each node, so an indexed node is never exclusive: its count is above 1, or
            // negative for one shared between threads (as a value published through a shared reference is).
            if rc != 1 && self.contains(&o) { continue; }
            // Only the certification walk reads these slices. The root owns every visited edge.
            let (fields, count) = unsafe {
                match tag(o) {
                    t if t <= MAX_CTOR_TAG => (ctor_objs(o), ctor_num_objs(o)),
                    ARRAY => (array_data(o), array_size(o)),
                    CLOSURE => (closure_args(o), closure_fixed(o)),
                    PROMISE => { mark_failed(&mut open, &mut root_ok); continue; }
                    REF | THUNK if rc <= 0 => continue,
                    REF | THUNK => { mark_failed(&mut open, &mut root_ok); continue; }
                    TASK if !task_result(o).is_null() && task_result_converted(o) && task_result_stable(o) => continue,
                    TASK => { mark_failed(&mut open, &mut root_ok); continue; }
                    EXTERNAL if external_kind(o) == super::super::env::K_EXTS
                        || (matches!(super::handle_kind(o), K_EXPR | K_LEVEL) && external_data(o) & LOCAL != 0) => {
                        mark_failed(&mut open, &mut root_ok);
                        continue;
                    }
                    _ => continue,
                }
            };
            if count == 0 { continue; }
            if o == root || rc != 1 {
                if !path.insert(o) { return false; }
                pending.push((o, bx(0), true));
                open.push(true);
            }
            let fields = unsafe { std::slice::from_raw_parts(fields, count) };
            for (index, &field) in fields.iter().enumerate().rev() {
                if !is_scalar(field) && !field.is_null() {
                    let old = if DELTA { previous_field(prior, index) } else { bx(0) };
                    pending.push((field, old, false));
                }
            }
        }
        root_ok
    }

    /// Release dead roots and then children whose last parent was such a root. Scan after the
    /// index doubles, so a long-lived environment is not rescanned on every declaration.
    /// [`Self::collect`] once the index has doubled since the last one, which bounds the cost of sweeping within a
    /// module by the index's growth.
    fn collect_grown(&mut self, persistent: &mut super::persistent::Persistent) {
        if self.nodes.len() < self.live_after_sweep.saturating_mul(2).max(4096) { return; }
        self.collect(persistent);
    }

    /// Release the indexed nodes only the index still owns, and then those they alone kept. One pass over the index
    /// reads each node's header once.
    fn collect(&mut self, persistent: &mut super::persistent::Persistent) {
        let mut dead = Vec::new();
        self.nodes.retain(|s| unsafe {
            if is_persistent(s.0) {
                persistent.insert(s.0 as usize);
                return false;
            }
            if index_only(s.0) { dead.push(s.0); }
            true
        });
        let mut fields = Vec::new();
        while let Some(o) = dead.pop() {
            if let Some(root) = self.nodes.take(&o) {
                fields.clear();
                unsafe { children(root.0, &mut fields); }
                // Only indexed children remain alive after the parent is dropped.
                fields.retain(|p| self.nodes.contains(p));
                drop(root);
                dead.extend(fields.iter().copied().filter(|&p| unsafe { index_only(p) }));
            }
        }
        self.live_after_sweep = self.nodes.len();
    }
}

/// Whether only the index's reference keeps `o` (an indexed node): a count of 1, or -1 for a node shared between
/// threads.
unsafe fn index_only(o: O) -> bool {
    matches!(unsafe { ref_count(o) }, 1 | -1)
}

enum Shape {
    Plain,
    Native { function: u32, scalar: Option<u64> },
    Ctor,
    Array,
    Closure,
    Cell,
    Task { convert: bool },
    Promise,
    Extensions,
}

struct Node {
    shape: Shape,
    children: smallvec::SmallVec<[O; 4]>,
    shell: O,
}

fn shell(o: O) -> O {
    unsafe {
        match tag(o) {
            t if t <= MAX_CTOR_TAG => copy_ctor(o),
            ARRAY => {
                let fields: Vec<_> = (0..array_size(o)).map(|i| { let c = array_get(o, i); inc(c); c }).collect();
                lean_rt::prims::array::mk_array(&fields)
            }
            CLOSURE => {
                let copy = alloc_closure(closure_fun(o), closure_arity(o) as u16, closure_fixed(o) as u16);
                for i in 0..closure_fixed(o) { let c = *closure_args(o).add(i); inc(c); *closure_args(copy).add(i) = c; }
                copy
            }
            _ => unreachable!("a cycle through an immutable object"),
        }
    }
}

/// A borrowed child retained through immutable edges of the previous state. A mutable cell
/// can replace its contents during conversion, so its old children cannot serve as witnesses.
fn previous_field(o: O, index: usize) -> O {
    if is_scalar(o) || o.is_null() { return bx(0); }
    unsafe {
        match tag(o) {
            t if t <= MAX_CTOR_TAG && index < ctor_num_objs(o) => ctor_get(o, index),
            ARRAY if index < array_size(o) => array_get(o, index),
            CLOSURE if index < closure_fixed(o) => *closure_args(o).add(index),
            _ => bx(0),
        }
    }
}

impl Objects {
    fn clear_memo(&mut self) {
        for (input, output) in self.stable.drain() {
            if !is_scalar(output) && !output.is_null() && unsafe { ref_count(output) } == 0 {
                self.persistent.insert(output as usize);
            }
            dec(input as O);
            dec(output);
        }
    }

    pub(crate) fn layer_for_lane(&mut self) {
        self.published.layer_for_lane();
    }

    pub(crate) fn end_declaration(&mut self) {
        self.owned_states.clear();
        self.owned_versions.clear();
        self.clear_memo();
        if self.published.nodes.len() >= self.published.live_after_sweep.saturating_mul(2).max(4096) {
            self.handoff_pure.retain(|s| unsafe {
                ref_count(s.0) == 0 || !matches!(ref_count(s.0), 2 | -2)
            });
        }
        self.published.collect_grown(&mut self.persistent);
        crate::shared::clear_map(&mut self.stable);
    }

    /// After a module, whose extension states the next one no longer reads: release what only the index keeps.
    pub(crate) fn end_module(&mut self) {
        self.end_declaration();
        self.handoff_pure.clear();
        self.published.collect(&mut self.persistent);
    }

    pub(crate) fn handoff_is_pure(&self, o: O) -> bool { self.handoff_pure.contains(&o) }

    /// A published node's reference in the index certifies its lifetime and immutable edges.
    pub(crate) fn handoff_remember_pure(&mut self, o: O) {
        if unsafe { ref_count(o) == 0 } || self.published.contains(&o) {
            self.handoff_pure.insert(State::retain(o));
        }
    }

    /// [`Objects::copy_immutable`], indexing the immutable compound values it meets as published, so that a later
    /// conversion skips them: a value a module converts many times (a realization's action, reaching much of the
    /// environment) is certified once.
    pub(crate) fn copy_immutable_indexed<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, true>(rt, root.raw(), bx(0)).map(|(value, stable)| (unsafe { Obj::from_raw(value) }, stable))
    }

    /// [`Objects::copy_immutable`]'s value, of `root`'s type.
    pub(crate) fn copy<C: Core, T>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, T>) -> R<Obj<T>> {
        // SAFETY: the copy of `root`, of `root`'s type.
        self.copy_immutable(rt, root.erase()).map(|(value, _)| unsafe { value.cast() })
    }

    /// The converted value, and whether no mutable cell or extension version can introduce local handles.
    pub(crate) fn copy_immutable<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, false>(rt, root.raw(), bx(0)).map(|(value, stable)| (unsafe { Obj::from_raw(value) }, stable))
    }

    /// Convert a value that outlives the declaration (an extension state, a logged message), indexing its immutable
    /// compound values as published.
    pub(crate) fn copy_published<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<Obj> {
        self.copy_graph::<_, true>(rt, root.raw(), bx(0)).map(|(value, _)| unsafe { Obj::from_raw(value) })
    }

    /// Convert a changed extension state. The previous state has already escaped the declaration,
    /// so physically shared parts can be retained, including cells with the runtime's escape barrier.
    pub(crate) fn copy_delta<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, true>(rt, root.raw(), previous.raw()).map(|(value, stable)| (unsafe { Obj::from_raw(value) }, stable))
    }

    /// An earlier import fold may be usable as an immutable predecessor. Raw import
    /// caches also hold transient results, so use the predecessor only with a certificate.
    pub(crate) fn copy_import<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<Obj> {
        self.copy_certified_delta(rt, root, previous)
    }

    /// The value written into a cell that outlives its invocation, after the cell's `previous` value. A value the
    /// cell kept without converting it (written before the cell escaped) can hold local handles, so the previous
    /// value is a predecessor only with a certificate.
    pub(crate) fn copy_cell<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<Obj> {
        self.copy_certified_delta(rt, root, previous)
    }

    fn copy_certified_delta<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<Obj> {
        let previous = if self.published.contains(&previous.raw()) { previous } else { Ref::scalar(0) };
        self.copy_delta(rt, root, previous).map(|(value, _)| value)
    }

    fn copy_graph<C: Core, const PUBLISH: bool>(&mut self, rt: &mut Rt<MetaHost<C>>, root: O, previous: O) -> R<(O, bool)> {
        let _meter = super::super::meters::enter(super::super::meters::Kind::Terms);
        if is_scalar(root) { return Ok((root, true)); }
        // This memo owns both graphs. Its entries are only a conversion shortcut; live realization values
        // and extension states keep their own references independently of the memo.
        if self.stable.len() >= 65536 { self.clear_memo(); }
        rt.host.hs.images.update(&rt.host.im);
        let key = root as usize;
        if rt.host.hs.images.contains(key) || self.persistent.contains(key) || self.published.contains(&root) {
            inc(root);
            return Ok((root, true));
        }
        if let Some(&output) = self.stable.get(&key) {
            inc(output);
            return Ok((output, true));
        }
        if PUBLISH {
            let images = &mut rt.host.hs.images;
            let known_prior = !is_scalar(previous) && self.published.contains(&previous);
            let stable = if known_prior {
                self.published.immutable::<true>(root, previous, images, &mut self.persistent)
            } else {
                self.published.immutable::<false>(root, bx(0), images, &mut self.persistent)
            };
            if stable {
                inc(root);
                return Ok((root, true));
            }
        }
        // Replacing a cell or an extension state can drop its old graph during this walk.
        // Each memo key keeps that input alive while its address identifies the conversion.
        let mut values: FxHashMap<State, (O, bool)> = FxHashMap::default();
        let mut pending: Vec<(usize, Node)> = Vec::new();
        let mut stack = vec![(root, previous, false)];
        let value = |o: O, values: &FxHashMap<State, (O, bool)>| {
            // Immutable image and persistent subgraphs need no temporary ownership or value-table entry.
            if is_scalar(o) || o.is_null() { (o, true) } else { values.get(&o).copied().unwrap_or((o, true)) }
        };
        let result = (|| {
            while let Some((o, prior, ready)) = stack.pop() {
                if is_scalar(o) || o.is_null() { continue; }
                let key = o as usize;
                if !ready {
                    if let Some((value, _)) = values.get_mut(&o) {
                        // A null value marks an ancestor whose immutable shell a cycle needs.
                        if value.is_null() { *value = shell(o); }
                        continue;
                    }
                    if rt.host.hs.images.contains(key) || self.persistent.contains(key) || self.published.contains(&o) {
                        continue;
                    }
                    if o == prior && unsafe { !matches!(tag(o), TASK | PROMISE) } {
                        // A shared published subtree may still contain mutable cells.
                        inc(o);
                        values.insert(State::retain(o), (o, false));
                        continue;
                    }
                    if let Some(&output) = self.stable.get(&key) {
                        inc(output);
                        values.insert(State::retain(o), (output, true));
                        continue;
                    }
                    let node = unsafe {
                        let mut children = smallvec::SmallVec::new();
                        let shape = match tag(o) {
                            EXTERNAL if matches!(super::handle_kind(o), K_EXPR | K_LEVEL) && external_data(o) & LOCAL != 0 => {
                                let kind = super::handle_kind(o);
                                let slot = rt.host.hs.local_slots[external_data(o) & !LOCAL];
                                let st = rt.elab().m.st();
                                let closed = if kind == K_EXPR {
                                    !st.ex.has_fvar(Expr(slot.id)) && !st.ex.has_any_mvar(Expr(slot.id))
                                } else { !st.lv.has_mvar(Level(slot.id)) };
                                if closed {
                                    // Publication owns a persistent handle. The live handle keeps its slot and projected fields.
                                    let output = if kind == K_EXPR {
                                        let e = st.persist(Expr(slot.id)).expect("a closed expression");
                                        expr(&mut rt.host, e)
                                    } else {
                                        let l = st.lv.persist(Level(slot.id)).expect("a closed level");
                                        level(&mut rt.host, l).erase()
                                    };
                                    values.insert(State::retain(o), (output.into_raw(), true));
                                    continue;
                                }
                                let handle = Ref::from_raw(o);
                                let t = case_tag(rt, handle)?;
                                let n = if kind == K_EXPR { [1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3][t] }
                                    else { [0, 1, 2, 2, 1, 1][t] };
                                for i in 0..n { children.push(proj(rt, handle, i)?.raw()); }
                                let scalar = (kind == K_EXPR && matches!(t, tags::LAM | tags::FORALL | tags::LET))
                                    .then(|| sproj(rt, handle, n, 8)).transpose()?;
                                let function = if kind == K_EXPR { rt.host.hs.expr_ctor[t] } else { rt.host.hs.level_ctor[t] };
                                Shape::Native { function, scalar }
                            }
                            t if t <= MAX_CTOR_TAG && ctor_num_objs(o) > 0 => {
                                for i in 0..ctor_num_objs(o) { children.push(ctor_get(o, i)); }
                                Shape::Ctor
                            }
                            ARRAY => {
                                for i in 0..array_size(o) { children.push(array_get(o, i)); }
                                Shape::Array
                            }
                            CLOSURE => {
                                for i in 0..closure_fixed(o) { children.push(*closure_args(o).add(i)); }
                                Shape::Closure
                            }
                            PROMISE => {
                                children.push(*cell_val(o));
                                inc(o);
                                values.insert(State::retain(o), (o, false));
                                Shape::Promise
                            }
                            TASK => {
                                let result = task_result(o);
                                if result.is_null() {
                                    inc(o);
                                    values.insert(State::retain(o), (o, false));
                                    continue;
                                }
                                let convert = !task_result_converted(o);
                                if !convert && task_result_stable(o) {
                                    Shape::Plain
                                } else {
                                    if convert {
                                        assert_eq!(task_owner(o), rt.tasks.owner_id(), "an unpublished task belongs to this runtime");
                                    }
                                    children.push(result);
                                    inc(o);
                                    values.insert(State::retain(o), (o, false));
                                    Shape::Task { convert }
                                }
                            }
                            REF | THUNK if ref_count(o) <= 0 => Shape::Plain,
                            REF | THUNK => {
                                children.extend([*cell_val(o), *cell_fun(o)]);
                                // Mutable cells keep their identity, including cycles through environments and
                                // promise maps. They and their ancestors are visited on every copy.
                                inc(o);
                                values.insert(State::retain(o), (o, false));
                                Shape::Cell
                            }
                            EXTERNAL if external_kind(o) == super::super::env::K_EXTS => Shape::Extensions,
                            _ => Shape::Plain,
                        };
                        Node { shape, children, shell: std::ptr::null_mut() }
                    };
                    if matches!(node.shape, Shape::Plain) {
                        inc(o); values.insert(State::retain(o), (o, true)); continue;
                    }
                    values.entry(State::retain(o)).or_insert((std::ptr::null_mut(), false));
                    stack.push((o, prior, true));
                    for (i, &child) in node.children.iter().enumerate().rev() {
                        let old = if child == prior { prior } else { previous_field(prior, i) };
                        stack.push((child, old, false));
                    }
                    pending.push((key, node));
                    continue;
                }
                let (pending_key, mut node) = pending.pop().expect("an object's children were visited");
                debug_assert_eq!(key, pending_key);
                node.shell = values[&o].0;
                // Mutable cells already have their identity in the value table.
                if matches!(node.shape, Shape::Cell) { node.shell = std::ptr::null_mut(); }
                let mut stable = !matches!(node.shape, Shape::Cell | Shape::Promise | Shape::Extensions);
                let mut unchanged = true;
                for child in &mut node.children {
                    let (converted, immutable) = value(*child, &values);
                    stable &= immutable;
                    unchanged &= *child == converted;
                    *child = converted;
                }
                let children = &node.children;
                // Immutable nodes need a shell only when a child changes or a cycle needs its address.
                if node.shell.is_null() && !unchanged
                    && matches!(node.shape, Shape::Ctor | Shape::Array | Shape::Closure) {
                    node.shell = shell(o);
                    *values.get_mut(&o).unwrap() = (node.shell, false);
                }
                let compound = matches!(node.shape, Shape::Ctor | Shape::Array | Shape::Closure);
                let output = unsafe {
                    match node.shape {
                        Shape::Native { function, scalar } => {
                            let mut args: smallvec::SmallVec<[u64; 5]> = children.iter().map(|&v| v as u64).collect();
                            args.extend(scalar);
                            {
                                for (p, &a) in rt.fns[function as usize].head.as_ref().expect("a Lean constructor").params.iter().zip(&args) {
                                    if p.ty.is_obj() && !p.borrow { inc(a as O); }
                                }
                                rt.call_ir(function, &args)? as O
                            }
                        }
                        Shape::Cell => {
                            set_cell_context(o, ESCAPED_CONTEXT);
                            for (slot, &new) in [cell_val(o), cell_fun(o)].into_iter().zip(children) {
                                if *slot != new { inc(new); dec(*slot); *slot = new; }
                            }
                            inc(o);
                            o
                        }
                        Shape::Task { convert } => {
                            if convert {
                                task_convert_local_result(o, rt.tasks.owner_id(), children[0], stable);
                            } else {
                                assert_eq!(task_result(o), children[0], "a shared task's result has lasting children");
                            }
                            inc(o); o
                        }
                        Shape::Promise => { inc(o); o }
                        Shape::Extensions => {
                            super::super::env::own_extension_version(rt, self, o)?;
                            inc(o); o
                        }
                        _ if unchanged && (stable || node.shell.is_null()) => { inc(o); o }
                        Shape::Ctor => {
                            let copy = node.shell; inc(copy);
                            for (i, &child) in children.iter().enumerate() {
                                inc(child); dec(ctor_get(copy, i)); ctor_set(copy, i, child);
                            }
                            copy
                        }
                        Shape::Array => {
                            let copy = node.shell; inc(copy);
                            for (i, &child) in children.iter().enumerate() {
                                inc(child); dec(array_get(copy, i)); *array_data(copy).add(i) = child;
                            }
                            copy
                        }
                        Shape::Closure => {
                            let copy = node.shell; inc(copy);
                            for (i, &child) in children.iter().enumerate() { inc(child); dec(*closure_args(copy).add(i)); *closure_args(copy).add(i) = child; }
                            copy
                        }
                        Shape::Plain => unreachable!("an atomic object has no changed children"),
                    }
                };
                let previous = std::mem::replace(values.get_mut(&o).unwrap(), (output, stable));
                if !previous.0.is_null() { dec(previous.0); }
                let rc = unsafe { ref_count(o) };
                if stable && o == output && rc == 0 {
                    self.persistent.insert(key);
                } else if stable && PUBLISH && compound {
                    let shared = if o == output { rc > 3 || rc < 0 } else { rc > 2 || rc < 0 };
                    if o == root || shared {
                        self.published.retain(output);
                    }
                } else if stable {
                    inc(o); inc(output);
                    self.stable.insert(key, output);
                }
            }
            let (output, immutable) = value(root, &values);
            inc(output);
            Ok((output, immutable))
        })();
        for (_, (object, _)) in values { if !object.is_null() { dec(object); } }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn copy<C: Core>(objects: &mut Objects, rt: &mut Rt<MetaHost<C>>, root: O) -> R<O> {
        objects.copy(rt, unsafe { Ref::from_raw(root) }).map(Obj::into_raw)
    }

    #[test]
    fn publication_indexes_roots_and_shared_subtrees() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        unsafe {
            let unique = alloc_ctor(0, 1, 0);
            ctor_set(unique, 0, bx(0));
            let shared = alloc_ctor(0, 1, 0);
            ctor_set(shared, 0, unique);
            inc(shared);
            let root = alloc_ctor(0, 1, 0);
            ctor_set(root, 0, shared);

            assert!(published.immutable::<false>(root, bx(0), &mut images, &mut persistent));
            assert!(published.nodes.contains(&root));
            assert!(published.nodes.contains(&shared));
            assert!(!published.nodes.contains(&unique));
            assert_eq!(ref_count(unique), 1);

            let thunk = alloc_cell(THUNK, bx(7), bx(0));
            mark_persistent(thunk);
            let with_thunk = alloc_ctor(0, 1, 0);
            ctor_set(with_thunk, 0, thunk);
            mark_persistent(with_thunk);
            assert!(published.immutable::<false>(with_thunk, bx(0), &mut images, &mut persistent));
            assert!(persistent.contains(with_thunk as usize));

            let sibling = alloc_ctor(0, 1, 0);
            ctor_set(sibling, 0, bx(0));
            mark_mt(sibling);
            let mutable = alloc_ctor(0, 2, 0);
            ctor_set(mutable, 0, alloc_cell(REF, bx(0), bx(0)));
            ctor_set(mutable, 1, sibling);
            assert!(!published.immutable::<false>(mutable, bx(0), &mut images, &mut persistent));
            assert!(!published.nodes.contains(&mutable));
            assert!(published.nodes.contains(&sibling));
            dec(mutable);
            dec(root);
            dec(shared);
            published.collect(&mut persistent);
            assert!(published.nodes.is_empty());
        }
    }

    #[test]
    fn publication_skips_and_collects_thread_shared_certified_subtrees() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        unsafe {
            let sub = alloc_ctor(0, 1, 0);
            ctor_set(sub, 0, bx(0));
            let first = alloc_ctor(0, 1, 0);
            ctor_set(first, 0, sub);
            mark_mt(first);
            assert!(ref_count(sub) < 0);
            assert!(published.immutable::<false>(first, bx(0), &mut images, &mut persistent));
            assert!(published.nodes.contains(&sub));
            // A later root sharing the certified subtree does not walk it again: were it walked, the cell put under it
            // here would make the root mutable.
            ctor_set(sub, 0, alloc_cell(REF, bx(0), bx(0)));
            inc(sub);
            let second = alloc_ctor(0, 1, 0);
            ctor_set(second, 0, sub);
            mark_mt(second);
            assert!(published.immutable::<false>(second, bx(0), &mut images, &mut persistent));
            // Once only the index holds them, they are released.
            dec(first);
            dec(second);
            published.collect(&mut persistent);
            assert!(published.nodes.is_empty());
        }
    }

    #[test]
    fn publication_reuses_unindexed_children_of_its_predecessor() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        unsafe {
            let child = Obj::ctor(0, [Obj::scalar(0)], 0);
            let address = child.borrow().raw();
            let prior = Obj::ctor(0, [child, Obj::scalar(0)], 0);
            let prior = prior.borrow();
            assert!(published.immutable::<false>(prior.raw(), bx(0), &mut images, &mut persistent));
            let next = Obj::ctor(0, [Ref::from_raw(address).to_owned(), Obj::scalar(1)], 0);
            assert!(published.immutable::<true>(next.borrow().raw(), prior.raw(), &mut images, &mut persistent));
            assert!(!published.nodes.contains(&address));
            assert!(published.nodes.contains(&next.borrow().raw()));
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn unchanged_unstable_compound_reuses_its_pointer_and_revisits_its_cell() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let mut objects = Objects::default();
            unsafe {
                let cell = alloc_cell(REF, bx(0), bx(0));
                let graph = alloc_ctor(0, 1, 0);
                ctor_set(graph, 0, cell);
                let first = copy(&mut objects, rt, graph).unwrap();
                let second = copy(&mut objects, rt, first).unwrap();
                assert_eq!((first, second), (graph, graph));

                let term = rt.elab().m.st().nat_lit(19);
                *cell_val(cell) = expr(&mut rt.host, term).into_raw();
                set_cell_context(cell, 17);
                let third = copy(&mut objects, rt, graph).unwrap();
                assert_eq!(third, graph);
                assert_eq!(cell_context(cell), ESCAPED_CONTEXT);
                assert_eq!(tag(*cell_val(cell)), EXTERNAL);
                assert_eq!(super::super::handle_kind(*cell_val(cell)), K_EXPR);
                dec(third); dec(second); dec(first); dec(graph);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    fn dropping_conversion_memos_preserves_live_values_and_extension_traversals() {
        let input = mk_string("input");
        let output = mk_string("output");
        let mut objects = Objects::default();
        inc(input); inc(output);
        objects.stable.insert(input as usize, output);
        objects.versions.insert(7);
        objects.clear_memo();
        assert_eq!(unsafe { ref_count(input) }, 1);
        assert_eq!(unsafe { ref_count(output) }, 1);
        assert_eq!(unsafe { str_ref(output) }, "output");
        assert!(objects.versions.contains(&7));
        dec(input); dec(output);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn lasting_roots_reuse_immutable_graphs_and_revisit_mutable_cells() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let mut objects = Objects::default();
            unsafe {
                let term = rt.elab().m.st().nat_lit(19);
                let local = expr(&mut rt.host, term).into_raw();
                let saved = copy(&mut objects, rt, local).unwrap();
                let id = rt.host.hs.slot(external_data(saved)).id;
                objects.end_declaration();
                rt.host.hs.end_declaration();
                dec(local);
                rt.host.hs.collect_lasting();
                assert_eq!(to_expr(&mut rt.host, Ref::from_raw(saved)).unwrap(), Expr(id));
                dec(saved);
                rt.host.hs.collect_lasting();
                assert!(!rt.host.hs.lasting.contains_key(&id));

                let immutable = alloc_ctor(0, 1, 0);
                ctor_set(immutable, 0, mk_string("immutable imported state"));
                let converted = copy(&mut objects, rt, immutable).unwrap();
                assert_eq!(converted, immutable);
                mark_persistent(converted);
                objects.end_declaration();
                assert!(objects.persistent.contains(converted as usize));
                assert_eq!(copy(&mut objects, rt, immutable).unwrap(), immutable);
                assert!(objects.stable.is_empty());

                let imported = alloc_ctor(0, 1, 0);
                ctor_set(imported, 0, mk_string("persistent immutable state"));
                mark_persistent(imported);
                assert_eq!(copy(&mut objects, rt, imported).unwrap(), imported);
                assert!(objects.persistent.contains(imported as usize));
                assert!(objects.stable.is_empty());

                let zero = level(&mut rt.host, crate::level::LevelStore::ZERO).into_raw();
                let owned_zero = copy(&mut objects, rt, zero).unwrap();
                objects.end_declaration();
                dec(owned_zero); dec(zero);

                let cell = alloc_cell(REF, bx(0), bx(0));
                let graph = alloc_ctor(0, 2, 0);
                inc(immutable);
                ctor_set(graph, 0, immutable);
                ctor_set(graph, 1, cell);
                // A graph with a mutable cell is not certified: a later copy revisits the cell.
                let first = copy(&mut objects, rt, graph).unwrap();
                objects.end_declaration();
                assert!(!objects.persistent.contains(first as usize));
                let ty = rt.elab().m.st().prop();
                let term = rt.elab().m.new_mvar(ty, crate::meta::MKind::Natural);
                // Replacing the ref's contents releases the original record. Projecting the application
                // then allocates its metavariable handle in the same size class as that record.
                let record = alloc_ctor(0, 7, 0);
                ctor_set(record, 0, alloc_cell(REF, bx(0), bx(0)));
                for i in 1..7 { ctor_set(record, i, bx(0)); }
                let argument = rt.elab().m.st().persist(ty).unwrap();
                let app = rt.elab().m.st().app(term, argument);
                let roots = alloc_ctor(0, 2, 0);
                ctor_set(roots, 0, alloc_cell(REF, record, bx(0)));
                ctor_set(roots, 1, expr(&mut rt.host, app).into_raw());
                let saved = copy(&mut objects, rt, roots).unwrap();
                let saved_app = ctor_get(saved, 1);
                assert_eq!(tag(ctor_get(saved_app, 0)), tags::MVAR as u8);
                assert_eq!(to_expr(&mut rt.host, Ref::from_raw(saved_app)).unwrap(), app);
                dec(saved); dec(roots);

                *cell_val(cell) = expr(&mut rt.host, term).into_raw();
                set_cell_context(cell, 17);
                let second = copy(&mut objects, rt, first).unwrap();
                assert_eq!(cell_context(cell), ESCAPED_CONTEXT);
                let value = *cell_val(ctor_get(second, 1));
                assert_eq!(tag(value), tags::MVAR as u8);

                let recursive_cell = alloc_cell(REF, bx(0), bx(0));
                let recursive = alloc_ctor(0, 2, 0);
                ctor_set(recursive, 0, recursive_cell);
                ctor_set(recursive, 1, expr(&mut rt.host, term).into_raw());
                inc(recursive);
                *cell_val(recursive_cell) = recursive;
                let copied = copy(&mut objects, rt, recursive).unwrap();
                assert_ne!(copied, recursive);
                assert_eq!(*cell_val(recursive_cell), copied);
                assert_eq!(ctor_get(copied, 0), recursive_cell);
                assert_eq!(tag(ctor_get(copied, 1)), tags::MVAR as u8);
                *cell_val(recursive_cell) = bx(0);
                dec(copied);
                dec(copied);
                dec(recursive);
                objects.end_declaration();
                rt.host.hs.end_declaration();
                assert_eq!(tag(value), tags::MVAR as u8);
                dec(second);
                dec(graph);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

}
