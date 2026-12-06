//! Declaration-time environments for Lean's generic realization cache.
use super::*;
use std::rc::{Rc, Weak};

pub(in crate::elab::lean_meta) const K_MODULES: usize = 15;
const SCOPE_BITS: usize = 32;
const EPOCH_MASK: usize = (1 << SCOPE_BITS) - 1;
pub(super) const FROZEN: usize = 1 << 63;
const BOOTSTRAP_CONTEXT: usize = ESCAPED_CONTEXT - 1;

#[derive(Default)]
pub(super) struct Scopes {
    contexts: Vec<Weak<Context>>,
    free_contexts: Vec<usize>,
    expired: Rc<std::cell::RefCell<Vec<usize>>>,
    retired: Rc<std::cell::RefCell<Vec<Rc<Context>>>>,
    imported: FxHashMap<u32, State>,
    /// The import roots programs' `importModules` made, by their imports ([`ImportKey`]): kept for the process.
    import_roots: FxHashMap<ImportKey, Rc<Context>>,
    /// The realization contexts `enableRealizationsForConst` made for the module's constants when they were declared, by
    /// constant, kept with their memo for the rest of the module: the environments the native elaborator gives Lean
    /// code later do not carry them.
    declared: FxHashMap<u32, State>,
    active: usize,
    invocation: usize,
    next_invocation: usize,
    objects: super::super::handles::Objects,
    native_options: Option<NativeOptions>,
    /// Constant lookups answered in frozen contexts (`lookup_constant`), by context, environment epoch, exporting
    /// view and name: the constant (retained) or none. A context does not change once frozen; its answers go when its
    /// slot expires.
    lookups: FxHashMap<(usize, usize, bool, u32), Option<O>>,
    /// Answers of the read-only extension queries in frozen contexts (`env::kept_query`), by context, environment
    /// epoch, frozen extension versions, exporting view, query, extension, name and the query's other input: the
    /// answer, and whether it is a Lean object (retained).
    queries: FxHashMap<QueryKey, (u64, bool)>,
}

pub(super) type QueryKey = (usize, usize, usize, usize, bool, u8, usize, u32, u64);

struct NativeOptions {
    source: O,
    value: crate::meta::Opts,
}

impl Drop for NativeOptions {
    fn drop(&mut self) { dec(self.source); }
}

struct Context {
    module: Name,
    module_file: bool,
    native: crate::meta::realize::Environment,
    records: super::super::Records,
    realization_barriers: Vec<Rc<Vec<Name>>>,
    view: View,
    epoch: usize,
    template: State,
    /// Whether the context's extensions have their imported states: all but an import root's that a program's
    /// `importModules` made without `loadExts`, whose extensions have their initial states, as Lean's do.
    extensions_loaded: bool,
    /// The extension states built in the context because its view lacks them, by extension index: its view and
    /// records are frozen, so each is built once.
    built: std::cell::RefCell<FxHashMap<usize, State>>,
    /// The extension view the last lookup in the context left, which the next starts from ([`with_query_scope`]):
    /// a lookup logs no records, so the states it built are the context's.
    query_view: std::cell::RefCell<Option<View>>,
    /// The `const2ModIdx` of the context's module, materialized once (`context_const2modidx`): Lean code borrows its
    /// fields as long as the context lives.
    const2modidx: std::cell::OnceCell<State>,
    _slot: ContextSlot,
}

struct ContextSlot {
    id: usize,
    expired: Rc<std::cell::RefCell<Vec<usize>>>,
}

impl Drop for ContextSlot {
    fn drop(&mut self) { self.expired.borrow_mut().push(self.id); }
}

/// Native-backed environment fields retain their declaration-time context. Finalizers enqueue their roots;
/// releasing the context's Lean values runs outside the runtime's external-object finalization walk.
pub(super) struct Root {
    id: usize,
    context: Option<Rc<Context>>,
    retired: Rc<std::cell::RefCell<Vec<Rc<Context>>>>,
}

impl Drop for Root {
    fn drop(&mut self) {
        self.retired.borrow_mut().push(self.context.take().expect("a live context root"));
    }
}

unsafe fn drop_root(data: usize) { drop(unsafe { Box::from_raw(data as *mut Root) }); }

/// Lean objects by extension index, each retained by the map.
pub(in crate::elab::lean_meta) struct Retained<V: Held>(FxHashMap<usize, V>);

/// A map value holding a Lean object.
pub(in crate::elab::lean_meta) trait Held: Copy {
    fn object(&self) -> O;
}
impl Held for O {
    fn object(&self) -> O { *self }
}
impl Held for (O, usize) {
    fn object(&self) -> O { self.0 }
}

impl<V: Held> Default for Retained<V> {
    fn default() -> Self { Self(FxHashMap::default()) }
}
impl<V: Held> Clone for Retained<V> {
    fn clone(&self) -> Self {
        for v in self.0.values() { inc(v.object()); }
        Self(self.0.clone())
    }
}
impl<V: Held> Drop for Retained<V> {
    fn drop(&mut self) {
        for v in self.0.values() { dec(v.object()); }
    }
}
impl<V: Held> std::ops::Deref for Retained<V> {
    type Target = FxHashMap<usize, V>;
    fn deref(&self) -> &Self::Target { &self.0 }
}
impl<V: Held> std::ops::DerefMut for Retained<V> {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.0 }
}
impl<'a, V: Held> IntoIterator for &'a Retained<V> {
    type Item = (&'a usize, &'a V);
    type IntoIter = std::collections::hash_map::Iter<'a, usize, V>;
    fn into_iter(self) -> Self::IntoIter { self.0.iter() }
}

/// The extension view's states and logs, copied on write: a saved view shares them with the current one until
/// either changes.
#[derive(Default)]
pub(super) struct View {
    base: ExtensionStates,
    envs: FxHashMap<u32, State>,
    current_epoch: usize,
    frames_epoch: usize,
    forwarded_prefix: Option<usize>,
    forwarded_exts: Option<State>,
    added_at: BoundConstants,
    consts: FxHashMap<u32, (super::ConstVersion, O)>,
    dependency_layer: usize,
    layers_ready: bool,
    main_module: Option<ModuleId>,
    order: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    scoped_dependency_layer: usize,
    scoped_entries_layer: usize,
    scope_log: Shared<Vec<ScopeOp>>,
    scope_seen: Shared<FxHashMap<usize, usize>>,
    initial: Shared<rustc_hash::FxHashSet<usize>>,
    replay_local: Shared<rustc_hash::FxHashSet<usize>>,
    record_module: Option<(Name, String)>,
    visible: Option<crate::shared::Shared<FxHashMap<usize, bool>>>,
    module_error: Option<String>,
    project: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    carried: Shared<rustc_hash::FxHashSet<usize>>,
    entries_layer: usize,
    applied: Shared<Retained<(O, usize)>>,
    found: super::Found,
    checked_env: Option<CheckedEnvironment>,
    record_layers: Shared<Vec<super::BoundRecordLayer>>,
    layered_bases: Shared<FxHashMap<usize, (State, usize, usize)>>,
}

impl Clone for View {
    fn clone(&self) -> Self {
        let out = Self {
            base: self.base.clone(), envs: self.envs.clone(), current_epoch: self.current_epoch, frames_epoch: self.frames_epoch, forwarded_prefix: self.forwarded_prefix, forwarded_exts: self.forwarded_exts.clone(), added_at: self.added_at.clone(),
            consts: self.consts.clone(), dependency_layer: self.dependency_layer, layers_ready: self.layers_ready,
            main_module: self.main_module, order: self.order.clone(), scoped_dependency_layer: self.scoped_dependency_layer,
            scoped_entries_layer: self.scoped_entries_layer, scope_log: self.scope_log.clone(), scope_seen: self.scope_seen.clone(),
            initial: self.initial.clone(), replay_local: self.replay_local.clone(),
            record_module: self.record_module.clone(), visible: self.visible.clone(), module_error: self.module_error.clone(),
            project: self.project.clone(), carried: self.carried.clone(), entries_layer: self.entries_layer,
            applied: self.applied.clone(), found: self.found.clone(), checked_env: self.checked_env.clone(),
            record_layers: self.record_layers.clone(), layered_bases: self.layered_bases.clone(),
        };
        for &(_, s) in out.consts.values() { inc(s); }
        out
    }
}

impl Drop for View {
    fn drop(&mut self) {
        for &(_, s) in self.consts.values() { dec(s); }
    }
}

impl View {
    fn take(exts: &mut Exts) -> Self {
        let mut view = Self::default();
        view.swap(exts);
        view
    }
    pub(super) fn swap(&mut self, exts: &mut Exts) {
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(std::mem::swap(&mut self.$f, &mut exts.$f);)* } }
        fields!(base, envs, current_epoch, frames_epoch, forwarded_prefix, forwarded_exts, added_at, consts, dependency_layer, layers_ready,
            main_module, order, scoped_dependency_layer, scoped_entries_layer, scope_log, scope_seen, initial,
            replay_local, record_module, visible, module_error, project, carried,
            entries_layer, applied, found, checked_env, record_layers, layered_bases);
        super::super::set_log_epoch(exts.current_epoch);
    }
    /// The current view, its derived lookups left out: they start empty in an isolated realization or a
    /// restored view, and the caller keeps its warmed caches.
    pub(super) fn capture(exts: &Exts) -> Self {
        Self {
            base: exts.base.clone(), envs: Default::default(), current_epoch: exts.current_epoch, frames_epoch: exts.frames_epoch, forwarded_prefix: exts.forwarded_prefix, forwarded_exts: exts.forwarded_exts.clone(), added_at: exts.added_at.clone(),
            consts: Default::default(), dependency_layer: exts.dependency_layer, layers_ready: exts.layers_ready,
            main_module: exts.main_module, order: exts.order.clone(), scoped_dependency_layer: exts.scoped_dependency_layer,
            scoped_entries_layer: exts.scoped_entries_layer, scope_log: exts.scope_log.clone(), scope_seen: exts.scope_seen.clone(),
            initial: exts.initial.clone(), replay_local: exts.replay_local.clone(),
            record_module: exts.record_module.clone(), visible: exts.visible.clone(), module_error: exts.module_error.clone(),
            project: exts.project.clone(), carried: exts.carried.clone(), entries_layer: exts.entries_layer,
            applied: exts.applied.clone(), found: Default::default(), checked_env: None,
            record_layers: exts.record_layers.clone(), layered_bases: exts.layered_bases.clone(),
        }
    }
    /// Make this view's extension states the current ones and keep the current ones here: the extension states and
    /// scope changes, the record bookkeeping, the import view they are of, and the environment objects made from them.
    /// The constants view (the epochs, the bindings and the lookups made of them) stays: an environment object's
    /// constants are its own, its epoch and bindings, and a constant it saw that left the engine since is a retired
    /// form of its binding. Swapping again goes back.
    pub(super) fn swap_extensions(&mut self, exts: &mut Exts) {
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(std::mem::swap(&mut self.$f, &mut exts.$f);)* } }
        fields!(base, envs, forwarded_exts, dependency_layer, layers_ready, main_module, order, scoped_dependency_layer,
            scoped_entries_layer, scope_log, scope_seen, initial, replay_local, record_module, visible, module_error, project,
            carried, entries_layer, applied, record_layers, layered_bases);
    }
    /// Whether the current extension states (`swap_extensions`) are this view's, captured and not changed since.
    pub(super) fn extensions_current(&self, exts: &Exts) -> bool {
        let same = |a: &Option<Shared<FxHashMap<usize, bool>>>, b: &Option<Shared<FxHashMap<usize, bool>>>| match (a, b) {
            (Some(a), Some(b)) => Shared::ptr_eq(a, b),
            (a, b) => a.is_none() && b.is_none(),
        };
        self.base.ptr_eq(&exts.base) && self.forwarded_exts == exts.forwarded_exts
            && self.dependency_layer == exts.dependency_layer && self.layers_ready == exts.layers_ready
            && self.main_module == exts.main_module && Shared::ptr_eq(&self.order, &exts.order) && self.scoped_dependency_layer == exts.scoped_dependency_layer
            && self.scoped_entries_layer == exts.scoped_entries_layer && Shared::ptr_eq(&self.scope_log, &exts.scope_log)
            && Shared::ptr_eq(&self.scope_seen, &exts.scope_seen) && Shared::ptr_eq(&self.initial, &exts.initial)
            && Shared::ptr_eq(&self.replay_local, &exts.replay_local) && self.record_module == exts.record_module
            && same(&self.visible, &exts.visible) && self.module_error == exts.module_error
            && Shared::ptr_eq(&self.project, &exts.project) && Shared::ptr_eq(&self.carried, &exts.carried)
            && self.entries_layer == exts.entries_layer && Shared::ptr_eq(&self.applied, &exts.applied)
            && Shared::ptr_eq(&self.record_layers, &exts.record_layers) && Shared::ptr_eq(&self.layered_bases, &exts.layered_bases)
    }
    /// Whether the current view is this one, captured and not changed since.
    pub(super) fn is_current(&self, exts: &Exts) -> bool {
        let same = |a: &Option<Shared<FxHashMap<usize, bool>>>, b: &Option<Shared<FxHashMap<usize, bool>>>| match (a, b) {
            (Some(a), Some(b)) => Shared::ptr_eq(a, b),
            (a, b) => a.is_none() && b.is_none(),
        };
        self.base.ptr_eq(&exts.base) && self.current_epoch == exts.current_epoch && self.frames_epoch == exts.frames_epoch && self.forwarded_prefix == exts.forwarded_prefix && self.forwarded_exts == exts.forwarded_exts && self.added_at.ptr_eq(&exts.added_at)
            && self.dependency_layer == exts.dependency_layer && self.layers_ready == exts.layers_ready
            && self.main_module == exts.main_module && Shared::ptr_eq(&self.order, &exts.order) && self.scoped_dependency_layer == exts.scoped_dependency_layer
            && self.scoped_entries_layer == exts.scoped_entries_layer && Shared::ptr_eq(&self.scope_log, &exts.scope_log)
            && Shared::ptr_eq(&self.scope_seen, &exts.scope_seen) && Shared::ptr_eq(&self.initial, &exts.initial)
            && Shared::ptr_eq(&self.replay_local, &exts.replay_local) && self.record_module == exts.record_module
            && same(&self.visible, &exts.visible) && self.module_error == exts.module_error
            && Shared::ptr_eq(&self.project, &exts.project) && Shared::ptr_eq(&self.carried, &exts.carried)
            && self.entries_layer == exts.entries_layer && Shared::ptr_eq(&self.applied, &exts.applied)
            && Shared::ptr_eq(&self.record_layers, &exts.record_layers) && Shared::ptr_eq(&self.layered_bases, &exts.layered_bases)
    }
}

impl Exts {
    pub(in crate::elab::lean_meta) fn bootstrapping() -> Self {
        Self { realizations: Scopes { invocation: BOOTSTRAP_CONTEXT, ..Scopes::default() }, ..Self::default() }
    }

    pub(in crate::elab::lean_meta) fn finish_bootstrap(&mut self) {
        debug_assert_eq!(self.realizations.invocation, BOOTSTRAP_CONTEXT);
        self.realizations.invocation = 0;
    }
}

/// Convert the value written into a cell that outlives its invocation, replacing `previous`: as a changed extension
/// state is, sharing the parts earlier writes already certified, so that a cell updated once per command (a module's
/// list of commands, linter states) costs what changed, not what it holds.
pub(in crate::elab::lean_meta) fn retain_cell_value<C: Core>(rt: &mut Rt<H<C>>, value: O, previous: O) -> R<O> {
    if rt.host.exts.realizations.invocation == BOOTSTRAP_CONTEXT {
        // Before the elaborator attaches, values cannot contain its local handles. Any cells
        // reachable from them will have a different context from later elaboration calls.
        debug_assert!(!rt.host.has_elab());
        inc(value);
        return Ok(value);
    }
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_cell(rt, unsafe { Ref::from_raw(value) }, unsafe { Ref::from_raw(previous) });
    rt.host.exts.realizations.objects = objects;
    r.map(Obj::into_raw)
}

/// `o` (borrowed) made lasting with its immutable compound values published, so that later values sharing them
/// convert only what they add.
pub(in crate::elab::lean_meta) fn published<C: Core, T>(rt: &mut Rt<H<C>>, o: Ref<'_, T>) -> R<Obj<T>> {
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_published(rt, o.erase());
    rt.host.exts.realizations.objects = objects;
    // SAFETY: `o`'s published copy, of `o`'s type.
    r.map(|copy| unsafe { copy.cast() })
}

/// State `o` (owned) that replaces one of extension version `v`'s: lasting when the declaration made the version's
/// states lasting (`own_extension_version`).
pub(super) fn version_state_value<C: Core>(rt: &mut Rt<H<C>>, v: usize, o: O) -> R<O> {
    if !rt.host.exts.realizations.objects.owned_versions.contains_key(&v) { return Ok(o); }
    let o = State(o);
    let lasting = published(rt, o.ref_handle());
    drop(o);
    let lasting = lasting?;
    rt.host.exts.realizations.objects.owned_states.insert(lasting.borrow().addr());
    Ok(lasting.into_raw())
}

/// Make a borrowed value lasting, preserving immutable or persistent objects and copying shared mutable objects.
pub(in crate::elab::lean_meta) fn owned<C: Core, T>(rt: &mut Rt<H<C>>, value: Ref<'_, T>) -> R<Obj<T>> {
    owned_state(rt, value.raw()).map(|(value, _)| unsafe { Obj::from_raw(value).cast() })
}

fn owned_state<C: Core>(rt: &mut Rt<H<C>>, o: O) -> R<(O, bool)> {
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_immutable_indexed(rt, unsafe { Ref::from_raw(o) });
    rt.host.exts.realizations.objects = objects;
    r.map(|(value, stable)| (value.into_raw(), stable))
}

pub(super) fn updated_state<C: Core>(rt: &mut Rt<H<C>>, o: O, previous: O) -> R<(O, bool)> {
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_delta(rt, unsafe { Ref::from_raw(o) }, unsafe { Ref::from_raw(previous) });
    rt.host.exts.realizations.objects = objects;
    r.map(|(value, stable)| (value.into_raw(), stable))
}

pub(super) fn imported_state<C: Core>(rt: &mut Rt<H<C>>, input: &State, previous: O) -> R<O> {
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_import(rt, unsafe { Ref::from_raw(input.0) }, unsafe { Ref::from_raw(previous) });
    rt.host.exts.realizations.objects = objects;
    r.map(Obj::into_raw)
}

impl Scopes {
    pub(super) fn objects_mut(&mut self) -> &mut super::super::handles::Objects { &mut self.objects }
    pub(super) fn retained_contexts(&self) -> usize { self.contexts.iter().filter(|c| c.strong_count() > 0).count() }
    pub(super) fn end_declaration(&mut self) { self.objects.end_declaration(); }
    pub(super) fn active(&self) -> usize { self.active }
    pub(super) fn finish_initializers(&mut self, module: Name) { self.imported.remove(&module.0); }
    pub(super) fn end_module(&mut self) {
        self.objects.end_module();
        self.declared.clear();
    }
    pub(super) fn forget_imported(&mut self) {
        self.objects.end_declaration();
        self.imported.clear();
        self.declared.clear();
    }
    pub(super) fn collect(&mut self) -> bool {
        let mut collected = false;
        loop {
            let expired = std::mem::take(&mut *self.expired.borrow_mut());
            let any_expired = !expired.is_empty();
            for &id in &expired {
                self.lookups.retain(|k, v| {
                    if k.0 != id { return true; }
                    if let Some(o) = *v { dec(o); }
                    false
                });
                self.queries.retain(|k, &mut (v, object)| {
                    if k.0 != id { return true; }
                    if object { dec(v as O); }
                    false
                });
            }
            for id in expired {
                debug_assert_eq!(self.contexts[id - 1].strong_count(), 0);
                // Weak references keep the entire Context allocation reserved after its fields die.
                // No native environment field can refer to the slot once the last context owner dies.
                self.contexts[id - 1] = Weak::new();
                self.free_contexts.push(id);
            }
            let retired = std::mem::take(&mut *self.retired.borrow_mut());
            if retired.is_empty() && !any_expired { break; }
            collected = true;
            drop(retired);
        }
        collected
    }
    /// The answer of a lookup `lookup_constant` made in a frozen context, if it made it (the constant borrowed).
    pub(super) fn lookup(&self, key: (usize, usize, bool, u32)) -> Option<Option<O>> {
        self.lookups.get(&key).copied()
    }
    /// Keep a frozen context's lookup answer (`value` retained).
    pub(super) fn keep_lookup(&mut self, key: (usize, usize, bool, u32), value: Option<O>) {
        if let Some(o) = value { inc(o); }
        if let Some(Some(old)) = self.lookups.insert(key, value) { dec(old); }
    }
    /// The answer of a query `kept_query` answered in a frozen context, if it did (an object borrowed).
    pub(super) fn query(&self, key: QueryKey) -> Option<u64> {
        self.queries.get(&key).map(|&(v, _)| v)
    }
    /// Keep a frozen context's query answer (`value` retained when it is a Lean object).
    pub(super) fn keep_query(&mut self, key: QueryKey, value: u64, object: bool) {
        let object = object && !is_scalar(value as O);
        if object { inc(value as O); }
        if let Some((old, true)) = self.queries.insert(key, (value, object)) { dec(old as O); }
    }
    pub(super) fn root(&self, id: usize) -> Root {
        Root { id, context: Some(self.context(id)), retired: self.retired.clone() }
    }
    fn context(&self, id: usize) -> Rc<Context> {
        self.contexts[id - 1].upgrade().expect("a referenced realization context")
    }
    fn modules(&self, id: usize) -> O {
        if id == 0 { return unsafe { alloc_external(K_MODULES, 0) }; }
        let root = Box::into_raw(Box::new(self.root(id)));
        unsafe { alloc_external_owned(K_MODULES, root as usize, drop_root) }
    }
}

/// Reconstruct a saved environment without a self-reference from its context to its own native fields.
pub(super) fn active_environment<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> Option<State> {
    let id = rt.host.exts.realizations.active;
    if id == 0 { return None; }
    let context = rt.host.exts.realizations.context(id);
    (context.module == module).then(|| State(frozen_environment(rt, id, context.template.0, context.epoch)))
}

/// The module of context `id`'s environments: the build's current one for none (0).
pub(super) fn context_module<C: Core>(rt: &mut Rt<H<C>>, id: usize) -> Name {
    if id == 0 { rt.elab().module } else { rt.host.exts.realizations.context(id).module }
}

/// Whether context `id` is of an import root's environment ([`import_root_environment`]): the root's own, or a branch
/// Lean code made of it, of the root's module.
pub(super) fn in_import_root<C: Core>(rt: &Rt<H<C>>, id: usize) -> bool {
    if id == 0 { return false; }
    let module = rt.host.exts.realizations.context(id).module;
    rt.host.exts.realizations.import_roots.values().any(|c| c.module == module)
}

/// Whether the running context's extensions have their imported states ([`Context::extensions_loaded`]).
pub(super) fn extensions_loaded<C: Core>(rt: &Rt<H<C>>) -> bool {
    let id = rt.host.exts.realizations.active;
    id == 0 || rt.host.exts.realizations.context(id).extensions_loaded
}

pub(in crate::elab::lean_meta) fn cell_context<C: Core>(rt: &Rt<H<C>>) -> &usize { &rt.host.exts.realizations.invocation }

pub(super) fn with_epoch_data(env: O, epoch: usize) -> usize { scope(env) << SCOPE_BITS | epoch }

pub(super) fn epoch(data: usize) -> usize { data & EPOCH_MASK }
pub(super) fn scope(env: O) -> usize {
    unsafe {
        let kernel = if ctor_num_objs(env) == 6 { env } else { ctor_get(ctor_get(env, 0), 0) };
        constants_data(ctor_get(kernel, 0)) >> SCOPE_BITS
    }
}

pub(super) fn extension_scope<C: Core>(rt: &Rt<H<C>>, version: usize) -> usize {
    if version & FROZEN != 0 { version & !FROZEN }
    else if version == 0 { 0 }
    else { rt.host.exts.version_scopes[version - 1] }
}

pub(super) fn version_state<C: Core>(rt: &Rt<H<C>>, v: usize, i: usize) -> Option<O> {
    if v == 0 { return None; }
    if v & FROZEN != 0 {
        let id = v & !FROZEN;
        if rt.host.exts.realizations.active == id { rt.host.exts.base.get(&i).map(|s| s.0) }
        else { rt.host.exts.realizations.context(id).view.base.get(&i).map(|s| s.0) }
    } else {
        rt.host.exts.versions[v - 1].get(&i).map(|s| s.0)
    }
}

pub(super) fn version_states<C: Core>(rt: &Rt<H<C>>, v: usize) -> ExtensionStates {
    if v == 0 { ExtensionStates::default() }
    else if v & FROZEN != 0 {
        let id = v & !FROZEN;
        let context;
        let base = if rt.host.exts.realizations.active == id { &rt.host.exts.base }
            else { context = rt.host.exts.realizations.context(id); &context.view.base };
        base.clone()
    } else { rt.host.exts.versions[v - 1].clone() }
}

/// A Lean frame can carry transient states in its version overlay until it escapes.
fn capture_version_state<C: Core>(rt: &mut Rt<H<C>>, base: &mut ExtensionStates, i: usize, input: State) -> R<()> {
    if base.get(&i).is_none_or(|state| state.0 != input.0) {
        let prior = base.get(&i).map_or(bx(0), |s| s.0);
        base.insert(i, State(updated_state(rt, input.0, prior)?.0));
    }
    Ok(())
}

/// Capture the module's persistent roots with the extension changes visible on this branch: in the environment's own
/// context, whose module and view the branch's are (an environment after import's, or an import root's).
pub(super) fn freeze<C: Core>(rt: &mut Rt<H<C>>, env: O, imported: bool) -> R<O> {
    with_scope(rt, scope(env), |rt| {
        let context = freeze_context(rt, env, imported, environment_template(env))?;
        Ok(frozen_environment(rt, context._slot.id, env, context.epoch))
    })
}

/// `freeze` of a kernel environment (borrowed), whose context rebuilds environments from `template`.
fn freeze_kernel<C: Core>(rt: &mut Rt<H<C>>, kenv: O, template: State) -> R<O> {
    let context = freeze_context(rt, kenv, false, template)?;
    Ok(frozen_kernel(rt, context._slot.id, kenv, context.epoch))
}

/// A context of the current branch for environment `env` (an `Environment` or a `Kernel.Environment`, borrowed), at
/// the constants epoch of `env`: the registry holds it weakly, so the caller keeps it until an environment does.
fn freeze_context<C: Core>(rt: &mut Rt<H<C>>, env: O, imported: bool, template: State) -> R<Rc<Context>> {
    let module = rt.elab().module;
    let native = rt.elab().m.realization_environment(imported);
    let module_file = rt.elab().module_file;
    let mut view = View::capture(&mut rt.host.exts);
    view.forwarded_prefix = None;
    view.forwarded_exts = None;
    // A realization's records are the realized declarations', whatever layer it runs in.
    view.record_layers = Default::default();
    view.layered_bases = Default::default();
    let version = exts_version(env_exts(env)?)?;
    sync_version(rt, version)?;
    if version > 0 && version & FROZEN == 0 {
        for (i, state) in rt.host.exts.versions[version - 1].clone() {
            capture_version_state(rt, &mut view.base, i, state)?;
        }
    }
    // A kernel environment is the checked one.
    let checked = if unsafe { ctor_num_objs(env) } == 6 { State::retain(env_exts(env)?) } else { State(checked_exts(rt, env)?) };
    let checked_version = exts_version(checked.0)?;
    sync_version(rt, checked_version)?;
    if checked_version & FROZEN != 0 {
        let checked = version_states(rt, checked_version);
        if !checked.ptr_eq(&view.base) {
            for &i in &rt.host.exts.checked_extensions {
                if let Some(state) = checked.get(&i) {
                    view.base.insert(i, state.clone());
                }
            }
        }
    } else if checked_version != version && checked_version != 0 {
        for (i, state) in version_states(rt, checked_version) {
            if rt.host.exts.checked_extensions.contains(&i) {
                capture_version_state(rt, &mut view.base, i, state)?;
            }
        }
    }
    let mut records = super::super::RECORDS.with(|r| r.borrow().clone());
    if imported {
        let current = rt.elab().m.st_ref().names.display(module);
        if let Some(&image) = rt.host.exts.module_indices.get(&current) {
            if let Some(visible) = &mut view.visible { visible.remove(&image); }
        }
        let current_id = rt.host.exts.module_names.ids.get(current.as_str()).copied();
        view.project.retain(|(m, _)| Some(*m) != current_id);
        view.order.retain(|(m, _)| Some(*m) != current_id);
        records.remove(&current);
        view.base.clear();
        view.initial = Default::default();
        view.replay_local = Default::default();
        view.applied = Default::default();
        view.carried = Default::default();
        view.layers_ready = false;
        view.dependency_layer = 0;
        view.entries_layer = 0;
        view.scoped_dependency_layer = 0;
        view.scoped_entries_layer = 0;
    }
    let epoch = env_epoch(env);
    let realization_barriers = if imported { Vec::new() } else { rt.elab().realization_barriers.clone() };
    Ok(register_context(rt, |_slot| Context { module, module_file, native, records, view, realization_barriers,
        epoch, template, extensions_loaded: true, built: Default::default(), query_view: Default::default(), const2modidx: Default::default(), _slot }))
}

/// A new context in a free slot of the registry, which holds it weakly.
fn register_context<C: Core>(rt: &mut Rt<H<C>>, context: impl FnOnce(ContextSlot) -> Context) -> Rc<Context> {
    let scopes = &mut rt.host.exts.realizations;
    let id = scopes.free_contexts.pop().unwrap_or(scopes.contexts.len() + 1);
    let context = Rc::new(context(ContextSlot { id, expired: scopes.expired.clone() }));
    if id <= scopes.contexts.len() {
        scopes.contexts[id - 1] = Rc::downgrade(&context);
    } else {
        scopes.contexts.push(Rc::downgrade(&context));
    }
    context
}

/// The environment a running program's `Lean.importModules` makes, of import root `root` (`Core::import_root`), whose
/// native environment is `native` and whose module view is `view`, `order` its import order (`Meta::module_view`,
/// `Meta::module_import_order` of the root). It is a context of its own, as an environment after import is: its view
/// the root's imports' (as `freeze_context` makes the imported view of the current module), with the records of the
/// modules it sees and no extension state yet, which it builds in itself (`context_state`). Its header has the trust
/// level `trust_level` and no main module, and its realizations the options `opts` (borrowed). With `load_exts`, the
/// `[init]` declarations of the modules it imports that have not run run first (`run_initializers`), as Lean's
/// `runInitAttrs` does at import, and its extensions have their imported states; without, their initial states. `Err`:
/// the `IO.Error` an initializer threw, owned; the root is then not kept for another import of the same key, which
/// runs the initializers not reached.
pub(super) fn import_root_environment<C: Core>(rt: &mut Rt<H<C>>, root: Name, native: crate::meta::realize::Environment,
    view: &[(String, bool)], order: &[(String, bool)], key: ImportKey, opts: O) -> R<Result<O, O>> {
    let (trust_level, load_exts) = (key.2, key.3);
    let header = unsafe {
        let h = copy_ctor(header(rt, root)?.0);
        dec(ctor_get(h, 0));
        ctor_set(h, 0, bx(0));
        *(ctor_scalar(h, 7, 0) as *mut u32) = trust_level;
        h
    };
    let consts = constants_object(&rt.host.exts, rt.host.exts.current_epoch, &rt.host.exts.added_at);
    let exts = rt.host.exts.version_object(0);
    let fresh = State(new_environment(rt, consts, exts, header)?);
    let template = environment_template(fresh.0);
    let mut root_view = View::capture(&rt.host.exts);
    root_view.forwarded_prefix = None;
    root_view.forwarded_exts = None;
    root_view.record_layers = Default::default();
    root_view.layered_bases = Default::default();
    let (visible, project, missing) = view_modules(rt, view);
    root_view.visible = Some(visible.into());
    root_view.project = project.into();
    root_view.module_error = missing;
    let order: Vec<(ModuleId, bool)> = order.iter().map(|(m, private)| (rt.host.exts.intern_module(m), *private)).collect();
    root_view.main_module = order.last().map(|&(m, _)| m);
    root_view.order = order.into();
    root_view.base.clear();
    root_view.initial = Default::default();
    root_view.replay_local = Default::default();
    root_view.applied = Default::default();
    root_view.carried = Default::default();
    root_view.scope_log = Default::default();
    root_view.scope_seen = Default::default();
    root_view.record_module = None;
    root_view.layers_ready = false;
    // The root has no constants of its own: the build module's added ones are not its.
    root_view.added_at = Default::default();
    let seen: FxHashSet<&str> = view.iter().map(|(m, _)| m.as_str()).collect();
    let mut records = super::super::RECORDS.with(|r| r.borrow().clone());
    records.retain(|m, _| seen.contains(m.as_str()));
    root_view.swap(&mut rt.host.exts);
    let outer_records = super::super::RECORDS.with(|r| r.replace(records.clone()));
    ensure_import_layers(rt);
    super::super::RECORDS.with(|r| r.replace(outer_records));
    root_view.swap(&mut rt.host.exts);
    let epoch = rt.host.exts.current_epoch;
    let module_file = rt.elab().module_file;
    let context = register_context(rt, |_slot| Context { module: root, module_file, native, records, view: root_view,
        realization_barriers: Vec::new(), epoch, template, extensions_loaded: load_exts, built: Default::default(), query_view: Default::default(), const2modidx: Default::default(), _slot });
    let env = State(root_environment(rt, &context, opts)?);
    rt.host.exts.realizations.import_roots.insert(key.clone(), context.clone());
    if load_exts && let Err(e) = with_scope(rt, context._slot.id, |rt| run_initializers(rt, root))? {
        rt.host.exts.realizations.import_roots.remove(&key);
        return Ok(Err(e));
    }
    Ok(Ok(env.into_object()))
}

/// The imports of a program's `importModules` that name its import root: each import (module, public, all, meta),
/// the import level, the trust level and whether with the extensions.
pub(super) type ImportKey = (Vec<(Name, bool, bool, bool)>, super::OLeanLevel, u32, bool);

/// The environment of the import root of `key` a program's `importModules` made before, if any, with the realization
/// options `opts` (borrowed): the import of the same modules again, at the same level and trust, with or without the
/// extensions as before, is the same context.
pub(super) fn reused_import_root<C: Core>(rt: &mut Rt<H<C>>, key: &ImportKey, opts: O) -> R<Option<O>> {
    let Some(context) = rt.host.exts.realizations.import_roots.get(key).cloned() else { return Ok(None) };
    root_environment(rt, &context, opts).map(Some)
}

/// A new environment of import root context `context`, as `finalizeImport` makes one: of its own realization context,
/// of its frozen self, the options `opts` (borrowed) and an empty realization map, with the header extension states of
/// the root's import level.
fn root_environment<C: Core>(rt: &mut Rt<H<C>>, context: &Rc<Context>, opts: O) -> R<O> {
    let id = context._slot.id;
    let f = rt.host.fns.realization_helpers[1];
    let map = helper(rt, f, &[bx(0)])?;
    let saved = frozen_environment(rt, id, context.template.0, context.epoch);
    inc(opts);
    inc(map);
    let is_module = unsafe { *ctor_scalar(super::header(rt, context.module)?.0, 7, 4) != 0 };
    let saved = super::at_import_level(rt, context.module, is_module, State(saved))?.into_object();
    let realization = mk(0, &[saved, opts, unsafe { alloc_cell(REF, map, bx(0)) }], 0);
    let env = unsafe {
        let env = frozen_environment(rt, id, context.template.0, context.epoch);
        dec(ctor_get(env, 5));
        ctor_set(env, 5, some(realization));
        dec(ctor_get(env, 6));
        ctor_set(env, 6, map);
        env
    };
    super::at_import_level(rt, context.module, is_module, State(env)).map(State::into_object)
}

/// The environment fields not supplied by the saved native view. The template stays internal until
/// `frozen_environment` installs the context's constants, module index and extension version.
fn environment_template(env: O) -> State {
    unsafe {
        let kernel = copy_ctor(ctor_get(ctor_get(env, 0), 0));
        for field in [0, 2, 3] {
            dec(ctor_get(kernel, field));
            ctor_set(kernel, field, bx(0));
        }
        inc(kernel);
        let base = mk(0, &[kernel, kernel], 0);
        let copy = copy_ctor(env);
        dec(ctor_get(copy, 0));
        ctor_set(copy, 0, base);
        for field in [1, 2] {
            dec(ctor_get(copy, field));
            ctor_set(copy, field, bx(0));
        }
        let map = super::async_consts::template_async_consts_map(ctor_get(copy, 3));
        dec(ctor_get(copy, 3));
        ctor_set(copy, 3, map);
        State(copy)
    }
}

/// Kernel environment `kenv` (borrowed) as context `id` has it at constants epoch `epoch`.
fn frozen_kernel<C: Core>(rt: &mut Rt<H<C>>, id: usize, kenv: O, epoch: usize) -> O {
    assert!(epoch <= EPOCH_MASK && id < 1 << 31);
    unsafe {
        let kcopy = copy_ctor(kenv);
        dec(ctor_get(kcopy, 0));
        ctor_set(kcopy, 0, constants_object(&rt.host.exts, id << SCOPE_BITS | epoch, &rt.host.exts.realizations.context(id).view.added_at));
        dec(ctor_get(kcopy, 2));
        ctor_set(kcopy, 2, rt.host.exts.realizations.modules(id));
        dec(ctor_get(kcopy, 3));
        ctor_set(kcopy, 3, rt.host.exts.version_object(FROZEN | id));
        dec(ctor_get(kcopy, 4));
        ctor_set(kcopy, 4, alloc_external(K_IR_EXTS, id));
        kcopy
    }
}

fn frozen_environment<C: Core>(rt: &mut Rt<H<C>>, id: usize, env: O, epoch: usize) -> O {
    let kcopy = frozen_kernel(rt, id, unsafe { ctor_get(ctor_get(env, 0), 0) }, epoch);
    let frozen = unsafe {
        let exts = ctor_get(kcopy, 3);
        inc(kcopy);
        inc(kcopy);
        let base = mk(0, &[kcopy, kcopy], 0);
        let copy = copy_ctor(env);
        dec(ctor_get(copy, 0)); ctor_set(copy, 0, base);
        dec(ctor_get(copy, 1)); inc(exts); ctor_set(copy, 1, exts);
        dec(ctor_get(copy, 2)); ctor_set(copy, 2, completed_task(kcopy, rt.tasks.owner_id()));
        let map = super::async_consts::async_consts_map(&mut rt.host.exts, ctor_get(kcopy, 0), ctor_get(env, 3));
        dec(ctor_get(copy, 3)); ctor_set(copy, 3, map);
        copy
    };
    frozen
}

/// The ids of module `module`'s records logged after revision `since` that context `id`'s log held when it was frozen.
pub(super) fn context_record_ids<C: Core>(rt: &Rt<H<C>>, id: usize, module: &str, since: usize) -> rustc_hash::FxHashSet<u64> {
    let ctx = rt.host.exts.realizations.context(id);
    ctx.records.get(module).map(|log| log.entries.iter().rev().take_while(|l| l.id as usize > since).map(|l| l.id).collect())
        .unwrap_or_default()
}

pub(super) fn with_scope<C: Core, T>(rt: &mut Rt<H<C>>, id: usize, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    if id == 0 || rt.host.exts.realizations.active == id { return f(rt); }
    isolated_scope(rt, id, false, f)
}

/// [`with_scope`] for a lookup in the environment `env` (borrowed): entering another context, the lookup starts from
/// the extension states the context's earlier lookups built, and leaves those it builds for the next one, unless it
/// logged records.
pub(super) fn with_query_scope<C: Core, T>(rt: &mut Rt<H<C>>, env: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let id = scope(env);
    if id == 0 || rt.host.exts.realizations.active == id { return f(rt); }
    isolated_scope(rt, id, true, f)
}

fn isolated_scope<C: Core, T>(rt: &mut Rt<H<C>>, id: usize, query: bool, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let ctx = rt.host.exts.realizations.context(id);
    let core = rt.elab().m.fork_realization(&ctx.native);
    // The fork shares the caller's term store and so its name table.
    let kinds = rt.elab().k.clone();
    let mut elab = crate::elab::Elab::with_kinds(core, kinds);
    elab.module = ctx.module;
    elab.module_file = ctx.module_file;
    elab.realization_barriers.clone_from(&ctx.realization_barriers);
    // The realization's work is a command of its own: the records logged from now on are its.
    elab.begin_command_records();
    let outer = rt.host.replace_elab(&mut elab);
    let mut view = query.then(|| ctx.query_view.borrow_mut().take()).flatten().unwrap_or_else(|| ctx.view.clone());
    view.swap(&mut rt.host.exts);
    let revision = super::super::record_revision();
    let records = super::super::RECORDS.with(|r| r.replace(ctx.records.clone()));
    let active = std::mem::replace(&mut rt.host.exts.realizations.active, id);
    let scopes = &mut rt.host.exts.realizations;
    scopes.next_invocation = scopes.next_invocation.checked_add(1).expect("realization context identities");
    assert!(scopes.next_invocation < BOOTSTRAP_CONTEXT);
    let invocation = std::mem::replace(&mut scopes.invocation, scopes.next_invocation);
    let mut names = super::super::handles::Handles::default();
    rt.host.hs.swap_context(&mut names);
    let fns = rt.host.sync.f;
    let sync = std::mem::replace(&mut rt.host.sync, super::super::state::Sync::new(fns));
    let reducibility = std::mem::take(&mut rt.host.reducibility);
    let grind = std::mem::take(&mut rt.host.grind_simprocs);
    let command = std::mem::replace(&mut rt.host.command, false);
    let core_state = rt.host.core_state.take();
    let realizing = std::mem::take(&mut rt.host.realizing);
    let adds_native = rt.host.adds_native.take();
    let result = super::super::state::initial(rt, &[]).and_then(|initial| {
        drop(initial);
        f(rt)
    });
    super::super::messages::freeze(rt);
    rt.host.adds_native = adds_native;
    rt.host.realizing = realizing;
    rt.host.core_state.set(core_state);
    rt.host.command = command;
    rt.host.grind_simprocs = grind;
    rt.host.reducibility = reducibility;
    rt.host.sync.end_declaration();
    rt.host.sync = sync;
    rt.host.hs.swap_context(&mut names);
    names.end_declaration();
    rt.host.exts.realizations.active = active;
    rt.host.exts.realizations.invocation = invocation;
    super::super::RECORDS.with(|r| r.replace(records));
    rt.host.exts.forget_terms();
    // A lookup that logged no records leaves states that are functions of the context's frozen view and records.
    let keep = query && super::super::record_revision() == revision;
    if !keep {
        rt.host.exts.base.clear();
        // The context's view shares these states: dropping them releases the scope's own copy, if it made one.
        rt.host.exts.applied = Default::default();
    }
    view.swap(&mut rt.host.exts);
    if keep { *ctx.query_view.borrow_mut() = Some(view); }
    rt.host.restore_elab(outer);
    rt.elab().m.restore_realization(elab.m);
    result
}

/// Extension `index`'s state in context `id` that its view lacks, `build` building it there. A context entered from
/// outside builds from its frozen view and records, so the state is kept with the context; the running context
/// builds it in its live view.
pub(super) fn context_state<C: Core>(rt: &mut Rt<H<C>>, id: usize, index: usize, build: impl FnOnce(&mut Rt<H<C>>) -> R<State>) -> R<State> {
    if rt.host.exts.realizations.active == id { return build(rt); }
    let ctx = rt.host.exts.realizations.context(id);
    if let Some(s) = ctx.built.borrow().get(&index) { return Ok(s.clone()); }
    let s = isolated_scope(rt, id, false, build)?;
    ctx.built.borrow_mut().insert(index, s.clone());
    Ok(s)
}

pub(super) fn with_constants<C: Core, T>(rt: &mut Rt<H<C>>, consts: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    with_scope(rt, constants_data(consts) >> SCOPE_BITS, f)
}

pub(super) fn with_environment<C: Core, T>(rt: &mut Rt<H<C>>, env: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    with_scope(rt, scope(env), f)
}

/// A write to a saved environment creates a new branch, leaving its declaration-time context intact.
pub(super) fn with_core_environment<C: Core>(rt: &mut Rt<H<C>>, state: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<u64>) -> R<u64> {
    let env = unsafe { ctor_get(*cell_val(state), 0) };
    let id = scope(env);
    if id == 0 || rt.host.exts.realizations.active == id { return f(rt); }
    isolated_scope(rt, id, false, |rt| {
        let result = f(rt)?;
        let env = unsafe { ctor_get(*cell_val(state), 0) };
        let branch = freeze(rt, env, false)?;
        unsafe {
            let old = *cell_val(state);
            let copy = if is_exclusive(old) { old } else { copy_ctor(old) };
            if copy != old { dec(old); }
            dec(ctor_get(copy, 0));
            ctor_set(copy, 0, branch);
            *cell_val(state) = copy;
        }
        Ok(result)
    })
}

/// Lean code's `addDecl` on the value `env` (borrowed) of a saved environment (`Environment.importEnv?`, the
/// environment after import, or a realization's): Lean's environments are values, so `add` adds to that
/// environment's declaration-time context, and the environment it returns (`Except.ok`) is a branch of its own.
pub(super) fn add_to_saved<C: Core>(rt: &mut Rt<H<C>>, env: O, add: impl FnOnce(&mut Rt<H<C>>) -> R<u64>) -> R<u64> {
    let id = scope(env);
    if id == 0 || rt.host.exts.realizations.active == id { return add(rt); }
    let template = rt.host.exts.realizations.context(id).template.clone();
    isolated_scope(rt, id, false, |rt| {
        let r = add(rt)? as O;
        if unsafe { tag(r) } != 1 { return Ok(r as u64); }
        let out = unsafe { ctor_get(r, 0) };
        let branch = if unsafe { ctor_num_objs(out) } == 6 { freeze_kernel(rt, out, template)? } else { freeze(rt, out, false)? };
        unsafe {
            let copy = if is_exclusive(r) { r } else { copy_ctor(r) };
            if copy != r { dec(r); }
            dec(ctor_get(copy, 0));
            ctor_set(copy, 0, branch);
            Ok(copy as u64)
        }
    })
}

fn context_lookup<C: Core>(rt: &mut Rt<H<C>>, map: O, name: O) -> R<O> {
    let f = rt.host.fns.realization_helpers[0];
    inc(map); inc(name);
    helper(rt, f, &[map, name])
}

pub(super) fn initialize<C: Core>(rt: &mut Rt<H<C>>, module: Name, env: O) -> R<O> {
    let f = rt.host.fns.realization_helpers[1];
    let map = helper(rt, f, &[bx(0)])?;
    let env = unsafe { let copy = copy_ctor(env); dec(ctor_get(copy, 6)); ctor_set(copy, 6, map); copy };
    let _initial = State(env);
    // Imported contexts are shared by every branch of this module's environment.
    let context = if let Some(ctx) = rt.host.exts.realizations.imported.get(&module.0) { ctx.0 } else {
        let saved = freeze(rt, env, true)?;
        let opts = super::super::options::imported(rt)?.into_raw();
        inc(map);
        let ref_ = unsafe { alloc_cell(REF, map, bx(0)) };
        let ctx = mk(0, &[saved, opts, ref_], 0);
        rt.host.exts.realizations.imported.insert(module.0, State(ctx));
        ctx
    };
    let copy = unsafe { let copy = copy_ctor(env); dec(ctor_get(copy, 5)); inc(context); ctor_set(copy, 5, some(context)); copy };
    Ok(copy)
}

lean_rt::prim! {
    /// `areRealizationsEnabledForConst (env : @&) (c : @&)`.
    pub(super) fn enabled[C: Core](rt: H<C>, env: Ref, name: Ref) -> u8 {
        let (env, name) = (env.raw(), name.raw());
        if with_environment(rt, env, |rt| lean_module_idx(rt, name))?.is_some() { return Ok(1); }
        let out = context_lookup(rt, unsafe { ctor_get(env, 6) }, name)?;
        let enabled = !is_scalar(out);
        dec(out);
        Ok((enabled || declared_realizes(rt, name)) as u8)
    }
}

lean_rt::prim! {
    /// `enableRealizationsForConst (env) (opts) (c) (world)`.
    pub(super) fn enable[C: Core](rt: H<C>, env_arg: Obj, opts: Obj, name_arg: Obj, _w: Erased) -> Obj {
        let (env, name) = (env_arg.borrow().raw(), name_arg.borrow().raw());
        // Lean checks the declaration and async branch, and constructs the context and its map reference.
        let f = rt.host.fns.realization_helpers[2];
        let result = rt.call_ir(f, &[env_arg.clone().into_raw() as u64, opts.into_raw() as u64, name_arg.clone().into_raw() as u64, bx(0) as u64])? as O;
        enable_after(rt, env, name, result).map(|r| unsafe { Obj::from_raw(r) })
    }
}

/// The rest of `enable`: the declaration-time context of the realizations `result` (owned) enabled for `name` in
/// `env` (both borrowed).
fn enable_after<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O, result: O) -> R<O> {
    let (before, after) = unsafe { (ctor_get(env, 6), ctor_get(result, 6)) };
    if before == after { return Ok(result); }
    let out = context_lookup(rt, after, name)?;
    let context = unsafe { ctor_get(out, 0) };
    let saved = freeze(rt, env, false)?;
    let context = unsafe {
        let c = copy_ctor(context);
        dec(ctor_get(c, 0)); ctor_set(c, 0, saved);
        c
    };
    dec(out);
    let n = native_name(&mut rt.host, name);
    rt.elab().enable_realization_context(n);
    inc(context);
    rt.host.exts.realizations.declared.insert(n.0, State(context));
    let f = rt.host.fns.realization_helpers[3];
    for x in [after, name] { inc(x); }
    let map = helper(rt, f, &[after, name, context])?;
    let copy = unsafe { let c = copy_ctor(result); dec(ctor_get(c, 6)); ctor_set(c, 6, map); c };
    dec(result);
    Ok(copy)
}

pub(super) fn modules_contains<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if a.len() < 2 { return rt.fallback(a); }
    let (map, name) = (a[a.len() - 2] as O, a[a.len() - 1] as O);
    if is_scalar(map) || unsafe { tag(map) != EXTERNAL || external_kind(map) != K_MODULES } {
        return rt.fallback(a);
    }
    with_scope(rt, modules_scope(map), |rt| Ok(lean_module_idx(rt, name)?.is_some() as u64))
}

/// The `const2ModIdx` of context `id`'s module (borrowed from the context), materialized in that context.
pub(super) fn context_const2modidx<C: Core>(rt: &mut Rt<H<C>>, id: usize) -> R<O> {
    let context = rt.host.exts.realizations.context(id);
    if let Some(map) = context.const2modidx.get() { return Ok(map.0); }
    let map = with_scope(rt, id, super::module_const2modidx)?;
    let o = map.0;
    if context.const2modidx.set(map).is_err() { unreachable!("a context's const2ModIdx materialized twice"); }
    Ok(o)
}

/// The context of module handle `map` (borrowed, `K_MODULES`): its root's, or 0 for the build module's own.
pub(super) fn modules_scope(map: O) -> usize {
    let data = unsafe { external_data(map) };
    if data == 0 { 0 } else { unsafe { (*(data as *const Root)).id } }
}

/// Whether `enableRealizationsForConst` made a realization context for the module's constant `name` (borrowed).
fn declared_realizes<C: Core>(rt: &mut Rt<H<C>>, name: O) -> bool {
    let n = native_name(&mut rt.host, name);
    rt.host.exts.realizations.declared.contains_key(&n.0)
}

/// `env` (borrowed) with the realization context `enableRealizationsForConst` made for the module's constant `name`
/// (borrowed) when `env`'s context map lacks it (owned), else none: the declaration's frozen environment and options,
/// and its memo, which every later `realizeValue` for `name` shares.
fn with_declared_context<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O) -> R<Option<O>> {
    if with_environment(rt, env, |rt| lean_module_idx(rt, name))?.is_some() { return Ok(None); }
    let map = unsafe { ctor_get(env, 6) };
    let out = context_lookup(rt, map, name)?;
    let present = !is_scalar(out);
    dec(out);
    if present { return Ok(None); }
    let n = native_name(&mut rt.host, name);
    let Some(context) = rt.host.exts.realizations.declared.get(&n.0).map(|ctx| ctx.0) else { return Ok(None) };
    let f = rt.host.fns.realization_helpers[3];
    for x in [map, name, context] { inc(x); }
    let map = helper(rt, f, &[map, name, context])?;
    let copy = unsafe { let c = copy_ctor(env); dec(ctor_get(c, 6)); ctor_set(c, 6, map); c };
    Ok(Some(copy))
}

pub(super) fn value<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    // Specialization can remove dictionaries; the environment, constant, key, action and world remain.
    // Closed values and internal lambdas share the specialization prefix, but are not cache calls.
    if a.len() < 5 { return rt.fallback(a); }
    let env = a[a.len() - 5] as O;
    let head = rt.fns[rt.current() as usize].head.as_ref().expect("a realization function");
    if !head.params[a.len() - 5].ty.is_obj() || is_scalar(env)
        || unsafe { tag(env) != 0 || ctor_num_objs(env) != 8 } { return rt.fallback(a); }
    let key_index = a.len() - 3;
    let action_index = a.len() - 2;
    let key = owned(rt, unsafe { Ref::from_raw(a[key_index] as O) })?;
    let action = a[action_index] as O;
    let f = rt.host.fns.realization_helpers[4];
    let closure = unsafe { alloc_closure(f as usize, 4, 1) };
    inc(action);
    unsafe { *closure_args(closure) = action; }
    let mut args = a.to_vec();
    args[key_index] = key.borrow().raw() as u64;
    args[action_index] = closure as u64;
    let declared = with_declared_context(rt, env, a[a.len() - 4] as O)?;
    if let Some(env) = declared { args[a.len() - 5] = env as u64; }
    // Lean selects the declaration-time context, owns the promise map, and resets the heartbeat count.
    let result = rt.fallback(&args);
    drop(key); dec(closure);
    if let Some(env) = declared { dec(env); }
    result
}

lean_rt::prim! {
    /// `Leap.realizeValueIsolated (action) (env) (opts) (world)`.
    pub(super) fn isolated[C: Core](rt: H<C>) for lean_rt::overrides::LeapRealizeValueIsolated => (action, env, opts, _w) -> Obj {
        super::super::owned(isolated_in(rt, action.borrow().raw(), env.borrow().raw(), opts))
    }
}

/// `realizeValueIsolated` of `action` and `env` (borrowed) in the options `opts`.
fn isolated_in<C: Core>(rt: &mut Rt<H<C>>, action: O, env: O, opts: Obj<lean_rt::views::Options>) -> R<u64> {
    let id = scope(env);
    if id == 0 { return trap("a realization needs a declaration-time environment"); }
    // The cache retains the result, not the action. Copy captured local handles only on a miss, while
    // their caller's native name maps are still active.
    let action = owned(rt, unsafe { Ref::from_raw(action) })?;
    let result = isolated_scope(rt, id, false, |rt| {
        let hygiene = rt.elab().m.opts().hygiene;
        *rt.elab().m.opts_mut() = native_options(rt, opts.borrow().raw())?;
        rt.elab().m.opts_mut().hygiene = hygiene;
        super::super::options::with_inherited(rt, opts.clone(), |rt| {
            inc(action.borrow().raw()); inc(env);
            let result = rt.apply(action.borrow().raw(), &[env, opts.clone().into_raw(), bx(0)])?;
            let result_owned = owned(rt, unsafe { Ref::from_raw(result) });
            dec(result);
            result_owned.map(|x| x.into_raw() as u64)
        })
    });
    drop(action);
    result
}

/// Decode an immutable option snapshot once while it remains the last one used by a realization.
fn native_options<C: Core>(rt: &mut Rt<H<C>>, opts: O) -> R<crate::meta::Opts> {
    if let Some(cached) = &rt.host.exts.realizations.native_options && cached.source == opts {
        return Ok(cached.value);
    }
    let f = rt.host.fns.realization_helpers[5];
    let values = rt.call_borrowing(f, &[opts as u64])? as O;
    let mut value = crate::meta::Opts::default();
    for (i, key) in ["debug.terminalTacticsAsSorry", "backward.isDefEq.respectTransparency", "backward.isDefEq.respectTransparency.types",
        "maxSynthPendingDepth", "autoImplicit", "relaxedAutoImplicit", "match.ignoreUnusedAlts", "Elab.async",
        "maxHeartbeats", "synthInstance.maxHeartbeats", "backward.inferInstanceAs.wrap.reuseSubInstances",
        "tactic.hygienic", "tactic.simp.trace", "tactic.skipAssignedInstances", "backward.inferInstanceAs.wrap",
        "backward.inferInstanceAs.wrap.instances", "backward.inferInstanceAs.wrap.data", "autoLift",
        "backward.isDefEq.lazyWhnfCore", "backward.isDefEq.lazyProjDelta", "backward.isDefEq.implicitBump",
        "backward.isDefEq.throwOnStuckAfterApp", "backward.isDefEq.respectTransparency.instanceSearchTypes",
        "backward.whnf.reducibleClassField", "backward.synthInstance.canonInstances", "simp.rfl.checkTransparency"].iter().enumerate() {
        value.set(key, unsafe { str_ref(array_get(values, i)) });
    }
    dec(values);
    inc(opts);
    rt.host.exts.realizations.native_options = Some(NativeOptions { source: opts, value });
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn realization_templates_release_replaced_native_fields() {
        let state = State(mk_string("native environment state"));
        let retained = || { inc(state.0); state.0 };
        let kernel = mk(0, &[retained(), bx(2), retained(), retained(), bx(3), bx(4)], 1);
        unsafe { *ctor_scalar(kernel, 6, 0) = 1; }
        inc(kernel);
        inc(kernel);
        let base = mk(0, &[kernel, kernel], 0);
        let task = unsafe { completed_task(kernel, 1) };
        // `asyncConstsMap`: a collection Lean code made at the private level, none at the public one.
        let collection = mk_string("collection Lean code made");
        let async_consts = mk(0, &[collection, bx(0)], 0);
        let env = State(mk(0, &[base, retained(), task, async_consts, bx(6), bx(7), bx(8)], 0));
        let template = environment_template(env.0);
        drop(env);
        assert_eq!(unsafe { ref_count(state.0) }, 1, "the template must not retain overwritten native state");
        unsafe {
            let kernel = ctor_get(ctor_get(template.0, 0), 0);
            assert_eq!([ctor_get(kernel, 1), ctor_get(kernel, 4), ctor_get(kernel, 5)], [bx(2), bx(3), bx(4)]);
            assert_eq!(*ctor_scalar(kernel, 6, 0), 1);
            let map = ctor_get(template.0, 3);
            assert_eq!([ctor_get(map, 0), ctor_get(map, 1)], [collection, bx(0)]);
            assert_eq!(ref_count(collection), 1, "the template keeps the collection as the base of later views");
            for i in 4..7 { assert_eq!(ctor_get(template.0, i), bx(i + 2)); }
        }
    }

    #[test]
    fn captured_views_share_history_and_leave_derived_caches_with_the_caller() {
        let mut exts = Exts::default();
        for _ in 0..7 { exts.enter_constants_epoch(Name(2), exts.newest_epoch(), &[]); }
        exts.added_at.insert(10, Binding::new(Name(2), 3, None), 7);
        exts.envs.insert(1, State(bx(11)));
        exts.consts.insert(2, (super::ConstVersion { kind: 2, ty: crate::expr::Expr(0), value: None }, bx(12)));
        let found = lean_rt::name::mk_name_str(bx(0), "found");
        exts.found.insert(found);
        let checked = State(mk_string("checked environment"));
        exts.checked_env = Some(CheckedEnvironment { object: checked.clone(), scope: 0, exporting: false });
        let dependency = exts.intern_module("Dependency");
        exts.order = vec![(dependency, true)].into();
        let captured = View::capture(&mut exts);
        assert_eq!(captured.current_epoch, 7);
        assert_eq!(captured.added_at.get(&10).map(|b| b.epoch), Some(3));
        assert!(captured.envs.is_empty());
        assert!(captured.consts.is_empty());
        assert!(captured.found.is_empty());
        assert!(captured.checked_env.is_none());
        assert_eq!(exts.envs[&1].0, bx(11));
        assert_eq!(exts.consts[&2].1, bx(12));
        assert!(exts.found.contains(found));
        dec(found);
        assert_eq!(exts.checked_env.as_ref().map(|s| s.object.0), Some(checked.0));
        assert_eq!(unsafe { ref_count(checked.0) }, 2);
        assert_eq!(captured.order.as_ptr(), exts.order.as_ptr());
        assert!(captured.is_current(&exts));
        let project = exts.intern_module("Project");
        exts.order.push((project, false));
        assert_eq!(captured.order.len(), 1);
        assert!(!captured.is_current(&exts));
        let again = View::capture(&exts);
        exts.base.insert(4, State(bx(14)));
        assert!(again.base.is_empty());
        assert!(!again.is_current(&exts));
        exts.added_at.insert(10, Binding::new(Name(2), 8, None), 8);
        exts.added_at.insert(20, Binding::new(Name(2), 9, None), 9);
        assert_eq!(captured.added_at.get(&10).map(|b| b.epoch), Some(3));
        assert!(!captured.added_at.contains_key(&20));
        exts.forget_terms();
        assert!(exts.checked_env.is_none());
        assert_eq!(unsafe { ref_count(checked.0) }, 1);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH and lake build RealizeTests"]
    fn generic_realizations_keep_their_context_and_discard_computation_state() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["RealizeTests".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(vec![]), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let graph = mk(0, &[mk_string("command-local conversion memo")], 0);
            let retained = owned(rt, unsafe { Ref::from_raw(graph) }).unwrap().into_raw();
            dec(graph);
            assert!(!unsafe { is_exclusive(retained) });
            rt.host.exts.forget_file_terms();
            // The conversion memo let it go; the index of published immutable graphs keeps it while anything else does.
            assert_eq!(unsafe { ref_count(retained) }, 2);
            assert_eq!(unsafe { str_ref(ctor_get(retained, 0)) }, "command-local conversion memo");
            dec(retained);
            let opts = super::super::super::options::caller(rt).unwrap().into_raw();
            let profile = rt.profile.replace(lean_rt::interp::Profile::new(u64::MAX, || 0));
            let original = native_options(rt, opts).unwrap();
            let calls = rt.profile.as_ref().unwrap().calls;
            assert_eq!(native_options(rt, opts).unwrap().max_synth_pending_depth, original.max_synth_pending_depth);
            assert_eq!(rt.profile.as_ref().unwrap().calls, calls);
            rt.profile = profile;
            rt.elab().scope.options.push(("maxSynthPendingDepth".into(), "9".into()));
            let changed = super::super::super::options::caller(rt).unwrap().into_raw();
            rt.elab().scope.options.pop();
            assert_eq!(native_options(rt, changed).unwrap().max_synth_pending_depth, 9);
            assert_eq!(native_options(rt, opts).unwrap().max_synth_pending_depth, original.max_synth_pending_depth);
            dec(changed); dec(opts);
            let state = mk_string("retained extension state");
            inc(state);
            let mut states = ExtensionStates::default();
            states.insert(0, State(state));
            let version = rt.host.exts.push_version(states, 0);
            let index = exts_version(version).unwrap();
            let root = mk(0, &[version], 0);
            let retained = owned(rt, unsafe { Ref::from_raw(root) }).unwrap().into_raw();
            dec(root);
            rt.host.exts.realizations.end_declaration();
            rt.host.exts.collect_versions();
            assert_eq!(unsafe { ref_count(state) }, 2);
            assert_eq!(rt.host.exts.versions[index - 1][&0].0, state);
            dec(retained);
            rt.host.exts.collect_versions();
            assert!(rt.host.exts.versions[index - 1].is_empty());
            assert_eq!(unsafe { ref_count(state) }, 1);
            dec(state);
            let tasks = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.tasks")).unwrap();
            let out = rt.call_borrowing(tasks, &[bx(0) as u64]).unwrap();
            dec(est_value(rt, out as O, "promise semantics").unwrap());
            let n = rt.elab().m.n("realizationFixture");
            let ty = rt.elab().m.st().prop();
            let ty = rt.elab().m.st().persist(ty).unwrap();
            rt.elab().m.env.push(crate::env::Const { name: n, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
            let key = rt.elab().m.new_mvar(ty, crate::meta::MKind::Natural);
            let key_handle = expr(&mut rt.host, key);
            let key = key_handle.borrow().raw();
            let bootstrap_child = super::super::super::fun(rt, "Leap.RealizeTests.bootstrapChild");
            let reference = State(rt.call(bootstrap_child, &[bx(0) as u64]).unwrap() as O);
            drop(lean_rt::prims::sys::swap_ref(rt, reference.0, key_handle.clone().erase()).unwrap());
            // A nonpersistent child was written into a persistent reference during initialization.
            assert_ne!(unsafe { *cell_val(reference.0) }, key);
            assert_eq!(unsafe { lean_rt::obj::cell_context(reference.0) }, ESCAPED_CONTEXT);
            let closed = expr(&mut rt.host, ty).into_raw();
            let first = mk(0, &[closed], 0);
            super::super::super::handles::make_lasting(&mut rt.host, unsafe { Ref::from_raw(first) }, Ref::scalar(0)).unwrap();
            dec(first);
            inc(key);
            let reused = mk(0, &[key], 0);
            assert_eq!(reused, first);
            assert!(super::super::super::handles::make_lasting(&mut rt.host, unsafe { Ref::from_raw(reused) }, Ref::scalar(0)).is_err());
            dec(reused);
            // A local handle beside a reference back to its parent requires a copied cyclic graph.
            unsafe {
                let reference = alloc_cell(REF, bx(0), bx(0));
                inc(key);
                let graph = mk(0, &[reference, key], 0);
                inc(graph); *cell_val(reference) = graph;
                let copy = owned(rt, Ref::from_raw(graph)).unwrap().into_raw();
                assert_ne!(copy, graph);
                assert_eq!(ctor_get(copy, 0), reference);
                assert_eq!(*cell_val(reference), copy);
                assert_ne!(ctor_get(copy, 1), key);
                let old = *cell_val(reference); *cell_val(reference) = bx(0); dec(old);
                dec(copy); dec(graph);
            }
            let env_root = environment(rt, Name::ANON).unwrap();
            let env = env_root.0;
            let auxiliary = rt.elab().m.n("isolatedAuxiliary");
            rt.elab().m.aux.push(crate::env::Const { name: auxiliary, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
            let cached_index = usize::MAX >> 2;
            let cached = mk_string("captured extension state");
            rt.host.exts.base.insert(cached_index, State(cached));
            let frozen = freeze(rt, env, false).unwrap();
            let ext = mk(0, &[bx(cached_index)], 0);
            let invocation = rt.host.exts.realizations.next_invocation;
            let version = exts_version(env_exts(frozen).unwrap()).unwrap();
            assert_eq!(super::super::state(rt, ext, version).unwrap().0, cached);
            assert_eq!(built_state(rt, ext, frozen).unwrap().unwrap().0, cached);
            {
                let context = rt.host.exts.realizations.context(scope(frozen));
                assert!(context.view.base.ptr_eq(&rt.host.exts.base));
                install_state(rt, cached_index, State(mk_string("later state")), "test").unwrap();
                assert!(!context.view.base.ptr_eq(&rt.host.exts.base));
                assert_eq!(version_state(rt, version, cached_index), Some(cached));
            }
            assert_eq!(rt.host.exts.realizations.next_invocation, invocation);
            dec(ext);
            let auxiliary = lean_name(&mut rt.host, auxiliary);
            let constant = lookup_constant(rt, frozen, auxiliary).unwrap().unwrap();
            assert_eq!(unsafe { tag(constant.0) }, 0);
            // Ours and the frozen context's kept answer, which a second lookup returns.
            assert_eq!(unsafe { ref_count(constant.0) }, 2);
            let again = lookup_constant(rt, frozen, auxiliary).unwrap().unwrap();
            assert_eq!(again.0, constant.0);
            drop(again);
            let map = unsafe { ctor_get(ctor_get(ctor_get(frozen, 0), 0), 0) };
            let from_map = constants_find(rt, map, auxiliary).unwrap().unwrap();
            assert_eq!(unsafe { tag(from_map.0) }, 0);
            assert_eq!(unsafe { ref_count(from_map.0) }, 1);
            drop(constant);
            drop(from_map);
            let temporary = mk_string("isolated constant cache");
            inc(temporary);
            with_scope(rt, scope(frozen), |rt| {
                assert!(rt.host.exts.consts.insert(u32::MAX, (super::ConstVersion { kind: 2, ty: crate::expr::Expr(0), value: None }, temporary)).is_none());
                Ok(())
            }).unwrap();
            assert_eq!(unsafe { ref_count(temporary) }, 1);
            dec(temporary);
            let state = mk_string("isolated extension state");
            let descriptor = mk_string("isolated extension descriptor");
            inc(state);
            inc(descriptor);
            let retained = with_scope(rt, scope(frozen), |rt| {
                assert!(rt.host.exts.base.insert(usize::MAX, State(state)).is_none());
                assert!(rt.host.exts.applied.insert(usize::MAX, (descriptor, 0)).is_none());
                Ok(State::retain(state))
            }).unwrap();
            assert_eq!(unsafe { ref_count(state) }, 2);
            assert_eq!(unsafe { ref_count(descriptor) }, 1);
            drop(retained);
            assert_eq!(unsafe { ref_count(state) }, 1);
            dec(state);
            dec(descriptor);
            let borrowed = mk_string("isolated built-state lookup");
            inc(borrowed);
            let index = usize::MAX >> 1;
            let ext = mk(0, &[bx(index)], 0);
            let retained = with_scope(rt, scope(frozen), |rt| {
                assert!(rt.host.exts.base.insert(index, State(borrowed)).is_none());
                Ok(built_state(rt, ext, frozen)?.unwrap())
            }).unwrap();
            assert_eq!(unsafe { ref_count(borrowed) }, 2);
            drop(retained);
            assert_eq!(unsafe { ref_count(borrowed) }, 1);
            dec(borrowed);
            dec(ext);
            let discarded = mk_string("failed realization extension state");
            inc(discarded);
            let result: R<()> = with_scope(rt, scope(frozen), |rt| {
                assert!(rt.host.exts.base.insert(usize::MAX, State(discarded)).is_none());
                trap("realization fixture failure")
            });
            assert!(result.is_err());
            assert_eq!(unsafe { ref_count(discarded) }, 1);
            dec(discarded);
            let id = scope(frozen);
            let branch = rt.host.exts.push_version(Default::default(), id);
            let constants = unsafe { ctor_get(ctor_get(ctor_get(frozen, 0), 0), 0) };
            inc(constants);
            let root = mk(0, &[constants], 0);
            drop(owned(rt, unsafe { Ref::from_raw(root) }).unwrap());
            dec(root);
            dec(frozen);
            rt.host.exts.forget_file_terms();
            assert!(rt.host.exts.realizations.contexts[id - 1].upgrade().is_some());
            dec(branch);
            rt.host.exts.forget_file_terms();
            // The index of published immutable graphs keeps the converted root, and the branch's extension states its
            // context, until they are swept: the module's end releases what only the index holds, and the declaration's
            // end the dead versions and the declaration's states.
            rt.host.exts.realizations.end_module();
            rt.host.exts.end_declaration();
            assert!(rt.host.exts.realizations.contexts[id - 1].upgrade().is_none());
            rt.host.exts.realizations.forget_imported();
            rt.host.exts.forget_terms();
            let held = State(freeze(rt, env, false).unwrap());
            let held_id = scope(held.0);
            let held_context = rt.host.exts.realizations.context(held_id);
            let slots = rt.host.exts.realizations.contexts.len();
            for _ in 0..8 {
                let temporary = State(freeze(rt, env, false).unwrap());
                let temporary_id = scope(temporary.0);
                assert_ne!(temporary_id, held_id);
                let context = rt.host.exts.realizations.context(temporary_id);
                drop(temporary);
                rt.host.exts.forget_terms();
                assert!(rt.host.exts.realizations.contexts[temporary_id - 1].upgrade().is_some());
                drop(context);
                rt.host.exts.forget_terms();
                assert!(Weak::ptr_eq(&rt.host.exts.realizations.contexts[temporary_id - 1], &Weak::new()));
                assert!(Rc::ptr_eq(&held_context, &rt.host.exts.realizations.context(held_id)));
            }
            assert!(rt.host.exts.realizations.contexts.len() <= slots + 1);
            drop(held_context);
            drop(held);
            rt.host.exts.forget_terms();
            let cell = unsafe { alloc_cell(REF, bx(0), bx(0)) };
            let (_, immutable) = owned_state(rt, cell).unwrap();
            assert!(!immutable);
            dec(cell);
            dec(cell);
            let f = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.asyncExtensions")).unwrap();
            let branch = rt.call_borrowing(f, &[env as u64, bx(0) as u64]).unwrap() as O;
            let completed = completed_environment(rt, env, branch).unwrap();
            let indices = changed_plain_extensions(rt, env, completed.0).unwrap();
            assert_eq!(indices.len(), 2);
            carry(rt, completed.0, &indices).unwrap();
            let f = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.checkAsyncExtensions")).unwrap();
            let out = rt.call_borrowing(f, &[env as u64, bx(0) as u64]).unwrap();
            dec(est_value(rt, out as O, "completed command extensions").unwrap());
            dec(branch);
            drop(completed);
            rt.host.exts.base.clear();
            let name = lean_name(&mut rt.host, n);
            let first = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.first")).unwrap();
            let args = [env as u64, name as u64, key as u64, bx(0) as u64];
            let out = rt.call_borrowing(first, &args).unwrap_or_else(|e| panic!("{e:?}: {}", rt.trap_frames())) as O;
            let out = est_value(rt, out, "realization first phase").unwrap();
            let retained = owned(rt, unsafe { Ref::from_raw(out) }).unwrap().into_raw();
            dec(out);
            rt.host.hs.end_declaration();
            rt.host.sync.end_declaration();
            rt.host.exts.end_declaration();
            rt.elab().m.reset();
            drop(super::super::super::state::initial(rt, &[]).unwrap());
            let (env, key, result, level) = unsafe {
                let tail = ctor_get(retained, 1);
                let result = ctor_get(tail, 1);
                (ctor_get(retained, 0), ctor_get(tail, 0), ctor_get(result, 0), ctor_get(result, 1))
            };
            let second = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.second")).unwrap();
            let args = [env as u64, name as u64, key as u64, result as u64, level as u64, bx(0) as u64];
            let out = rt.call_borrowing(second, &args).unwrap() as O;
            let out = est_value(rt, out, "realization second phase").unwrap();
            dec(out);
            rt.host.hs.end_declaration();
            rt.host.sync.end_declaration();
            rt.host.exts.end_declaration();
            rt.elab().m.reset();
            drop(super::super::super::state::initial(rt, &[]).unwrap());
            let third = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.third")).unwrap();
            let out = rt.call_borrowing(third, &[env as u64, name as u64, key as u64, bx(0) as u64]).unwrap() as O;
            dec(est_value(rt, out, "late mutable realization result").unwrap());
            dec(retained);
            let dir = std::env::temp_dir().join(format!("leap-realization-imports-{}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("modules.txt"), "RealizeTests\nSource\n").unwrap();
            std::fs::write(dir.join("imports.txt"), "\n0pa\n").unwrap();
            let records = [1, 1].map(|n| crate::env::ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, n] });
            std::fs::write(dir.join("modules.bin"), bytemuck::cast_slice(&records)).unwrap();
            std::fs::write(dir.join("dups.bin"), []).unwrap();
            std::fs::write(dir.join("visibility.jsonl"), "{\"module\":true}\n{\"module\":true}\n").unwrap();
            let e = rt.elab();
            e.m.modules = Some(crate::modules::Modules::load(&dir, &mut e.m.st.names, &e.m.env));
            e.m.modules.as_mut().unwrap().reserve_constants(e.m.env.len());
            e.module = e.m.n("Source");
            e.module_file = true;
            e.m.enter_module(e.module);
            e.project_options.push(("maxRecDepth".into(), "321".into()));
            let module = e.module;
            enter_module(rt, &[("RealizeTests".into(), true), ("Source".into(), true)], &[("RealizeTests".into(), true)], |_| true);
            let env_root = environment(rt, module).unwrap();
            let env = env_root.0;
            let f = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.imported")).unwrap();
            let out = rt.call_borrowing(f, &[env as u64, name as u64, bx(0) as u64])
                .unwrap_or_else(|e| panic!("{e:?}: {}", rt.trap_frames()));
            dec(est_value(rt, out as O, "imported realizations").unwrap());
            let f = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.importedBranch")).unwrap();
            let out = rt.call_borrowing(f, &[env as u64, bx(0) as u64])
                .unwrap_or_else(|e| panic!("{e:?}: {}", rt.trap_frames()));
            dec(est_value(rt, out as O, "imported environment branches").unwrap());
            std::fs::remove_dir_all(dir).unwrap();
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
