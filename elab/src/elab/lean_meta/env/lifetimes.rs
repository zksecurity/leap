//! Last readers and shared prefixes of a file build's immutable dependency import folds.
use super::*;
use rustc_hash::FxHashSet;

/// Import-layer IDs are dense within a chain; disjoint chains need not allocate one another's key slots.
#[derive(Default)]
pub(super) struct LayerKeys {
    pages: Vec<Option<Box<[u32; 256]>>>,
}

impl LayerKeys {
    pub(super) fn get(&self, layer: usize) -> Option<usize> {
        let key = self.pages.get(layer >> 8)?.as_ref()?[layer & 255];
        (key != u32::MAX).then_some(key as usize)
    }

    pub(super) fn insert(&mut self, layer: usize, key: usize) {
        let index = layer >> 8;
        if self.pages.len() <= index { self.pages.resize_with(index + 1, || None); }
        let page = self.pages[index].get_or_insert_with(|| Box::new([u32::MAX; 256]));
        page[layer & 255] = u32::try_from(key).ok().filter(|&key| key != u32::MAX).expect("extension entry key");
    }
}

#[derive(Default)]
pub(super) struct ImportPlan {
    modules: FxHashMap<String, usize>,
    current: usize,
    /// Each planned layer's last reader.
    last: FxHashMap<usize, usize>,
    occurrences: FxHashMap<(usize, bool), Vec<(usize, usize)>>,
    boundaries: FxHashMap<usize, Vec<usize>>,
    /// The layers of the readers' scoped chains that a reader's chain ends at or that readers leave by different
    /// sources: their folds serve more than one reader.
    branches: FxHashSet<usize>,
}

impl ImportPlan {
    fn read(&mut self, layer: usize, reader: usize) {
        let last = self.last.entry(layer).or_default();
        *last = (*last).max(reader);
    }

    fn chain(&mut self, imports: &mut ImportLayers, sources: impl IntoIterator<Item = ImportSource>, reader: usize) -> usize {
        let mut layer = 0;
        for source in sources {
            layer = imports.extend(layer, source);
            self.read(layer, reader);
        }
        layer
    }

    fn scoped_chain(&mut self, imports: &mut ImportLayers, sources: impl IntoIterator<Item = ImportSource>, reader: usize) {
        let mut layer = 0;
        for (position, source) in sources.into_iter().enumerate() {
            let ImportSource::Image(m, private) = source else { unreachable!("dependency import plan") };
            self.occurrences.entry((m, private)).or_default().push((reader, position));
            layer = imports.extend(layer, ImportSource::Image(m, private));
            self.read(layer, reader);
        }
    }

    /// Layer `layer`'s last reader, when the plan has it.
    pub(super) fn last_reader(&self, layer: usize) -> Option<usize> { self.last.get(&layer).copied() }
    pub(super) fn branches_at(&self, layer: usize) -> bool { self.branches.contains(&layer) }
}

#[derive(Default)]
pub(super) struct ScopedPlan {
    planned: bool,
    last: FxHashMap<usize, usize>,
    finalized_last: FxHashMap<usize, usize>,
    checkpoints: FxHashSet<usize>,
}

impl ScopedPlan {
    pub(super) fn checkpoint(&self, key: usize, depth: usize) -> bool {
        if self.planned { self.checkpoints.contains(&key) } else { depth % 32 == 0 }
    }
    /// Whether the build plans key `key`'s fold, or its completed view, for a later reader.
    pub(super) fn planned_key(&self, key: usize) -> bool { self.planned && self.last.contains_key(&key) }
    pub(super) fn planned_view(&self, key: usize) -> bool { self.planned && self.finalized_last.contains_key(&key) }
}

pub(in crate::elab::lean_meta) fn plan<C: Core>(rt: &mut Rt<H<C>>, e: &crate::elab::Elab<crate::meta::Meta>, targets: impl IntoIterator<Item = u32>) {
    let names = &e.m.st.names;
    // Resolve each image name once. Every import occurrence then uses its interned native name.
    let images: FxHashMap<_, _> = module_indices(rt).iter().filter_map(|(text, &image)| {
        let mut native = Name::ANON;
        for component in text.split('.') { native = names.find_str(native, component)?; }
        Some((native, image))
    }).collect();
    let modules = e.m.modules.as_ref().expect("the build's modules");
    // Each target's scoped import chain as `ensure_import_layers` makes it when the target is entered: its imports in
    // import order, the build's modules by the entries they export, the target itself left out.
    let views: Vec<_> = targets.into_iter().map(|target| {
        let visible = modules.visible(target);
        let chain = modules.import_order(target, &visible).into_iter().filter(|&(module, _)| module != modules.name(target))
            .map(|(module, private)| match images.get(&module) {
                Some(&image) => ImportSource::Image(image, private),
                None => ImportSource::Entries(rt.host.exts.intern_module(&names.display(module)), private),
            }).collect();
        (names.display(modules.name(target)), chain)
    }).collect();
    rt.host.exts.import_plan = plan_views(&mut rt.host.exts.imports, views);
    if rt.host.exts.import_plan.modules.len() > 1 { rt.host.exts.imported_paths = Some(Default::default()); }
}

/// The name of Lean's parser extension, whose imported state a zygote folds once for the prefix its lanes share
/// ([`parser_prefix`]).
pub(in crate::elab::lean_meta) const PARSER_EXTENSION: &str = "Lean.Parser.parserExtension";

/// The longest prefix of the parser extension's imported entries that every target's scoped chain starts with (the
/// chain `ensure_import_layers` makes when the target is entered, as [`plan`] takes it, up to its first module of the
/// build, whose entries exist only once it is built): the first target and its scoped layer through the prefix's last
/// source with entries; `None` when the targets share no source with entries. Sources are compared by their entry
/// arrays, which is how a fold's entry key identifies them (`entry_key`): an image's levels that export the same
/// entries are one source.
pub(in crate::elab::lean_meta) fn parser_prefix<C: Core>(rt: &mut Rt<H<C>>, e: &crate::elab::Elab<crate::meta::Meta>, targets: &[u32])
    -> R<Option<(u32, usize)>>
{
    let names = &e.m.st.names;
    let images: FxHashMap<_, _> = module_indices(rt).iter().filter_map(|(text, &image)| {
        let mut native = Name::ANON;
        for component in text.split('.') { native = names.find_str(native, component)?; }
        Some((native, image))
    }).collect();
    let table = image_entry_table(rt, PARSER_EXTENSION)?;
    let modules = e.m.modules.as_ref().expect("the build's modules");
    let chain = |target: u32| -> Vec<(usize, bool)> {
        let visible = modules.visible(target);
        modules.import_order(target, &visible).into_iter().filter(|&(module, _)| module != modules.name(target))
            .map_while(|(module, private)| images.get(&module).map(|&image| (image, private))).collect()
    };
    let with_entries = |sources: &[(usize, bool)]| -> Vec<O> {
        sources.iter().filter(|&&(m, private)| table.has_entries(m, private)).filter_map(|&(m, private)| table.get(m, private)).collect()
    };
    let Some(&first) = targets.first() else { return Ok(None) };
    let first_chain = chain(first);
    let mut common = with_entries(&first_chain);
    for &target in &targets[1..] {
        let arrays = with_entries(&chain(target));
        let shared = common.iter().zip(&arrays).take_while(|(a, b)| a == b).count();
        common.truncate(shared);
        if common.is_empty() { return Ok(None); }
    }
    // The first target's sources through the one holding the prefix's last entries.
    let mut seen = 0;
    let mut layer = 0;
    for &(m, private) in &first_chain {
        layer = rt.host.exts.imports.extend(layer, ImportSource::Image(m, private));
        if table.has_entries(m, private) {
            seen += 1;
            if seen == common.len() { return Ok(Some((first, layer))); }
        }
    }
    unreachable!("the prefix is the first target's")
}

/// Fold the parser extension's imported state through scoped layer `layer` ([`parser_prefix`]), in the zygote before
/// its lanes fork, in the view of a target whose chain it is. The fold is stock's (`scoped_state`), in the import context
/// the target's own fold has: its environment and header options, which `mkParserOfConstant`'s evaluation of a parser
/// declaration reads only for the interpreter's own settings. Its states are kept as the fold's checkpoints
/// (`ScopedImports`), made persistent and published, so that a lane continues from them without writing their counts
/// and its publication stops at them.
pub(in crate::elab::lean_meta) fn warm_parser_prefix<C: Core>(rt: &mut Rt<H<C>>, layer: usize) -> R<()> {
    let i = extension_names(rt)?.into_iter().find_map(|(i, name)| (name == PARSER_EXTENSION).then_some(i))
        .ok_or_else(|| Trap(format!("{PARSER_EXTENSION} is not registered")))?;
    let p = persistent_ext(rt, i)?.expect("a registered extension");
    let descr = scoped_descr(rt, i)?.ok_or_else(|| Trap(format!("{PARSER_EXTENSION} is not a scoped extension")))?;
    ensure_import_layers(rt);
    let module = rt.elab().module;
    let env = environment(rt, module)?;
    let opts = super::super::options::header(rt)?;
    let ctx = State(mk(0, &[env.into_object(), opts.into_raw()], 0));
    let table = image_entry_table(rt, PARSER_EXTENSION)?;
    let state = import_work(rt, |rt| scoped_state(rt, p, descr, ctx.0, layer, |_, m, private| {
        Ok(table.get(m, private).unwrap_or_else(empty_array_literal))
    }));
    let state = State(state?);
    // The fold's states for this chain: the checkpoints a lane continues from, and the finalized state.
    let imports = &rt.host.exts.scoped_imports[&i];
    let mut roots: Vec<O> = imports.states.values().flat_map(|&(s, scoped)| [s, scoped]).collect();
    roots.extend(imports.finalized.values().copied());
    roots.push(state.0);
    for &o in &roots { mark_persistent(o); }
    for o in roots {
        drop(State(realize::imported_state(rt, &State::retain(o), bx(0))?));
    }
    Ok(())
}

/// Readers with the same ordered dependency images and build-module boundaries use the same
/// extension fold and checkpoints. Its last reader covers every earlier use of that view. Each reader's whole
/// scoped chain, the build's modules included, gives its layers their last readers and the branch points where
/// readers share a fold; the folds of a build module's entries exist once it is built (`plan_project_key`).
fn plan_views(imports: &mut ImportLayers, views: impl IntoIterator<Item = (String, Vec<ImportSource>)>) -> ImportPlan {
    let mut plan = ImportPlan::default();
    let mut last_reader = FxHashMap::default();
    let mut children = FxHashMap::default();
    for (index, (module, chain)) in views.into_iter().enumerate() {
        let reader = index + 1;
        plan.modules.insert(module, reader);
        let mut layer = 0;
        let (mut sources, mut boundaries) = (Vec::new(), Vec::new());
        for source in chain {
            match source {
                ImportSource::Image(m, private) => sources.push((m, private)),
                ImportSource::Entries(..) => boundaries.push(sources.len()),
            }
            let next = imports.extend(layer, source);
            if children.insert(layer, next).is_some_and(|previous| previous != next) { plan.branches.insert(layer); }
            plan.read(next, reader);
            layer = next;
        }
        plan.branches.insert(layer);
        boundaries.dedup();
        last_reader.insert((sources, boundaries), reader);
    }
    let mut unique: Vec<_> = last_reader.into_iter().collect();
    unique.sort_unstable_by_key(|&(_, reader)| reader);
    for ((mut sources, boundaries), reader) in unique {
        plan.boundaries.insert(reader, boundaries);
        plan.scoped_chain(imports, sources.iter().map(|&(m, private)| ImportSource::Image(m, private)), reader);
        sources.sort_unstable_by_key(|&(m, _)| m);
        plan.chain(imports, sources.into_iter().map(|(m, private)| ImportSource::Image(m, private)), reader);
    }
    plan
}

impl Exts {
    /// Empty sources share the preceding entry key. The immutable entry arrays remain owned by their images
    /// or the build module's exported entries, independently of the cached accumulators.
    pub(super) fn entry_key(&mut self, i: usize, parent: usize, entries: O, project: bool) -> usize {
        if unsafe { array_size(entries) } == 0 { return parent; }
        let lookup = (i, parent, entries as usize);
        if self.lane_mode {
            if let Some(&key) = self.entry_key_ids.get(&lookup).or_else(|| self.lane_entry_key_ids.get(&lookup)) {
                return key;
            }
            let key = self.entry_sources.len() + self.lane_entry_sources.len() + 1;
            let depth = if parent == 0 { 1 } else { self.entry_source(parent).2 + 1 };
            self.lane_entry_sources.push((parent, entries, depth));
            self.lane_entry_key_ids.insert(lookup, key);
            if project || self.is_project_entry_key(parent) { self.lane_project_entry_keys.insert(key); }
            return key;
        }
        let next = self.entry_sources.len() + 1;
        let key = *self.entry_key_ids.entry(lookup).or_insert(next);
        if key == next {
            let depth = if parent == 0 { 1 } else { self.entry_sources[parent - 1].2 + 1 };
            self.entry_sources.push((parent, entries, depth));
            if project || self.project_entry_keys.contains(&parent) { self.project_entry_keys.insert(key); }
        }
        key
    }

    /// A build module's entries exist once it is built: the folds of the planned layers that read them (`project`
    /// keys) take their last readers and branch points when extension `i`'s chain first maps layer `layer` to key
    /// `key`, the completed view's when `layer` ends the chain.
    pub(super) fn plan_project_key(&mut self, i: usize, layer: usize, key: usize, view: bool) {
        if self.lane_mode || key == 0 || !self.project_entry_keys.contains(&key) { return; }
        let Some(reader) = self.import_plan.last_reader(layer) else { return };
        let lifetime = &mut self.scoped_imports.get_mut(&i).expect("scoped extension").lifetime;
        if !lifetime.planned { return; }
        let last = lifetime.last.entry(key).or_default();
        *last = (*last).max(reader);
        if view {
            let last = lifetime.finalized_last.entry(key).or_default();
            *last = (*last).max(reader);
        }
        if self.import_plan.branches_at(layer) { lifetime.checkpoints.insert(key); }
    }

    /// Cache roots can die when the build has passed their last reader. Environments saved by Lean code
    /// retain their own states; a cold saved environment can replay its immutable exported entries. Replays
    /// outside the planned chains keep their cache roots only until the next module.
    pub(super) fn advance_import_plan(&mut self, module: &str) {
        // A forked lane builds one module and exits via `_exit`: dropping inherited cached states
        // frees zero physical RAM while CoW-dirtying inherited zygote pages.
        if crate::build::recovery::in_lane() { return; }
        let Some(&current) = self.import_plan.modules.get(module) else { return };
        if current <= self.import_plan.current { return; }
        self.import_plan.current = current;
        self.dependency_states.retain(|&(layer, _), state| {
            if layer == 0 || self.import_plan.last.get(&layer).is_some_and(|&last| last >= current) { return true; }
            dec(*state);
            false
        });
        for imports in self.scoped_imports.values_mut() {
            if !imports.lifetime.planned { continue; }
            imports.states.retain(|key, (state, scoped)| {
                if *key == 0 || imports.lifetime.last.get(key).is_some_and(|&last| last >= current) { return true; }
                dec(*state);
                dec(*scoped);
                false
            });
            imports.finalized.retain(|key, state| {
                if imports.lifetime.finalized_last.get(key).is_some_and(|&last| last >= current) { return true; }
                dec(*state);
                false
            });
        }
    }
}

/// Collapse all planned dependency chains by this extension's nonempty entry arrays. Visibility and empty
/// modules can give different import layers the same entry key, whose lifetime includes every reader.
pub(super) fn plan_scoped<C: Core>(rt: &mut Rt<H<C>>, i: usize, p: O) -> R<()> {
    if rt.host.exts.import_plan.modules.is_empty() { return Ok(()); }
    let name = lean_rt::name::name_string(unsafe { ctor_get(p, 1) });
    let mut plan = ScopedPlan { planned: true, ..ScopedPlan::default() };
    let current = rt.host.exts.import_plan.current;
    let mut views = vec![Vec::new(); rt.host.exts.import_plan.modules.len() + 1];
    // Only modules supplying this extension can extend an import fold.
    let rows = rt.host.im.extension_entries(&name).map_err(|e| lean_rt::interp::Trap(e.to_string()))?;
    for &(module, arrays) in rows {
        for (side, entries) in arrays.into_iter().enumerate() {
            if entries.is_null() { continue; }
            let Some(readers) = rt.host.exts.import_plan.occurrences.get(&(module, side == 1)) else { continue };
            if readers.last().is_none_or(|&(reader, _)| reader < current) || unsafe { array_size(entries) } == 0 { continue; }
            for &(reader, position) in readers {
                if reader >= current { views[reader].push((position, entries)); }
            }
        }
    }
    let mut children = FxHashMap::default();
    for (reader, entries) in views.iter_mut().enumerate().skip(current.max(1)) {
        let Some(cuts) = rt.host.exts.import_plan.boundaries.get(&reader).cloned() else { continue };
        entries.sort_unstable_by_key(|&(position, _)| position);
        let mut key = 0;
        let mut cuts = cuts.iter().peekable();
        for &(position, entries) in entries.iter() {
            // A build module can add entries here. Its fold branches from the image prefix even when
            // the image-only chains of every planned reader continue identically.
            while cuts.peek().is_some_and(|&&cut| cut <= position) {
                plan.checkpoints.insert(key);
                cuts.next();
            }
            let parent = key;
            key = rt.host.exts.entry_key(i, parent, entries, false);
            plan.last.insert(key, reader);
            if let Some(previous) = children.insert(parent, key) && previous != key {
                plan.checkpoints.insert(parent);
            }
        }
        plan.finalized_last.insert(key, reader);
        plan.checkpoints.insert(key);
    }
    rt.host.exts.scoped_imports.get_mut(&i).expect("scoped extension").lifetime = plan;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_layer_keys_preserve_empty_prefixes_and_page_boundaries() {
        let mut keys = LayerKeys::default();
        for (layer, key) in [(0, 0), (255, 7), (256, 11), (1 << 20, 13)] { keys.insert(layer, key); }
        for (layer, key) in [(0, 0), (255, 7), (256, 11), (1 << 20, 13)] { assert_eq!(keys.get(layer), Some(key)); }
        for layer in [1, 254, 257, 1024, (1 << 20) + 1] { assert_eq!(keys.get(layer), None); }
        assert_eq!(keys.pages.iter().flatten().count(), 3);
        keys.insert(255, 0);
        assert_eq!(keys.get(255), Some(0));
        assert_eq!(keys.get(256), Some(11));
    }

    #[test]
    fn repeated_views_share_occurrences_only_with_identical_boundaries() {
        let sources = vec![ImportSource::Image(0, false), ImportSource::Image(1, true)];
        let cut = vec![ImportSource::Image(0, false), ImportSource::Entries(ModuleId(0), false), ImportSource::Image(1, true)];
        let views = [("first".into(), sources.clone()), ("cut".into(), cut), ("last".into(), sources)];
        let mut imports = ImportLayers::default();
        let plan = plan_views(&mut imports, views);
        assert_eq!(plan.modules["first"], 1);
        assert_eq!(plan.occurrences[&(0, false)], [(2, 0), (3, 0)]);
        assert_eq!(plan.occurrences[&(1, true)], [(2, 1), (3, 1)]);
        assert_eq!(plan.boundaries[&2], [1]);
        assert!(plan.boundaries[&3].is_empty());
        assert!(!plan.boundaries.contains_key(&1));
    }

    /// The layers of a build module's entries get the last reader of every chain through them, and the points where
    /// chains part or end are branches.
    #[test]
    fn project_layers_take_their_last_reader_and_branch_points() {
        let (image, project) = (ImportSource::Image(0, false), ImportSource::Entries(ModuleId(0), false));
        let views = [
            ("Project".into(), vec![image]),
            ("Left".into(), vec![image, project, ImportSource::Image(1, false)]),
            ("Right".into(), vec![image, project, ImportSource::Image(2, false)]),
            ("Prefix".into(), vec![image, project]),
        ];
        let mut imports = ImportLayers::default();
        let plan = plan_views(&mut imports, views);
        let first = imports.extend(0, image);
        let shared = imports.extend(first, project);
        let (left, right) = (imports.extend(shared, ImportSource::Image(1, false)), imports.extend(shared, ImportSource::Image(2, false)));
        assert_eq!(plan.last_reader(first), Some(4));
        assert_eq!(plan.last_reader(shared), Some(4));
        assert_eq!((plan.last_reader(left), plan.last_reader(right)), (Some(2), Some(3)));
        assert!(plan.branches_at(shared) && plan.branches_at(first) && plan.branches_at(left) && plan.branches_at(right));
        assert!(!plan.branches_at(0));
    }

    #[test]
    fn last_reader_includes_descendants_and_visibility_branches() {
        let mut imports = ImportLayers::default();
        let mut plan = ImportPlan::default();
        plan.scoped_chain(&mut imports, [ImportSource::Image(0, false), ImportSource::Image(1, false)], 1);
        plan.scoped_chain(&mut imports, [ImportSource::Image(0, false), ImportSource::Image(2, false)], 2);
        plan.scoped_chain(&mut imports, [ImportSource::Image(0, true)], 3);
        let shared = imports.edges[&(0, ImportSource::Image(0, false))];
        let first = imports.edges[&(shared, ImportSource::Image(1, false))];
        let second = imports.edges[&(shared, ImportSource::Image(2, false))];
        let private = imports.edges[&(0, ImportSource::Image(0, true))];
        assert_eq!((plan.last[&shared], plan.last[&first], plan.last[&second], plan.last[&private]), (2, 1, 2, 3));
        assert_eq!(plan.occurrences[&(0, false)], [(1, 0), (2, 0)]);
        assert_eq!(plan.occurrences[&(1, false)], [(1, 1)]);
        assert_eq!(plan.occurrences[&(2, false)], [(2, 1)]);
        assert_eq!(plan.occurrences[&(0, true)], [(3, 0)]);
        let native = plan.chain(&mut imports, [ImportSource::Image(0, false), ImportSource::Image(3, false)], 4);
        assert_eq!(plan.last[&shared], 4);
        assert_eq!(plan.last[&native], 4);
        assert_eq!(plan.occurrences[&(0, false)], [(1, 0), (2, 0)]);
        assert!(!plan.occurrences.contains_key(&(3, false)));
    }

    #[test]
    fn expired_cache_roots_leave_saved_environments_readable() {
        let mut exts = Exts::default();
        exts.import_plan.modules.extend([("first".into(), 1), ("second".into(), 2)]);
        exts.import_plan.last.extend([(1, 1), (2, 2)]);
        let expired = mk(0, &[bx(37)], 0);
        let live = mk(0, &[bx(41)], 0);
        let saved = State::retain(expired);
        exts.dependency_states.extend([((1, 0), expired), ((2, 0), live)]);
        let replayed = mk(0, &[bx(43)], 0);
        let saved_replay = State::retain(replayed);
        exts.dependency_states.insert((3, 0), replayed);
        exts.advance_import_plan("first");
        assert_eq!(exts.dependency_states.len(), 2);
        assert_eq!(unsafe { ctor_get(saved_replay.0, 0) }, bx(43));
        exts.advance_import_plan("second");
        assert!(!exts.dependency_states.contains_key(&(1, 0)));
        assert_eq!(exts.dependency_states[&(2, 0)], live);
        assert_eq!(unsafe { ctor_get(saved.0, 0) }, bx(37));
        for (_, state) in exts.dependency_states.drain() { dec(state); }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn planned_folds_preserve_import_order_and_saved_states() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut e);
            let rt = &mut layer.rt;
            let r = rt.call(rt.host.fns.pexts_ref, &[]).unwrap() as O;
            let registered = unsafe { *cell_val(r) };
            let p = (0..unsafe { array_size(registered) }).map(|k| unsafe { array_get(registered, k) })
                .find(|&p| lean_rt::name::name_string(unsafe { ctor_get(p, 1) }).ends_with(".Lean.Meta.Grind.symbolPrioExt")).expect("test extension");
            let name = lean_rt::name::name_string(unsafe { ctor_get(p, 1) });
            let i = ext_idx(unsafe { ctor_get(p, 0) });
            let descr = scoped_descr(rt, i).unwrap().expect("scoped descriptor");
            let env_root = environment(rt, Name::ANON).unwrap();
            let opts = rt.call(rt.host.fns.options_empty, &[]).unwrap() as O;
            inc(env_root.0);
            let ctx = State(mk(0, &[env_root.0, opts], 0));
            let entry = |priority| {
                let symbol = lean_rt::images::mk_name("ImportPlan.symbol");
                State(lean_rt::prims::array::mk_array(&[mk(0, &[mk(0, &[symbol, bx(priority)], 0)], 0)]))
            };
            let (a, b, private_b) = (entry(0), entry(1), entry(2));
            let empty = State(lean_rt::prims::array::mk_array(&[]));
            rt.host.exts.module_indices = FxHashMap::from_iter([("A".into(), 0), ("Gap".into(), 1), ("B".into(), 2)]);
            for entry in [&a, &b, &private_b, &empty] { mark_persistent(entry.0); }
            // SAFETY: the fixture arrays and their entries are persistent.
            unsafe {
                rt.host.im.set_entry_directory(FxHashMap::from_iter([(name.as_str().into(), vec![
                    (0, [a.0, a.0]), (1, [empty.0, empty.0]), (2, [b.0, private_b.0]),
                ])]), Default::default());
            }
            let views = [
                ("First", vec![("A", false), ("B", false)], vec![a.0, b.0]),
                ("Alias", vec![("A", true), ("Gap", false), ("B", false)], vec![a.0, b.0]),
                ("Reverse", vec![("B", false), ("A", false)], vec![b.0, a.0]),
                ("Private", vec![("A", false), ("B", true)], vec![a.0, private_b.0]),
                ("Last", vec![("A", false)], vec![a.0]),
            ];
            let planned = views.iter().map(|(module, order, _)| {
                let mut chain: Vec<_> = order.iter().map(|&(n, private)| ImportSource::Image(rt.host.exts.module_indices[n], private)).collect();
                if *module == "Reverse" { chain.insert(1, ImportSource::Entries(ModuleId(0), false)); }
                ((*module).into(), chain)
            }).collect::<Vec<_>>();
            rt.host.exts.import_plan = plan_views(&mut rt.host.exts.imports, planned);
            let table = image_entry_table(rt, &name).unwrap();
            let mut saved: Vec<(State, State)> = Vec::new();
            for (module, order, arrays) in &views {
                rt.host.exts.advance_import_plan(module);
                let mut target = 0;
                for &(module, private) in order {
                    target = rt.host.exts.imports.extend(target, ImportSource::Image(rt.host.exts.module_indices[module], private));
                }
                let got = State(scoped_state(rt, p, descr, ctx.0, target, |_, m, private| {
                    Ok(table.get(m, private).expect("test entries"))
                }).unwrap());
                for &entries in arrays { inc(entries); }
                let entries = lean_rt::prims::array::mk_array(arrays);
                let add = unsafe { ctor_get(p, 2) };
                inc(add); inc(ctx.0);
                let out = rt.apply(add, &[entries, ctx.0, bx(0)]).unwrap();
                let expected = State(est_value(rt, out, "reference import fold").unwrap());
                assert!(super::super::import_tests::same(got.0, expected.0));
                if *module == "Alias" { assert_eq!(got.0, saved[0].0.0); }
                if *module == "Reverse" {
                    let prefix = rt.host.exts.entry_key_ids[&(i, 0, b.0 as usize)];
                    assert!(rt.host.exts.scoped_imports[&i].states.contains_key(&prefix));
                }
                if *module == "Private" { assert!(!super::super::import_tests::same(got.0, saved[0].0.0)); }
                saved.push((got, expected));
            }
            assert_eq!(rt.host.exts.scoped_imports[&i].finalized.len(), 1);
            for (got, expected) in saved { assert!(super::super::import_tests::same(got.0, expected.0)); }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
