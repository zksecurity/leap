//! Environments in values published through Lean references and tasks.
//!
//! The module and its imported objects are already available to each
//! runtime. Extension slots, epochs and the caches of projected maps are
//! local. Carry the selected names, extension changes and pending proof
//! slots instead. Only the paths from the shared value to a local view
//! need reconstruction. Mutable nodes are boundaries of their own.
#![forbid(unsafe_code)]
use super::*;
use crate::expr::syntax_value::SyntaxName;
use lean_rt::containers::{External, ExternalKind};
use std::sync::{Arc, Weak};

/// Only the creator can re-enter a nested import or realization context.
/// Keep its original native field there for as long as a shared view
/// exists. The shared object owns a token, never a pointer into a runtime.
#[derive(Default)]
pub(super) struct Sources(FxHashMap<usize, (Weak<()>, State)>);

impl Sources {
    fn retain(&mut self, o: Ref<'_>, part: Part) -> Part {
        let key = Arc::new(());
        self.0.insert(Arc::as_ptr(&key) as usize, (Arc::downgrade(&key), State::of(o)));
        Part::Scoped { key, view: Box::new(part) }
    }

    fn get(&self, key: &Arc<()>) -> Option<Obj> {
        self.0.get(&(Arc::as_ptr(key) as usize)).map(|(_, v)| v.clone().into_obj())
    }

    pub(super) fn collect(&mut self) {
        if !self.0.is_empty() { self.0.retain(|_, (key, _)| key.strong_count() != 0); }
    }
}

/// A transferred map selects the module declarations the sender could see.
/// Temporary declarations have no stable index in a different runtime.
/// Keep their private and exported forms in the order of the source branch.
#[derive(Clone, Default)]
pub(super) struct Selection {
    pub(super) source: Option<(usize, std::rc::Rc<FxHashSet<Name>>)>,
    pub(super) local: Vec<(Name, [Option<State>; 2])>,
}

impl Selection {
    pub(super) fn insert(&mut self, n: Name, forms: [Option<State>; 2]) {
        self.local.push((n, forms));
    }
}

impl Constants {
    pub(super) fn local(&self) -> &[(Name, [Option<State>; 2])] {
        self.saved.as_ref().map_or(&[], |s| s.local.as_slice())
    }

    pub(super) fn local_forms(&self, n: Name) -> Option<&[Option<State>; 2]> {
        self.local().iter().find(|(k, _)| *k == n).map(|(_, forms)| forms)
    }
}

pub(in crate::elab::lean_meta) struct LocalConstant {
    name: SyntaxName,
    forms: [Option<usize>; 2],
}

pub(in crate::elab::lean_meta) enum Part {
    Compound,
    /// Field 2 holds the result, without the sender's completed task.
    Environment,
    Constants { names: Vec<SyntaxName>, local: Vec<LocalConstant>, extra: Vec<SyntaxName> },
    Extensions { keys: Vec<usize>, journal: Box<checked::Snapshot> },
    Modules,
    Header(SyntaxName),
    ImageData { image: usize, private: bool },
    BuildData { module: SyntaxName, private: bool },
    Ir(SyntaxName),
    Server { module: SyntaxName, private: bool },
    Scoped { key: Arc<()>, view: Box<Part> },
    Async { public: bool },
    Branch { proof: crate::env::proof::ProofValue, public: bool },
}

impl ExternalKind for Part {
    const KIND: usize = 24;
}

#[inline(always)]
pub(in crate::elab::lean_meta) fn local(o: Ref<'_>) -> bool {
    matches!(o.external_word(), Some((K_CONSTS | K_EXTS | K_MODULES | K_ASYNC_CONSTS | K_SERVER_EXTS | K_MODULE_DATA, _))
        | Some((K_IR_EXTS, 1..)))
}

/// The canonical header is determined by the imports of its module.
/// Reuse the receiving runtime's lazy views instead of transporting all
/// entries of its moduleData array. Edited headers travel as ordinary values.
pub(in crate::elab::lean_meta) fn cached_header<C: Core>(rt: &Rt<H<C>>, o: Ref<'_>) -> Option<Part> {
    let e = rt.host.elab_ref();
    let module = e.module;
    let h = rt.host.exts.headers.get(&module.0)?;
    h.header.ref_handle().same(o).then(|| Part::Header(SyntaxName::capture(&e.m.st_ref().names, module)))
}

/// The descriptor has no Lean pointers. Its arguments are ordinary
/// children, so the existing publication walk owns and shares them,
/// including cells and promises also reachable outside the environment.
impl Part {
    pub(in crate::elab::lean_meta) fn pack(self, value: Obj) -> Obj {
        let part = Obj::<External<Part>>::new_sync(self).erase();
        Obj::ctor(MAX_CTOR_TAG, [part, value], 0)
    }
}

#[inline(always)]
pub(in crate::elab::lean_meta) fn packed(o: Ref<'_>) -> bool {
    !o.is_scalar() && o.tag() == MAX_CTOR_TAG && o.num_objs() == 2
        && o.field(0).external::<Part>().is_some()
}

/// Lookups on a saved map select helper declarations through the
/// theorem that owned them, even if it published them after the save.
#[inline]
pub(super) fn excluded<C: Core>(rt: &Rt<H<C>>, consts: Ref<'_>, n: Name) -> bool {
    let map = constants_ref(consts);
    let Some((base, names)) = map.saved.as_ref().and_then(|s| s.source.as_ref()) else { return false };
    // Only the prefix at import is restricted to the sender's names.
    // The receiver can extend that environment with its own declarations.
    let epoch = realize::epoch(map.epoch_scope);
    if epoch != *base && let Some(head) = map.bindings.get(&n.0)
        && let Some(added) = head.seen_by(&rt.host.exts.epochs, epoch)
        && !rt.host.exts.sees_epoch(*base, added.epoch)
    {
        return false;
    }
    let e = rt.host.elab_ref();
    !names.contains(&n) && !e.m.finds_imported(n)
        && e.proof_branches.owner(n).or_else(|| pending_owner(e, n))
            .is_none_or(|owner| !names.contains(&owner))
}

pub(in crate::elab::lean_meta) fn capture<C: Core>(
    rt: &mut Rt<H<C>>, o: Ref<'_>,
) -> R<(Part, Vec<Obj>)> {
    let mut children = Vec::new();
    let mut scoped = false;
    let (kind, data) = o.external_word().expect("a native environment field");
    let part = match kind {
        K_CONSTS => {
            let map = constants_ref(o);
            scoped = map._scope.is_some();
            let module = rt.elab().module;
            let indexed = rt.elab().m.module_constants(module, true);
            let visible: FxHashSet<_> = indexed.iter().copied().filter(|&n| !hidden_constant(rt, o, n)).collect();
            let table = &rt.host.elab_ref().m.st_ref().names;
            let names = indexed.into_iter().filter(|n| visible.contains(n)).map(|n| SyntaxName::capture(table, n)).collect();
            let mut extra = Vec::new();
            if let Some(additions) = &map.extra {
                for (&n, binding) in additions {
                    extra.push(SyntaxName::capture(table, Name(n)));
                    children.push(binding.0.clone().expect("live map insertion"));
                }
            }
            // Declarations staged by a tactic may never reach the module
            // index. Keep their two views with the snapshot, in addDecl order.
            let mut pending = Vec::new();
            let epoch = realize::epoch(map.epoch_scope);
            for (&n, head) in &map.bindings {
                let name = Name(n);
                let Some(b) = head.seen_by(&rt.host.exts.epochs, epoch) else { continue };
                if b.module != module || excluded(rt, o, name) || map.local_forms(name).is_some() { continue; }
                if visible.contains(&name) && b.retired.get().is_none_or(|r| r.nested)
                    && !rt.host.elab_ref().branch_decls.contains(&name) { continue; }
                pending.push((b.epoch, b.installation, name));
            }
            pending.sort_unstable();
            let mut local = Vec::new();
            for n in map.local().iter().map(|(n, _)| *n).chain(pending.into_iter().map(|(_, _, n)| n)) {
                let forms = [false, true].map(|public| async_consts::async_constant(rt, o, n, public));
                if forms[0].is_none() { continue; }
                let forms = forms.map(|value| value.map(|v| {
                    let i = children.len();
                    children.push(v.into_obj());
                    i
                }));
                local.push(LocalConstant { name: SyntaxName::capture(&rt.host.elab_ref().m.st_ref().names, n), forms });
            }
            Part::Constants { names, local, extra }
        }
        K_EXTS => {
            let v = exts_version(o)?;
            scoped = realize::extension_scope(rt, v) != 0;
            sync_version(rt, v)?;
            let mut states = realize::version_states(rt, v);
            let exts = &rt.host.exts;
            for &i in exts.carried.iter() {
                if let Some(s) = exts.base.get(&i) { states.entry(i).or_insert_with(|| s.clone()); }
            }
            let mut keys = Vec::with_capacity(states.len());
            for (i, state) in states {
                keys.push(i);
                children.push(state.into_obj());
            }
            let journal = checked::Snapshot::capture(rt, v, &mut |s| {
                let j = children.len();
                children.push(s.into_obj());
                j
            });
            Part::Extensions { keys, journal: Box::new(journal) }
        }
        K_MODULE_DATA => {
            let ModuleDataView { source, private, .. } = rt.host.exts.module_data_views[data];
            match source {
                // All workers share the same immutable Images directory.
                ModuleDataSource::Image(image) => Part::ImageData { image, private },
                ModuleDataSource::Build(module) => Part::BuildData {
                    module: SyntaxName::capture(&rt.host.elab_ref().m.st_ref().names, module), private,
                },
            }
        }
        K_MODULES => {
            scoped = realize::modules_scope(o) != 0;
            Part::Modules
        }
        K_IR_EXTS => {
            scoped = data & (1 << 63) == 0;
            let name = if scoped { realize::context_module(rt, data) } else { Name(data as u32) };
            Part::Ir(SyntaxName::capture(&rt.host.elab_ref().m.st_ref().names, name))
        }
        K_SERVER_EXTS => Part::Server {
            module: SyntaxName::capture(&rt.host.elab_ref().m.st_ref().names, Name((data >> 1) as u32)),
            private: data & 1 != 0,
        },
        K_ASYNC_CONSTS if let Some((proof, public)) = async_consts::branch_of(o) => Part::Branch { proof, public },
        K_ASYNC_CONSTS => {
            let (public, constants, base) = async_consts::parts(o);
            children.push(constants);
            children.extend(base);
            Part::Async { public }
        }
        _ => unreachable!("a shared environment field"),
    };
    let part = if scoped { rt.host.exts.shared_sources.retain(o, part) } else { part };
    Ok((part, children))
}

#[inline]
pub(in crate::elab::lean_meta) fn receive<C: Core>(rt: &mut Rt<H<C>>, value: Obj) -> Obj {
    if !packed(value.borrow()) { return value; }
    unpack(rt, value.borrow())
}

/// Rebuild a shared path just once, independently of its depth or
/// the number of aliases of an extension array.
#[cold]
fn unpack<C: Core>(rt: &mut Rt<H<C>>, value: Ref<'_>) -> Obj {
    let mut stack = vec![(value, false)];
    let mut local = FxHashMap::<usize, Obj>::default();
    while let Some((o, finish)) = stack.pop() {
        if local.contains_key(&o.addr()) { continue; }
        let part = o.field(0).external::<Part>().expect("a shared view").get();
        let part = if let Part::Scoped { key, view } = part {
            if let Some(value) = rt.host.exts.shared_sources.get(key) {
                local.insert(o.addr(), value);
                continue;
            }
            view.as_ref()
        } else { part };
        let payload = o.field(1);
        let children = payload.children_slice();
        if !finish {
            stack.push((o, true));
            stack.extend(children.iter().copied().filter(|&c| packed(c)).map(|c| (c, false)));
            continue;
        }
        let child = |i: usize| {
            let c = children[i];
            local.get(&c.addr()).cloned().unwrap_or_else(|| c.to_owned())
        };
        let output = match part {
            Part::Compound | Part::Environment => {
                let mut shell = Shell::of(payload);
                for i in 0..children.len() {
                    let v = child(i);
                    shell.set(i, if i == 2 && matches!(part, Part::Environment) {
                        Obj::completed_task(v, rt.tasks.owner_id())
                    } else { v });
                }
                shell.finish()
            }
            Part::Constants { names, local, extra } => {
                let epoch = rt.host.exts.current_epoch;
                let table = &mut rt.elab().m.st().names;
                let names = names.iter().map(|n| n.intern(table)).collect();
                let mut saved = Selection { source: Some((epoch, std::rc::Rc::new(names))), local: Vec::new() };
                for c in local {
                    let name = c.name.intern(table);
                    let forms = c.forms.map(|slot| slot.map(|i| State::from(child(i))));
                    saved.insert(name, forms);
                }
                let extra: Vec<_> = extra.iter().map(|n| n.intern(table)).collect();
                let exts = &rt.host.exts;
                let added = (!extra.is_empty()).then(|| extra.iter().enumerate().map(|(i, n)| {
                    (n.0, std::rc::Rc::new(ExtraConst(Some(child(i)), exts.retired_objects.clone())))
                }).collect());
                constants_object_with_extra(exts, epoch, &exts.added_at, added, Some(std::rc::Rc::new(saved)))
            }
            Part::Extensions { keys, journal } => {
                let states = keys.iter().enumerate().map(|(j, &i)| (i, State::from(child(j)))).collect();
                let exts = &mut rt.host.exts;
                let version = exts.push_marked_version(states, 0, Marks::through(usize::MAX));
                let v = version.borrow().external::<Version>().expect("an extension array").get().index;
                exts.frozen_versions.insert(v);
                journal.install(exts, v, |j| State::from(child(j)));
                version
            }
            Part::Header(module) => {
                let module = module.intern(&mut rt.elab().m.st().names);
                header(rt, module).expect("a shared header's imports are installed").into_obj()
            }
            Part::ImageData { image, private } => {
                let parts = rt.host.im.olean(*image).expect("a loaded module image");
                let root = parts[if *private { 2 } else { 0 }].root();
                artifact_module_data(rt, *image, *private, root).to_owned()
            }
            Part::BuildData { module, private } => {
                let module = module.intern(&mut rt.elab().m.st().names);
                build_module_data(rt, module, *private).expect("a shared module's imports are installed").into_obj()
            }
            Part::Modules => Obj::<External<realize::Root>>::new(realize::Root::current(rt.host.exts.retired_objects.clone())).erase(),
            Part::Ir(module) => {
                let module = module.intern(&mut rt.elab().m.st().names);
                Obj::external_word(K_IR_EXTS, (1 << 63) | module.0 as usize)
            }
            Part::Server { module, private } => {
                let module = module.intern(&mut rt.elab().m.st().names);
                Obj::external_word(K_SERVER_EXTS, ((module.0 as usize) << 1) | usize::from(*private))
            }
            Part::Scoped { .. } => unreachable!("a single origin per view"),
            Part::Branch { proof, public } => async_consts::branch(&mut rt.host.exts, proof.clone(), *public),
            Part::Async { public } => {
                let base = (children.len() == 2).then(|| child(1));
                async_consts::collection(&mut rt.host.exts, child(0), *public, base)
            }
        };
        local.insert(o.addr(), output);
    }
    local.remove(&value.addr()).expect("root of a shared view")
}
