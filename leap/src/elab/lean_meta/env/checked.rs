//! Extension writes on a proof branch. Lean applies the same
//! function to the local state and to the checked state after all earlier
//! proofs. The function, including its evaluated captures, is the unit of
//! transfer. In particular, compiling a declaration does not run its
//! compiler, name generators and user hooks a second time on the reader.
#![forbid(unsafe_code)]
use super::*;
use super::super::proof_graph::BranchLeanGraph;
use super::super::lend::Lend as _;
use crate::env::proof::ProofValue;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::{Arc, Mutex};

type Changes = im::HashMap<usize, Rc<Change>, rustc_hash::FxBuildHasher>;

#[derive(Clone)]
enum Action {
    Modify(State),
    Set(State),
}

impl Action {
    fn apply<C: Core>(&self, rt: &mut Rt<H<C>>, before: State) -> R<State> {
        match self {
            Self::Set(s) => Ok(s.clone()),
            Self::Modify(f) => rt.apply_objs(f.clone().into_obj(), [before.into_obj()]).map(State::from),
        }
    }

    fn value(&self) -> Ref<'_> {
        match self { Self::Modify(v) | Self::Set(v) => v.ref_handle() }
    }
}

/// A compiler can consult an extension after each declaration it adds.
/// Keep the applied prefix in this version. Appending a write to either
/// child of a saved version preserves both the input and the prefix.
#[derive(Clone)]
struct Applied {
    input: State,
    through: usize,
    result: State,
}

#[derive(Clone)]
struct Change {
    ext: State,
    before: State,
    actions: im::Vector<Action>,
    applied: RefCell<Option<Applied>>,
}

impl Change {
    fn new(ext: State, before: State) -> Self {
        Self { ext, before, actions: im::Vector::new(), applied: RefCell::default() }
    }

    fn apply<C: Core>(&self, rt: &mut Rt<H<C>>, input: State) -> R<State> {
        let (mut value, through) = match &*self.applied.borrow() {
            Some(last) if last.input == input => (last.result.clone(), last.through),
            _ => (input.clone(), 0),
        };
        if through == self.actions.len() { return Ok(value); }
        for j in through..self.actions.len() { value = self.actions[j].apply(rt, value)?; }
        self.applied.replace(Some(Applied { input, through: self.actions.len(), result: value.clone() }));
        Ok(value)
    }
}

/// A projection holds its source roots. Neither a recycled environment
/// slot nor a new proof of a shadowing name can match an old observation.
struct Projection {
    proofs: Vec<ProofValue>,
    input: State,
    result: State,
}

fn same_proofs(a: &[ProofValue], b: &[ProofValue]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.same_producer(b))
}

#[derive(Default)]
pub(super) struct Projections(FxHashMap<usize, Projection>);

impl Projections {
    pub(super) fn clear(&mut self) { self.0.clear(); }
}

/// A version retains only writes along its own path. A discarded
/// environment drops those writes with its version, including branches
/// created by `withoutModifyingEnv` and equation statement generation.
#[derive(Default)]
pub(super) struct Versions(FxHashMap<usize, Changes>);

impl Versions {
    pub(super) fn remove(&mut self, version: usize) { self.0.remove(&version); }

    pub(super) fn inherit(&mut self, from: usize, to: usize) {
        if let Some(changes) = self.0.get(&from).cloned() {
            self.0.insert(to, changes);
        }
    }

    pub(super) fn tracks(&self, version: usize, index: usize) -> bool {
        self.0.get(&version).is_some_and(|edits| edits.contains_key(&index))
    }
}

/// Carry the selected entries without dropping their branch history.
pub(super) fn forward<C: Core>(
    rt: &mut Rt<H<C>>, previous: &State, version: usize, indices: &[usize],
) -> R<State> {
    let from = exts_version(previous.ref_handle())?;
    if from == version { return Ok(previous.clone()); }
    sync_version(rt, from)?;
    sync_version(rt, version)?;
    let mut states = realize::version_states(rt, from);
    let versions = &rt.host.exts.sync_versions.0;
    let mut edits = versions.get(&from).cloned().unwrap_or_default();
    for &i in indices {
        if let Some(value) = realize::version_state(rt, version, i) {
            states.insert(i, value);
        }
        if let Some(write) = versions.get(&version).and_then(|writes| writes.get(&i)) {
            edits.insert(i, write.clone());
        }
    }
    let scope = realize::extension_scope(rt, from);
    let out = rt.host.exts.push_version(states, scope);
    if !edits.is_empty() {
        rt.host.exts.sync_versions.0.insert(exts_version(out.borrow())?, edits);
    }
    Ok(State::from(out))
}

/// A transaction only needs the original input once. Keep the initializer
/// with its extension, so a recipient without a local value can build it.
pub(super) struct Edit {
    ext: State,
    before: State,
    action: Option<Action>,
}

/// Native records and documentation have their own branch representation.
/// Other checked extensions, including Lean-defined ones, travel as writes.
fn tracking<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>) -> R<bool> {
    if !rt.host.has_elab() { return Ok(false); }
    let mode = ext.field(2);
    if mode.is_scalar() && mode.unbox() != 0 { return Ok(false); }
    let i = ext_idx(ext);
    if documents::handles(&rt.host.exts, i) { return Ok(false); }
    if !mode.is_scalar() && !keep_actions(rt) && rt.host.elab_ref().realizing.is_empty()
        && rt.host.elab_ref().proof_branches.members.is_empty()
        && !rt.host.exts.sync.checked.contains_key(&i)
    {
        return Ok(false);
    }
    Ok(record_taker(rt, i)?.is_none())
}

/// A branch with a checked predecessor can need the original function
/// again. On a completed prefix only the two resulting states matter.
fn keep_actions<C: Core>(rt: &Rt<H<C>>) -> bool {
    rt.host.exts.sync.branch.is_some() || !rt.host.elab_ref().m.env().proof_branches.is_empty()
}

impl Edit {
    pub(super) fn modify<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, before: &State, f: &Obj) -> R<Option<Self>> {
        Ok(tracking(rt, ext)?.then(|| Self {
            ext: State::of(ext), before: before.clone(), action: keep_actions(rt).then(|| Action::Modify(State::of(f.borrow()))),
        }))
    }

    pub(super) fn set<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, exts: &Obj, s: &Obj) -> R<Option<Self>> {
        if !tracking(rt, ext)? { return Ok(None); }
        let v = exts_version(exts.borrow())?;
        Ok(Some(Self { ext: State::of(ext), before: state(rt, ext, v)?, action: keep_actions(rt).then(|| Action::Set(State::of(s.borrow()))) }))
    }

    pub(super) fn record(self, exts: &mut Exts, updated: &Obj) -> R<()> {
        let v = exts_version(updated.borrow())?;
        let i = ext_idx(self.ext.ref_handle());
        let edits = exts.sync_versions.0.entry(v).or_default();
        let change = edits.entry(i).or_insert_with(|| Rc::new(Change::new(self.ext, self.before)));
        if let Some(action) = self.action { Rc::make_mut(change).actions.push_back(action); }
        Ok(())
    }
}

/// The first local write after a fork preserves the input shared by
/// the preceding proofs. The upper bound is exclusive. A run of proofs
/// without an intervening write needs no additional extension roots.
pub(super) type History = im::OrdMap<(usize, u32), State>;

/// Native views are persistent. The proof's journal follows the same
/// checkpoints and realization contexts as its other extension states.
#[derive(Clone, Default)]
pub(super) struct View {
    checked: ExtensionStates,
    pub(super) history: History,
    pub(super) forwarded: Option<State>,
    branch: Option<Changes>,
    pub(super) joined: Vec<ProofValue>,
    merged: Option<(Option<State>, State)>,
}

impl View {
    pub(super) fn same(&self, other: &Self) -> bool {
        self.checked.ptr_eq(&other.checked) && self.history.ptr_eq(&other.history)
            && self.forwarded == other.forwarded && same_proofs(&self.joined, &other.joined) && match (&self.branch, &other.branch) {
            (None, None) => true,
            (Some(a), Some(b)) => a.ptr_eq(b),
            _ => false,
        }
    }

    pub(super) fn is_empty(&self) -> bool { self.checked.is_empty() }

    fn includes(&self, proof: &ProofValue) -> bool {
        self.joined.iter().any(|p| p.same_producer(proof))
    }
}

/// Rebuilding an environment for a new constants epoch keeps the same
/// checked extension root until one of its inputs changes.
pub(super) fn checked_version<C: Core>(
    rt: &mut Rt<H<C>>, local: usize, checked: Option<State>,
) -> R<Obj> {
    let joined = checked.as_ref().map(|s| exts_version(s.ref_handle())).transpose()?.unwrap_or(0);
    if local == 0 || local == joined {
        if rt.host.exts.sync.is_empty() {
            return Ok(checked.expect("checked extension roots").into_obj());
        }
        if let Some((source, merged)) = &rt.host.exts.sync.merged && *source == checked {
            return Ok(merged.clone().into_obj());
        }
    }
    sync_version(rt, local)?;
    sync_version(rt, joined)?;
    let mut merged = realize::version_states(rt, local);
    for (i, state) in realize::version_states(rt, joined) { merged.insert(i, state); }
    for (&i, value) in &rt.host.exts.sync.checked { merged.insert(i, value.clone()); }
    let scope = realize::extension_scope(rt, local);
    let version = rt.host.exts.push_version(merged, scope);
    if local == 0 || local == joined {
        rt.host.exts.sync.merged = Some((checked, State::of(version.borrow())));
    }
    Ok(version)
}

pub(super) struct Fork {
    local: ExtensionStates,
    saved: View,
}

pub(super) fn fork(exts: &mut Exts) -> Fork {
    let saved = exts.sync.clone();
    exts.sync.branch = Some(Changes::default());
    Fork { local: exts.base.clone(), saved }
}

struct Packet {
    index: usize,
    set: Vec<bool>,
    graph: Mutex<BranchLeanGraph>,
}

impl Packet {
    fn load<C: Core>(&self, rt: &mut Rt<H<C>>) -> (State, Vec<Action>) {
        let roots = self.graph.lock().expect("checked extension").replay(rt, &mut Vec::new());
        let mut roots = roots.into_iter();
        let ext = State::from(roots.next().expect("extension descriptor"));
        let actions = self.set.iter().zip(roots).map(|(&set, value)| {
            if set { Action::Set(State::from(value)) } else { Action::Modify(State::from(value)) }
        }).collect();
        (ext, actions)
    }
}

/// Only declaration-indexed extensions remain selectable by branch after
/// the checked state has joined the proof.
#[derive(Clone)]
pub(crate) struct BranchWrites(Arc<[Packet]>);

impl PartialEq for BranchWrites {
    fn eq(&self, other: &Self) -> bool { Arc::ptr_eq(&self.0, &other.0) }
}

pub(crate) struct ProofUpdates {
    checked: Vec<Packet>,
    pub(in crate::elab) branch: Option<BranchWrites>,
}

impl ProofUpdates {
    fn packets(&self) -> impl Iterator<Item = &Packet> {
        self.checked.iter().chain(self.branch.iter().flat_map(|b| b.0.iter()))
    }
}

impl std::fmt::Debug for ProofUpdates {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ProofUpdates").field("count", &self.packets().count()).finish()
    }
}

pub(super) fn finish<C: Core>(
    rt: &mut Rt<H<C>>, fork: Fork, commit: bool,
) -> Result<Option<Arc<ProofUpdates>>, String> {
    let updates = rt.host.exts.sync.branch.take().expect("proof extension journal");
    if commit {
        rt.host.exts.sync.branch = fork.saved.branch;
        rt.host.exts.sync.history = fork.saved.history;
    } else {
        rt.host.exts.sync = fork.saved;
    }
    if updates.is_empty() { return Ok(None); }
    rt.host.exts.envs.clear();
    let mut checked = Vec::new();
    let mut selected = Vec::new();
    for (&i, change) in &updates {
        match fork.local.get(&i) {
            Some(s) => { rt.host.exts.base.insert(i, s.clone()); }
            None => { rt.host.exts.base.remove(&i); }
        }
        if !commit || change.actions.is_empty() { continue; }
        if let Some(parent) = rt.host.exts.sync.branch.as_mut() {
            append(parent, i, change);
        } else {
            let packets = if !change.ext.ref_handle().field(2).is_scalar() {
                &mut selected
            } else if IN_PROOF_WORKER.get() {
                &mut checked
            } else {
                continue;
            };
            let roots = std::iter::once(change.ext.ref_handle()).chain(change.actions.iter().map(Action::value)).collect::<Vec<_>>();
            packets.push(Packet {
                index: i,
                set: change.actions.iter().map(|action| matches!(action, Action::Set(_))).collect(),
                graph: Mutex::new(BranchLeanGraph::capture(rt, &roots)?),
            });
        }
    }
    let branch = (!selected.is_empty()).then(|| BranchWrites(selected.into()));
    Ok((!checked.is_empty() || branch.is_some()).then(|| Arc::new(ProofUpdates { checked, branch })))
}

fn append(edits: &mut Changes, i: usize, change: &Rc<Change>) {
    if let Some(old) = edits.get_mut(&i) {
        Rc::make_mut(old).actions.append(change.actions.clone());
    } else {
        edits.insert(i, change.clone());
    }
}

fn install<C: Core>(rt: &mut Rt<H<C>>, i: usize, value: State) -> R<()> {
    let before = rt.host.exts.sync.checked.get(&i).or_else(|| rt.host.exts.base.get(&i)).cloned();
    let previous = before.as_ref().map_or(Ref::scalar(0), |s| s.ref_handle());
    let published = realize::updated_state(rt, value.ref_handle(), previous)?.0;
    rt.host.exts.sync.checked.insert(i, State::from(published));
    rt.host.exts.sync.merged = None;
    rt.host.exts.checked_extensions.insert(i);
    rt.host.exts.carried.insert(i);
    rt.host.exts.envs.clear();
    Ok(())
}

/// A header can change the checked environment while earlier proofs
/// are pending. Incorporate their writes in this view before the header's
/// own edits. A rollback restores the old view, including its cursor.
fn preceding<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>) -> R<()> {
    if IN_PROOF_WORKER.get() || rt.host.elab_ref().m.env().proof_branches.is_empty() { return Ok(()); }
    for proof in extension_producers(rt, env, None) {
        if rt.host.exts.sync.includes(&proof) { continue; }
        if proof.is_pending() { rt.elab().service_proof_linters().map_err(Trap)?; }
        if let Some(updates) = proof.updates().map_err(Trap)? {
            apply_updates(rt, updates)?;
            rt.host.exts.sync.joined.push(proof);
        }
    }
    Ok(())
}

/// A compiler task publishes its checked environment while the local
/// extension array stays exactly as it was. Inspect the two version paths
/// independently, including a write that is only on the checked path.
pub(in crate::elab::lean_meta) fn changed_checked<C: Core>(
    rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Env<'_>,
) -> R<Vec<usize>> {
    let v = checked_exts_version(rt, env.get())?;
    if !rt.host.exts.sync_versions.0.contains_key(&v) { return Ok(Vec::new()); }
    let old = checked_exts_version(rt, env0)?;
    if v == old { return Ok(Vec::new()); }
    let log = &rt.host.exts.sync_versions.0;
    Ok(log[&v].iter().filter_map(|(&i, change)| {
        let unchanged = log.get(&old).and_then(|writes| writes.get(&i))
            .is_some_and(|earlier| Rc::ptr_eq(change, earlier));
        (!unchanged || realize::version_state(rt, old, i) != realize::version_state(rt, v, i)).then_some(i)
    }).collect())
}

pub(super) fn carry<C: Core>(
    rt: &mut Rt<H<C>>, env: Env<'_>, version: usize, checked: usize, i: usize,
) -> R<bool> {
    let log = &rt.host.exts.sync_versions.0;
    let local = log.get(&version).and_then(|edits| edits.get(&i));
    let checked_change = log.get(&checked).and_then(|edits| edits.get(&i));
    let Some(write) = checked_change.or(local) else { return Ok(false); };
    let checked_only = local.is_none();
    let end = rt.host.elab_ref().proof_branches.next;
    let save = local.filter(|edit| end != 0 && !edit.ext.ref_handle().field(2).is_scalar()
        && !rt.host.exts.sync.history.contains_key(&(i, end)))
        .map(|edit| edit.before.clone());
    // A write with an explicit '.local' override never ran on the
    // checked task. Retain its old checked state across the local write.
    let mut change = checked_change.cloned().unwrap_or_else(|| {
        let before = realize::version_state(rt, checked, i).unwrap_or_else(|| write.before.clone());
        Rc::new(Change::new(write.ext.clone(), before))
    });
    if let Some(input) = save {
        let saved = match rt.host.exts.base.get(&i) {
            Some(s) if *s == input => s.clone(),
            _ => State::from(publish_value(rt, input.ref_handle())?),
        };
        rt.host.exts.sync.history.insert((i, end), saved);
    }
    preceding(rt, env)?;
    let mut value = realize::version_state(rt, checked, i).unwrap_or_else(|| change.before.clone());
    if !rt.host.exts.sync.joined.is_empty()
        && let Some(base) = rt.host.exts.sync.checked.get(&i).cloned()
        && base != change.before
    {
        value = change.apply(rt, base)?;
    }
    install(rt, i, value)?;
    if rt.host.exts.sync.branch.is_some() {
        let write = Rc::make_mut(&mut change);
        write.applied.take();
        for action in write.actions.iter_mut() {
            let value = State::from(publish_value(rt, action.value())?);
            *action = match action { Action::Set(_) => Action::Set(value), Action::Modify(_) => Action::Modify(value) };
        }
        append(rt.host.exts.sync.branch.as_mut().expect("proof journal"), i, &change);
    }
    Ok(checked_only || !rt.host.elab_ref().realizing.is_empty())
}

pub(in crate::elab) fn join_proof_updates<C: Core>(
    rt: &mut Rt<H<C>>, proof: &ProofValue, updates: &ProofUpdates,
) -> R<()> {
    if let Some(j) = rt.host.exts.sync.joined.iter().position(|p| p.same_producer(proof)) {
        rt.host.exts.sync.joined.remove(j);
        return Ok(());
    }
    apply_updates(rt, updates)
}

fn apply_updates<C: Core>(rt: &mut Rt<H<C>>, updates: &ProofUpdates) -> R<()> {
    for packet in updates.packets() {
        let (ext, actions) = packet.load(rt);
        let mut value = if let Some(previous) = rt.host.exts.sync.checked.get(&packet.index) {
            previous.clone()
        } else {
            state(rt, ext.ref_handle(), 0)?
        };
        for action in actions { value = action.apply(rt, value)?; }
        install(rt, packet.index, value)?;
    }
    Ok(())
}

pub(super) fn pending<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, ext: Ref<'_>) -> R<Option<State>> {
    if rt.host.elab_ref().m.env().proof_branches.is_empty() { return Ok(None); }
    let i = ext_idx(ext);
    realize::with_environment(rt, env, |rt| {
        let mut proofs = extension_producers(rt, env, None);
        proofs.retain(|p| !rt.host.exts.sync.includes(p));
        if proofs.is_empty() { return Ok(None); }
        let mut prior = Vec::new();
        for proof in &proofs {
            if let Some(updates) = proof.updates().map_err(Trap)?
                && let Some(packet) = updates.packets().find(|p| p.index == i) {
                prior.push(packet);
            }
        }
        if prior.is_empty() { return Ok(None); }
        let v = checked_exts_version(rt, env.get())?;
        let native = rt.host.exts.sync.branch.as_ref().and_then(|edits| edits.get(&i)).cloned();
        let current = rt.host.exts.sync_versions.0.get(&v).and_then(|edits| edits.get(&i)).cloned();
        let input = match native.as_ref().or(current.as_ref()) {
            Some(change) => change.before.clone(),
            None => env_state(rt, ext, v, env)?,
        };
        let mut value = match rt.host.exts.projections.0.get(&i) {
            Some(p) if p.input == input && same_proofs(&p.proofs, &proofs) => p.result.clone(),
            _ => {
                let mut value = input.clone();
                for packet in prior {
                    let (_, actions) = packet.load(rt);
                    for action in actions { value = action.apply(rt, value)?; }
                }
                rt.host.exts.projections.0.insert(i, Projection { proofs, input, result: value.clone() });
                value
            }
        };
        for change in native.iter().chain(current.iter()) { value = change.apply(rt, value)?; }
        Ok(Some(value))
    })
}

/// `EnvExtension.getStateUnsafe` selects the declaration's proof branch,
/// or its parent when a nested declaration has no async state of its own.
/// A realized constant keeps its own branch even for `.mainEnv`.
pub(super) fn declaration<C: Core>(
    rt: &mut Rt<H<C>>, env: Env<'_>, ext: Ref<'_>, selected: (Name, bool),
) -> R<Option<State>> {
    let (n, body) = selected;
    let e = rt.host.elab_ref();
    let m = &e.m;
    let branches = &e.proof_branches;
    let pending = &m.env().proof_branches;
    let i = ext_idx(ext);
    let mut owner = branches.owner(n).or_else(|| {
        (body && branches.members.contains_key(&n)).then_some(n)
    }).filter(|&owner| !hidden_binding(rt, env, owner));
    let writes = if let Some(writes) = owner.and_then(|owner| branches.writes.get(&owner)) {
        Some(writes.clone())
    } else if !pending.is_empty() {
        let mut producers = extension_producers(rt, env, Some(selected));
        if producers.is_empty() && m.env().index_of(n).is_none() && m.find(n).is_none()
            && let Some((parent, _)) = pending.realization(m.env(), m.st_ref(), n, |owner| !hidden_binding(rt, env, owner)).map_err(Trap)?
            && let Some(proof) = m.env().index_of(parent).and_then(|j| m.env().proof_at(j))
        {
            owner = Some(parent);
            producers.push(proof.clone());
        }
        let mut writes = None;
        for proof in producers {
            if let Some(updates) = proof.updates().map_err(Trap)? {
                writes = updates.branch.clone();
            }
        }
        writes
    } else { None };
    let packet = writes.as_ref().and_then(|w| w.0.iter().find(|p| p.index == i));
    let before = if let Some(branch) = owner.and_then(|owner| branches.members.get(&owner)) {
        // The next local write can still belong to the Lean command
        // making this query. It enters the history only at carry.
        let local = exts_version(env.exts())?;
        let exts = &rt.host.exts;
        exts.sync.history.range((i, branch.position + 1)..=(i, u32::MAX)).next()
            .map(|(_, input)| input.clone())
            .or_else(|| exts.sync_versions.0.get(&local)?.get(&i).map(|edit| edit.before.clone()))
    } else { None };
    if let Some(packet) = packet {
        let mut value = match before {
            Some(value) => value,
            None => env_state(rt, ext, exts_version(env.exts())?, env)?,
        };
        let (_, actions) = packet.load(rt);
        for action in actions { value = action.apply(rt, value)?; }
        return Ok(Some(value));
    }
    if before.is_some() { return Ok(before); }
    // A realization publishes its changes without replacing the caller's
    // local state. The active branch records its own names until the end
    // of the command. The module retains the memoized declarations.
    if e.realizing.is_empty() && (e.branch_realized.contains(&n)
        || e.realized_consts.contains(&n) && !e.dropped_realized.contains(&n))
    {
        let v = checked_exts_version(rt, env.get())?;
        return env_state(rt, ext, v, env).map(Some);
    }
    Ok(None)
}
