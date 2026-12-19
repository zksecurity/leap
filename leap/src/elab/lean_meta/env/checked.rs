//! Extension writes on a proof branch. Lean applies the same
//! function to the local state and to the checked state after all earlier
//! proofs. The function, including its evaluated captures, is the unit of
//! transfer. In particular, compiling a declaration does not run its
//! compiler, name generators and user hooks a second time on the reader.
#![forbid(unsafe_code)]
use super::*;
use super::super::proof_graph::BranchLeanGraph;
use crate::env::proof::ProofValue;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::{Arc, Mutex};

type Changes = im::HashMap<usize, Rc<Change>, rustc_hash::FxBuildHasher>;

#[derive(Clone)]
enum Action<V = State> {
    Modify(V),
    Set(V),
}

impl<V> Action<V> {
    fn map<T>(&self, f: impl FnOnce(&V) -> T) -> Action<T> {
        match self { Self::Modify(v) => Action::Modify(f(v)), Self::Set(v) => Action::Set(f(v)) }
    }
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
    following: Vec<(usize, Rc<Change>)>,
    input: State,
    result: State,
}

impl Projection {
    fn matches(&self, proofs: &[ProofValue], following: &[(usize, Rc<Change>)], input: &State) -> bool {
        self.input == *input && self.proofs.len() == proofs.len() && self.following.len() == following.len()
            && self.proofs.iter().zip(proofs).all(|(a, b)| a.same_producer(b))
            && self.following.iter().zip(following).all(|((j, a), (k, b))| j == k && Rc::ptr_eq(a, b))
    }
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
pub(super) struct Versions {
    writes: FxHashMap<usize, Changes>,
    saved: FxHashMap<usize, Rc<Saved>>,
}

/// A checked array can be saved before any of the producers it names
/// finish. Its readers must select the same prefix even when the caller
/// has already committed it, or is working on a different proof.
struct Saved {
    proofs: Vec<ProofValue>,
    following: Vec<(ProofValue, Changes)>,
    native: Changes,
}

impl Versions {
    pub(super) fn remove(&mut self, version: usize) {
        self.writes.remove(&version);
        self.saved.remove(&version);
    }

    pub(super) fn inherit(&mut self, from: usize, to: usize) {
        if let Some(changes) = self.writes.get(&from).cloned() {
            self.writes.insert(to, changes);
        }
        if let Some(saved) = self.saved.get(&from).cloned() {
            self.saved.insert(to, saved);
        }
    }

    pub(super) fn tracks(&self, version: usize, index: usize) -> bool {
        self.writes.get(&version).is_some_and(|edits| edits.contains_key(&index))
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
    let versions = &rt.host.exts.sync_versions.writes;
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
    let index = exts_version(out.borrow())?;
    rt.host.exts.sync_versions.inherit(from, index);
    if !edits.is_empty() {
        rt.host.exts.sync_versions.writes.insert(index, edits);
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
pub(super) fn keep_actions<C: Core>(rt: &Rt<H<C>>) -> bool {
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
        let edits = exts.sync_versions.writes.entry(v).or_default();
        let change = edits.entry(i).or_insert_with(|| Rc::new(Change::new(self.ext, self.before)));
        if let Some(action) = self.action { Rc::make_mut(change).actions.push_back(action); }
        Ok(())
    }
}

/// The first write after a fork preserves the input shared by the
/// preceding readers. Proofs select a local root, native realization
/// contexts select the checked root at enableRealizationsForConst.
#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Reader {
    Proof(u32),
    Realization(u32),
}

pub(super) type History = im::OrdMap<(usize, Reader), State>;

/// Native views are persistent. The proof's journal follows the same
/// checkpoints and realization contexts as its other extension states.
#[derive(Clone, Default)]
pub(super) struct View {
    checked: ExtensionStates,
    pub(super) history: History,
    pub(super) forwarded: Option<CheckedCaller>,
    branch: Option<Changes>,
    // Writes made by the command thread between a proof and the next
    // fork. Each group lives only until its proof is committed.
    following: Vec<(ProofValue, Changes)>,
    merged: Option<(Option<State>, State)>,
}

impl View {
    pub(super) fn same(&self, other: &Self) -> bool {
        self.checked.ptr_eq(&other.checked) && self.history.ptr_eq(&other.history)
            && self.forwarded == other.forwarded && self.following.len() == other.following.len()
            && self.following.iter().zip(&other.following)
                .all(|((p, a), (q, b))| p.same_producer(q) && a.ptr_eq(b))
            && match (&self.branch, &other.branch) {
            (None, None) => true,
            (Some(a), Some(b)) => a.ptr_eq(b),
            _ => false,
        }
    }

    pub(super) fn is_empty(&self) -> bool { self.checked.is_empty() }

    fn after(&mut self, proof: ProofValue) -> &mut Changes {
        if self.following.last().is_none_or(|(p, _)| !p.same_producer(&proof)) {
            self.following.push((proof, Changes::default()));
        }
        &mut self.following.last_mut().expect("proof fork").1
    }

    pub(super) fn capture(&self, add: &mut impl FnMut(State) -> usize) -> PendingWrites {
        PendingWrites::capture(&self.following, add)
    }

    pub(super) fn install(&mut self, pending: &PendingWrites, state: impl Fn(usize) -> State) {
        self.following = pending.install(&state);
    }
}

/// Indices in the same graph as the extension roots, so a sequence
/// of forks shares the untouched parts of its captured state.
pub(super) struct PendingWrites(Vec<(ProofValue, Vec<CapturedChange>)>);

struct CapturedChange {
    index: usize,
    ext: usize,
    before: usize,
    actions: Vec<Action<usize>>,
}

fn capture_changes(edits: &Changes, add: &mut impl FnMut(State) -> usize) -> Vec<CapturedChange> {
    edits.iter().map(|(&index, change)| CapturedChange {
        index,
        ext: add(change.ext.clone()),
        before: add(change.before.clone()),
        actions: change.actions.iter().map(|action| action.map(|v| add(v.clone()))).collect(),
    }).collect()
}

fn restore_changes(writes: &[CapturedChange], state: &impl Fn(usize) -> State) -> Changes {
    writes.iter().map(|write| {
        let mut change = Change::new(state(write.ext), state(write.before));
        change.actions = write.actions.iter().map(|a| a.map(|&j| state(j))).collect();
        (write.index, Rc::new(change))
    }).collect()
}

impl PendingWrites {
    fn capture(groups: &[(ProofValue, Changes)], add: &mut impl FnMut(State) -> usize) -> Self {
        Self(groups.iter().map(|(proof, edits)| (proof.clone(), capture_changes(edits, add))).collect())
    }

    fn install(&self, state: &impl Fn(usize) -> State) -> Vec<(ProofValue, Changes)> {
        self.0.iter().map(|(proof, writes)| (proof.clone(), restore_changes(writes, state))).collect()
    }
}

/// A cell can outlive the sender's active command and its entire runtime.
/// Keep the producer slots themselves and index the other roots in the
/// same graph as the extension array.
pub(in crate::elab::lean_meta) struct Snapshot {
    proofs: Vec<ProofValue>,
    following: PendingWrites,
    native: Vec<CapturedChange>,
    current: Vec<CapturedChange>,
}

impl Snapshot {
    pub(super) fn capture<C: Core>(rt: &Rt<H<C>>, v: usize, add: &mut impl FnMut(State) -> usize) -> Self {
        let exts = &rt.host.exts;
        let sync = &exts.sync;
        let (proofs, following, native) = match exts.sync_versions.saved.get(&v) {
            Some(s) => (s.proofs.clone(), s.following.as_slice(), Some(&s.native)),
            None => {
                let m = &rt.host.elab_ref().m;
                let env = m.env();
                let proofs = env.proof_branches.names().filter(|&n| !m.is_hidden(n))
                    .filter_map(|n| env.index_of(n).and_then(|i| env.proof_at(i)).cloned()).collect();
                (proofs, sync.following.as_slice(), sync.branch.as_ref().filter(|_| IN_PROOF_WORKER.get()))
            }
        };
        let current = exts.sync_versions.writes.get(&v);
        Self {
            proofs,
            following: PendingWrites::capture(following, add),
            native: native.map_or_else(Vec::new, |edits| capture_changes(edits, add)),
            current: current.map_or_else(Vec::new, |edits| capture_changes(edits, add)),
        }
    }

    pub(super) fn install(&self, exts: &mut Exts, v: usize, state: impl Fn(usize) -> State) {
        let saved = Saved {
            proofs: self.proofs.clone(), following: self.following.install(&state),
            native: restore_changes(&self.native, &state),
        };
        exts.sync_versions.saved.insert(v, Rc::new(saved));
        if !self.current.is_empty() {
            exts.sync_versions.writes.insert(v, restore_changes(&self.current, &state));
        }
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

/// Native declarations, including matchers staged as auxiliaries, can
/// enable realizations before they are installed in the kernel. Keep
/// their replay inputs by position, without freezing another environment.
pub(super) fn native_inputs<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, owner: Name) -> R<State> {
    let checked = checked_exts(rt, env)?;
    let Some(site) = rt.host.elab_ref().realizations_enabled.positions.get(&owner).copied() else {
        return Ok(State::from(checked));
    };
    let version = exts_version(checked.borrow())?;
    let mut states = realize::version_states(rt, version);
    for descriptor in replay_extensions(rt)?.iter() {
        let i = ext_idx(descriptor.ref_handle());
        let range = (i, Reader::Realization(site.position + 1))..=(i, Reader::Realization(u32::MAX));
        if let Some((_, input)) = rt.host.exts.sync.history.range(range).next() {
            states.insert(i, input.clone());
        }
    }
    let scope = realize::extension_scope(rt, version);
    Ok(State::from(rt.host.exts.push_version(states, scope)))
}

fn install<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, input: &State, value: State) -> R<()> {
    let i = ext_idx(ext);
    let end = rt.host.elab_ref().realizations_enabled.next;
    let key = (i, Reader::Realization(end));
    if end != 0 && !ext.field(3).is_scalar() && *input != value && !rt.host.exts.sync.history.contains_key(&key) {
        let input = match rt.host.exts.sync.checked.get(&i) {
            Some(s) if *s == *input => s.clone(),
            _ => State::from(publish_value(rt, input.ref_handle())?),
        };
        rt.host.exts.sync.history.insert(key, input);
    }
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

/// The installed replay functions follow the environment extension
/// registry. The registry is append-only during module initialization,
/// and its retained array is also a key across initializer rollbacks.
fn replay_extensions<C: Core>(rt: &mut Rt<H<C>>) -> R<Rc<[State]>> {
    let f = rt.find_str("_private.Lean.Environment.0.Lean.EnvExtension.envExtensionsRef")
        .ok_or_else(|| Trap("missing environment extension registry".into()))?;
    let reference = rt.call_objs(f, Vec::new())?;
    let all = reference.borrow().as_any_ref().ok_or_else(|| Trap("environment extension registry".into()))?.get_owned();
    if let Some((key, replay)) = &rt.host.exts.replay_extensions
        && key.ref_handle().same(all.borrow())
    {
        return Ok(replay.clone());
    }
    let mut replay = Vec::new();
    for j in 0..all.borrow().array_size() {
        let ext = all.borrow().array_get(j);
        if ext.field(3).is_scalar() { continue; }
        let i = ext_idx(ext);
        // The native record log projects these entries by declaration.
        if documents::handles(&rt.host.exts, i) || record_taker(rt, i)?.is_some() { continue; }
        replay.push(State::of(ext));
    }
    let replay: Rc<[State]> = replay.into();
    rt.host.exts.replay_extensions = Some((State::from(all), replay.clone()));
    Ok(replay)
}

/// The checked part of a realization's memo. A function may use the
/// declaration names even when the action never wrote the extension.
#[derive(Clone, Default)]
pub(in crate::elab::lean_meta) struct Replay(Rc<[(State, State)]>);

impl Replay {
    pub(super) fn capture<C: Core>(rt: &mut Rt<H<C>>, old: usize, new: usize, names: &[Name]) -> R<Self> {
        let descriptors = replay_extensions(rt)?;
        let names = Obj::<lean_rt::view::List<lean::Name>>::list_of(
            names.iter().map(|&n| super::super::syntax::lean_name_owned(&mut rt.host, n)),
        ).erase();
        let mut writes = Vec::new();
        for descriptor in descriptors.iter() {
            let ext = descriptor.ref_handle();
            let original = state(rt, ext, old)?;
            let final_state = if old == new { original.clone() } else { state(rt, ext, new)? };
            let f = rt.apply_objs(ext.field(3).field(0).to_owned(), [
                original.into_obj(), final_state.into_obj(), names.clone(),
            ])?;
            let function = State::from(publish_value(rt, f.borrow())?);
            writes.push((descriptor.clone(), function));
        }
        Ok(Self(writes.into()))
    }

    /// Keep the caller's branch-local array. Only the checked kernel
    /// sees the effects of `Environment.replayConsts.replayKernel`.
    pub(super) fn replay<C: Core>(&self, rt: &mut Rt<H<C>>, caller: Ref<'_>) -> R<State> {
        let states = checked_exts(rt, caller)?;
        self.replay_onto(rt, states)
    }

    pub(super) fn replay_onto<C: Core>(&self, rt: &mut Rt<H<C>>, mut states: Obj) -> R<State> {
        for (ext, f) in self.0.iter() {
            states = modify_state(rt, ext.ref_handle(), states, f.clone().into_obj())?;
        }
        Ok(State::from(states))
    }

    pub(super) fn apply<C: Core>(&self, rt: &mut Rt<H<C>>, caller: Ref<'_>, core: CoreRef<'_>) -> R<()> {
        let checked = self.replay(rt, caller)?;
        let local = Env::of(caller)?.exts().to_owned();
        update_state_environment(rt, core, |rt, env| {
            let env = with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), env, |k| replace_field(k, 3, local));
            with_checked_states(env, &checked, rt.tasks.owner_id())
        })
    }
}

/// Native realizations follow `Environment.realizeConst`. Their private
/// branch starts at the owner's saved checked environment. The caller
/// keeps its local array and replays the result on its own checked path,
/// even on the first request and for extensions the branch never wrote.
pub(in crate::elab::lean_meta) fn realize_natively<C: Core, T>(
    rt: &mut Rt<H<C>>, owner: Name, key: Name, f: impl FnOnce(&mut Rt<H<C>>) -> crate::meta::R<T>,
) -> R<crate::meta::R<T>> {
    let core = rt.host.core_state();
    let forwarded = forwards_for(rt, core.as_ref().map(Obj::borrow));
    let caller = if !forwarded && let Some(state) = &core {
        state.borrow().with_value(rt, |st| State::of(st.env()))
    } else {
        let module = rt.elab().module;
        environment(rt, module)?
    };
    let name = super::super::syntax::lean_name_owned(&mut rt.host, owner);
    let initial = realize::realization_extensions(rt, caller.ref_handle(), name.borrow().erase(), owner)?;
    let old = exts_version(initial.ref_handle())?;
    // The branch reads native record-backed entries from the active
    // realization, including declarations it adds while compiling.
    // The remaining replayable roots start at the declaration.
    let mut states = ExtensionStates::default();
    for descriptor in replay_extensions(rt)?.iter() {
        let ext = descriptor.ref_handle();
        states.insert(ext_idx(ext), state(rt, ext, old)?);
    }
    let scope = rt.host.exts.realizations.active();
    let staged = State::from(rt.host.exts.push_version(states, scope));
    let start = ForwardedExtensions { local: staged.clone(), checked: staged };
    let (result, branch) = with_forwarded_extensions(rt, start, |rt| Ok(f(rt)))?;
    if result.is_err() { return Ok(result); }
    let Some(memo) = rt.host.elab_ref().realized_by.get(&key) else { return Ok(result) };
    let made = memo.consts.clone();
    let new = exts_version(branch.checked.ref_handle())?;
    let replay = Replay::capture(rt, old, new, &made)?;
    let checked = replay.replay(rt, caller.ref_handle())?;
    rt.host.realization_replays.insert(key, replay);
    if forwarded {
        rt.host.exts.sync.forwarded.as_mut().expect("forwarded checked states").states = checked;
        rt.host.exts.envs.clear();
    } else if let Some(state) = core {
        update_state_environment(rt, state.borrow(), |rt, env| {
            with_checked_states(env.to_owned(), &checked, rt.tasks.owner_id())
        })?;
    } else {
        let env = with_checked_states(caller.clone().into_obj(), &checked, rt.tasks.owner_id());
        let env = Env::of(env.borrow())?;
        let writes = changed_checked(rt, caller.ref_handle(), env)?;
        super::carry(rt, env, &writes)?;
    }
    Ok(result)
}

/// A compiler task publishes its checked environment while the local
/// extension array stays exactly as it was. Inspect the two version paths
/// independently, including a write that is only on the checked path.
pub(in crate::elab::lean_meta) fn changed_checked<C: Core>(
    rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Env<'_>,
) -> R<Vec<usize>> {
    let v = checked_exts_version(rt, env.get())?;
    if !rt.host.exts.sync_versions.writes.contains_key(&v) { return Ok(Vec::new()); }
    let old = checked_exts_version(rt, env0)?;
    if v == old { return Ok(Vec::new()); }
    let log = &rt.host.exts.sync_versions.writes;
    Ok(log[&v].iter().filter_map(|(&i, change)| {
        let unchanged = log.get(&old).and_then(|writes| writes.get(&i))
            .is_some_and(|earlier| Rc::ptr_eq(change, earlier));
        (!unchanged || realize::version_state(rt, old, i) != realize::version_state(rt, v, i)).then_some(i)
    }).collect())
}

pub(super) fn carry<C: Core>(
    rt: &mut Rt<H<C>>, env: Env<'_>, version: usize, checked: usize, i: usize,
) -> R<bool> {
    let log = &rt.host.exts.sync_versions.writes;
    let local = log.get(&version).and_then(|edits| edits.get(&i));
    let checked_change = log.get(&checked).and_then(|edits| edits.get(&i));
    let Some(write) = checked_change.or(local) else { return Ok(false); };
    let checked_only = local.is_none();
    let end = rt.host.elab_ref().proof_branches.next;
    let save = local.filter(|edit| end != 0 && !edit.ext.ref_handle().field(2).is_scalar()
        && !rt.host.exts.sync.history.contains_key(&(i, Reader::Proof(end))))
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
        rt.host.exts.sync.history.insert((i, Reader::Proof(end)), saved);
    }
    // modifyCheckedAsync schedules a write after the preceding branch.
    // Keep using the provisional checked root for further writes. A
    // checked read replays the journal against the proof's actual result.
    let after = if !IN_PROOF_WORKER.get() && !change.actions.is_empty()
        && !rt.host.elab_ref().m.env().proof_branches.is_empty()
    {
        extension_producers(rt, env).pop()
    } else { None };
    let value = realize::version_state(rt, checked, i).unwrap_or_else(|| change.before.clone());
    if rt.host.exts.sync.branch.is_some() || after.is_some() {
        let write = Rc::make_mut(&mut change);
        write.applied.take();
        if after.is_some() {
            write.before = match rt.host.exts.sync.checked.get(&i) {
                Some(s) if *s == write.before => s.clone(),
                _ => State::from(publish_value(rt, write.before.ref_handle())?),
            };
        }
        for action in write.actions.iter_mut() {
            let value = State::from(publish_value(rt, action.value())?);
            *action = action.map(|_| value);
        }
        if let Some(branch) = &mut rt.host.exts.sync.branch { append(branch, i, &change); }
        if let Some(proof) = after { append(rt.host.exts.sync.after(proof), i, &change); }
    }
    install(rt, change.ext.ref_handle(), &change.before, value)?;
    Ok(checked_only || !rt.host.elab_ref().realizing.is_empty())
}

/// Commit in fork order. A later write on the main branch can precede
/// another pending proof. Update both its input and the provisional root
/// without changing any saved view of that fork.
pub(in crate::elab) fn join_proof_updates<C: Core>(
    rt: &mut Rt<H<C>>, proof: &ProofValue, updates: Option<&ProofUpdates>,
) -> R<()> {
    for packet in updates.into_iter().flat_map(ProofUpdates::packets) {
        let i = packet.index;
        let (ext, actions) = packet.load(rt);
        let sync = &rt.host.exts.sync;
        let before = sync.following.iter().find_map(|(_, edits)| edits.get(&i).map(|c| &c.before));
        let mut value = match before.or_else(|| sync.checked.get(&i)) {
            Some(previous) => previous.clone(),
            None => state(rt, ext.ref_handle(), 0)?,
        };
        let input = value.clone();
        for action in actions { value = action.apply(rt, value)?; }
        for j in 0..rt.host.exts.sync.following.len() {
            let Some(mut write) = rt.host.exts.sync.following[j].1.get(&i).cloned() else { continue };
            let input = State::from(realize::updated_state(rt, value.ref_handle(), write.before.ref_handle())?.0);
            Rc::make_mut(&mut write).before = input.clone();
            value = write.apply(rt, input)?;
            rt.host.exts.sync.following[j].1.insert(i, write);
        }
        install(rt, ext.ref_handle(), &input, value)?;
    }
    rt.host.exts.sync.following.retain(|(p, _)| !p.same_producer(proof));
    Ok(())
}

pub(super) fn pending<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, ext: Ref<'_>) -> R<Option<State>> {
    if rt.host.exts.sync_versions.saved.is_empty() && rt.host.elab_ref().m.env().proof_branches.is_empty() {
        return Ok(None);
    }
    let i = ext_idx(ext);
    realize::with_environment(rt, env, |rt| {
        let v = checked_exts_version(rt, env.get())?;
        let saved = rt.host.exts.sync_versions.saved.get(&v).cloned();
        let proofs = match &saved {
            Some(s) => s.proofs.clone(),
            None => extension_producers(rt, env),
        };
        if proofs.is_empty() { return Ok(None); }
        let mut prior = Vec::new();
        for (j, proof) in proofs.iter().enumerate() {
            if proof.is_pending() { rt.elab().service_proof_linters().map_err(Trap)?; }
            if let Some(updates) = proof.updates().map_err(Trap)?
                && let Some(packet) = updates.packets().find(|p| p.index == i) {
                prior.push((j, packet));
            }
        }
        if prior.is_empty() { return Ok(None); }
        let sync = &rt.host.exts.sync;
        let groups = saved.as_ref().map_or(&sync.following, |s| &s.following);
        let following: Vec<_> = groups.iter().filter_map(|(p, edits)| {
            let change = edits.get(&i)?;
            let j = proofs.iter().position(|q| p.same_producer(q))?;
            Some((j, change.clone()))
        }).collect();
        // An inline proof on the command thread already recorded its
        // native writes in the group following the previous fork.
        let native = match &saved {
            Some(s) => s.native.get(&i).cloned(),
            None if IN_PROOF_WORKER.get() => sync.branch.as_ref().and_then(|edits| edits.get(&i)).cloned(),
            None => None,
        };
        let current = rt.host.exts.sync_versions.writes.get(&v).and_then(|edits| edits.get(&i)).cloned();
        let input = match following.first().map(|(_, c)| c).or(native.as_ref()).or(current.as_ref()) {
            Some(change) => change.before.clone(),
            None => env_state(rt, ext, v, env)?,
        };
        let mut value = match rt.host.exts.projections.0.get(&i) {
            Some(p) if p.matches(&proofs, &following, &input) => p.result.clone(),
            _ => {
                let mut value = input.clone();
                let mut writes = following.iter().peekable();
                for (j, packet) in prior {
                    while let Some((_, change)) = writes.next_if(|(k, _)| *k < j) {
                        value = change.apply(rt, value)?;
                    }
                    let (_, actions) = packet.load(rt);
                    for action in actions { value = action.apply(rt, value)?; }
                }
                for (_, change) in writes { value = change.apply(rt, value)?; }
                rt.host.exts.projections.0.insert(i, Projection { proofs, following, input, result: value.clone() });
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
    } else if !pending.is_empty() && let Some((parent, proof)) = extension_producer(rt, env, selected)? {
        owner = Some(parent);
        proof.updates().map_err(Trap)?.and_then(|updates| updates.branch.clone())
    } else { None };
    let packet = writes.as_ref().and_then(|w| w.0.iter().find(|p| p.index == i));
    let before = if let Some(branch) = owner.and_then(|owner| branches.members.get(&owner)) {
        // The next local write can still belong to the Lean command
        // making this query. It enters the history only at carry.
        let local = exts_version(env.exts())?;
        let exts = &rt.host.exts;
        exts.sync.history.range((i, Reader::Proof(branch.position + 1))..=(i, Reader::Proof(u32::MAX))).next()
            .map(|(_, input)| input.clone())
            .or_else(|| exts.sync_versions.writes.get(&local)?.get(&i).map(|edit| edit.before.clone()))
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
